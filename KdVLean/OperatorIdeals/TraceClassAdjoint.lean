import KdVLean.OperatorIdeals.TraceClassRankOne
import Mathlib.Topology.Algebra.Module.Star

/-!
# The trace-class adjoint

Reverse the two vectors in each normalized rank-one atom and conjugate its
coefficient. The resulting convergent expansion descends to the actual
operator quotient.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals.TraceCoefficients

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Reversing the vectors of a normalized rank-one atom. -/
def swappedAtom (a : TraceAtom H) : TraceAtom H :=
  ⟨(a.1.2, a.1.1), a.2.2, a.2.1⟩

variable (𝕜)

/-- A coefficient times the trace-class element of the reversed atom. -/
def swappedAtomMap (a : TraceAtom H) : 𝕜 →L[𝕜] TraceClass 𝕜 H :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (TraceClass.ofAtom 𝕜 (swappedAtom a))

/-- Reversed normalized atoms still have trace norm at most one. -/
theorem norm_swappedAtomMap_le (a : TraceAtom H) :
    ‖swappedAtomMap 𝕜 a‖ ≤ 1 := by
  simpa [swappedAtomMap] using TraceClass.norm_ofAtom_le 𝕜 (swappedAtom a)

variable (H)

/-- The continuous linear sum of coefficient-weighted reversed atoms. -/
def swappedSum : TraceCoefficients 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  (lp.tsumCLM (𝕜 := 𝕜) (α := TraceAtom H) (E := TraceClass 𝕜 H)).comp
    (lp.mapCLM 1 (swappedAtomMap 𝕜) zero_le_one (norm_swappedAtomMap_le 𝕜))

@[simp] theorem swappedSum_apply (c : TraceCoefficients 𝕜 H) :
    swappedSum 𝕜 H c = ∑' a, c a • TraceClass.ofAtom 𝕜 (swappedAtom a) := rfl

/-- Reversing normalized atoms is contractive for the l1 coefficient norm. -/
theorem norm_swappedSum_le : ‖swappedSum 𝕜 H‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul
    (lp.norm_tsumCLM_le (𝕜 := 𝕜) (α := TraceAtom H) (E := TraceClass 𝕜 H))
    (lp.norm_mapCLM_le 1 (swappedAtomMap 𝕜 (H := H)) zero_le_one (norm_swappedAtomMap_le 𝕜))
    (norm_nonneg (lp.mapCLM 1 (swappedAtomMap 𝕜 (H := H)) zero_le_one
      (norm_swappedAtomMap_le 𝕜))) zero_le_one

/-- The reversed atom sum is bounded by the coefficient norm. -/
theorem norm_swappedSum_apply_le (c : TraceCoefficients 𝕜 H) :
    ‖swappedSum 𝕜 H c‖ ≤ ‖c‖ := by
  simpa using (swappedSum 𝕜 H).le_of_opNorm_le (norm_swappedSum_le 𝕜 H) c

/-- The conjugate-linear adjoint expansion, before quotienting. -/
def adjointSum : TraceCoefficients 𝕜 H →L⋆[𝕜] TraceClass 𝕜 H :=
  (swappedSum 𝕜 H).comp (starL 𝕜 : TraceCoefficients 𝕜 H ≃L⋆[𝕜]
    TraceCoefficients 𝕜 H).toContinuousLinearMap

@[simp] theorem adjointSum_apply (c : TraceCoefficients 𝕜 H) :
    adjointSum 𝕜 H c = swappedSum 𝕜 H (star c) := rfl

/-- The adjoint expansion is contractive in trace norm. -/
theorem norm_adjointSum_apply_le (c : TraceCoefficients 𝕜 H) :
    ‖adjointSum 𝕜 H c‖ ≤ ‖c‖ := by
  simpa using norm_swappedSum_apply_le 𝕜 H (star c)

/-- Reversed rank-one expansions are summable in the trace-class space. -/
theorem summable_swappedAtoms (c : TraceCoefficients 𝕜 H) :
    Summable (fun a => c a • TraceClass.ofAtom 𝕜 (swappedAtom a)) := by
  exact (lp.memℓp (lp.mapCLM 1 (swappedAtomMap 𝕜) zero_le_one
    (norm_swappedAtomMap_le 𝕜) c)).summable_of_one

/-- Realization maps the conjugated reversed expansion to its operator series. -/
theorem hasSum_inclusion_adjointSum (c : TraceCoefficients 𝕜 H) :
    HasSum (fun a => star (c a) • atomOperator (𝕜 := 𝕜) (swappedAtom a))
      (TraceClass.inclusion 𝕜 H (adjointSum 𝕜 H c)) := by
  simpa using (TraceClass.inclusion 𝕜 H).hasSum (summable_swappedAtoms 𝕜 H (star c)).hasSum

/-- Applying the actual bounded adjoint to the operator expansion gives the same series. -/
theorem hasSum_adjoint_operatorSum (c : TraceCoefficients 𝕜 H) :
    HasSum (fun a => star (c a) • atomOperator (𝕜 := 𝕜) (swappedAtom a))
      ((operatorSum 𝕜 H c)†) := by
  simpa [atomOperator, swappedAtom, map_smulₛₗ] using
    ((ContinuousLinearMap.adjoint : (H →L[𝕜] H) ≃ₗᵢ⋆[𝕜] (H →L[𝕜] H)).toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (summable_atoms 𝕜 H c).hasSum)

/-- The conjugated reversed sum realizes the actual bounded adjoint. -/
@[simp] theorem inclusion_adjointSum (c : TraceCoefficients 𝕜 H) :
    TraceClass.inclusion 𝕜 H (adjointSum 𝕜 H c) = (operatorSum 𝕜 H c)† := by
  exact (hasSum_inclusion_adjointSum 𝕜 H c).unique (hasSum_adjoint_operatorSum 𝕜 H c)

/-- The adjoint construction respects the kernel of actual operator realization. -/
theorem operatorSum_ker_le_adjointSum_ker :
    (operatorSum 𝕜 H).ker ≤ (adjointSum 𝕜 H).ker := by
  intro c hc
  change adjointSum 𝕜 H c = 0
  apply TraceClass.inclusion_injective 𝕜 H
  simpa [show operatorSum 𝕜 H c = 0 from hc] using inclusion_adjointSum 𝕜 H c

end KdV.OperatorIdeals.TraceCoefficients

namespace KdV.OperatorIdeals.TraceClass

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The actual conjugate-linear trace-class adjoint. -/
def adjoint : TraceClass 𝕜 H →L⋆[𝕜] TraceClass 𝕜 H :=
  (TraceCoefficients.operatorSum 𝕜 H).ker.liftQL (TraceCoefficients.adjointSum 𝕜 H)
    (TraceCoefficients.operatorSum_ker_le_adjointSum_ker 𝕜 H)

@[simp] theorem adjoint_ofCoefficients (c : TraceCoefficients 𝕜 H) :
    adjoint 𝕜 H (ofCoefficients 𝕜 H c) = TraceCoefficients.adjointSum 𝕜 H c := rfl

/-- The trace-class adjoint agrees with the actual bounded-operator adjoint. -/
@[simp] theorem inclusion_adjoint (t : TraceClass 𝕜 H) :
    inclusion 𝕜 H (adjoint 𝕜 H t) = (inclusion 𝕜 H t)† := by
  exact Submodule.Quotient.induction_on _ t
    (fun c => TraceCoefficients.inclusion_adjointSum 𝕜 H c)

/-- Taking the adjoint does not increase the nuclear norm. -/
theorem norm_adjoint_le (t : TraceClass 𝕜 H) : ‖adjoint 𝕜 H t‖ ≤ ‖t‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, rfl, hc⟩ := Submodule.Quotient.norm_mk_lt t hε
  exact ((TraceCoefficients.norm_adjointSum_apply_le 𝕜 H c).trans_lt hc).le

/-- Applying the trace-class adjoint twice returns the original operator. -/
@[simp] theorem adjoint_adjoint (t : TraceClass 𝕜 H) :
    adjoint 𝕜 H (adjoint 𝕜 H t) = t := by
  apply inclusion_injective 𝕜 H
  simp

/-- The trace-class adjoint preserves the nuclear norm exactly. -/
@[simp] theorem norm_adjoint (t : TraceClass 𝕜 H) : ‖adjoint 𝕜 H t‖ = ‖t‖ := by
  refine le_antisymm (norm_adjoint_le 𝕜 H t) ?_
  simpa using norm_adjoint_le 𝕜 H (adjoint 𝕜 H t)

/-- The actual trace-class adjoint as a conjugate-linear isometric equivalence. -/
def adjointEquiv : TraceClass 𝕜 H ≃ₗᵢ⋆[𝕜] TraceClass 𝕜 H where
  toFun := adjoint 𝕜 H
  invFun := adjoint 𝕜 H
  left_inv := adjoint_adjoint 𝕜 H
  right_inv := adjoint_adjoint 𝕜 H
  map_add' := (adjoint 𝕜 H).map_add
  map_smul' := (adjoint 𝕜 H).map_smulₛₗ
  norm_map' := norm_adjoint 𝕜 H

@[simp] theorem adjointEquiv_apply (t : TraceClass 𝕜 H) :
    adjointEquiv 𝕜 H t = adjoint 𝕜 H t := rfl

/-- The trace of the adjoint is the conjugate of the trace. -/
@[simp] theorem trace_adjoint (t : TraceClass 𝕜 H) :
    trace 𝕜 H (adjoint 𝕜 H t) = star (trace 𝕜 H t) := by
  rw [trace_eq_tsum_diagonal (chosenHilbertBasis 𝕜 H),
    trace_eq_tsum_diagonal (chosenHilbertBasis 𝕜 H)]
  simpa [ContinuousLinearMap.adjoint_inner_right] using
    ((starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.hasSum
      (summable_diagonal (chosenHilbertBasis 𝕜 H) t).hasSum).tsum_eq

end KdV.OperatorIdeals.TraceClass
