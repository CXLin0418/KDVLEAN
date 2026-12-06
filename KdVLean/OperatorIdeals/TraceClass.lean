import KdVLean.OperatorIdeals.HilbertSchmidtSpace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Trace class from absolutely summable rank-one expansions

Coefficients are indexed by pairs of unit-ball vectors. Their actual operator sum
defines a closed kernel; its Banach quotient identifies expansions of the same
operator and carries the infimum expansion norm.
-/

noncomputable section

namespace KdV.OperatorIdeals

/-- A pair of vectors in the closed unit ball, used as a rank-one atom. -/
abbrev TraceAtom (H : Type*) [NormedAddCommGroup H] :=
  {xy : H × H // ‖xy.1‖ ≤ 1 ∧ ‖xy.2‖ ≤ 1}

/-- Absolutely summable scalar coefficients of normalized rank-one atoms. -/
abbrev TraceCoefficients (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] :=
  lp (fun _ : TraceAtom H => 𝕜) 1

namespace TraceCoefficients

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- The atom `(x,y)` acts by `z ↦ ⟪y,z⟫ • x`. -/
def atomOperator (a : TraceAtom H) : H →L[𝕜] H :=
  InnerProductSpace.rankOne 𝕜 a.1.1 a.1.2

/-- Each atom has bounded-operator norm at most one. -/
theorem norm_atomOperator_le (a : TraceAtom H) :
    ‖atomOperator (𝕜 := 𝕜) a‖ ≤ 1 := by
  simpa [atomOperator] using mul_le_mul a.2.1 a.2.2 (norm_nonneg a.1.2) zero_le_one

/-- A coefficient acts by scalar multiplication of its rank-one operator. -/
def atomMap (a : TraceAtom H) : 𝕜 →L[𝕜] (H →L[𝕜] H) :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (atomOperator a)

/-- The coefficient-to-operator map of each atom is contractive. -/
theorem norm_atomMap_le (a : TraceAtom H) : ‖atomMap (𝕜 := 𝕜) a‖ ≤ 1 := by
  simpa [atomMap] using norm_atomOperator_le (𝕜 := 𝕜) a

variable (𝕜 H) [CompleteSpace H]

/-- The actual norm-convergent sum of an absolutely summable rank-one expansion. -/
def operatorSum : TraceCoefficients 𝕜 H →L[𝕜] (H →L[𝕜] H) :=
  (lp.tsumCLM (𝕜 := 𝕜) (α := TraceAtom H) (E := H →L[𝕜] H)).comp
    (lp.mapCLM 1 atomMap zero_le_one norm_atomMap_le)

/-- The realization is exactly the sum of the coefficient-weighted rank-one operators. -/
@[simp]
theorem operatorSum_apply (c : TraceCoefficients 𝕜 H) :
    operatorSum 𝕜 H c = ∑' a, c a • atomOperator a := rfl

/-- The operator-sum map is contractive for the l1 coefficient norm. -/
theorem norm_operatorSum_le : ‖operatorSum 𝕜 H‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul
    (lp.norm_tsumCLM_le (𝕜 := 𝕜) (α := TraceAtom H) (E := H →L[𝕜] H))
    (lp.norm_mapCLM_le 1 (atomMap (𝕜 := 𝕜) (H := H)) zero_le_one norm_atomMap_le)
    (norm_nonneg (lp.mapCLM 1 (atomMap (𝕜 := 𝕜) (H := H)) zero_le_one norm_atomMap_le))
    zero_le_one

/-- Realization does not increase the l1 norm. -/
theorem norm_operatorSum_apply_le (c : TraceCoefficients 𝕜 H) :
    ‖operatorSum 𝕜 H c‖ ≤ ‖c‖ := by
  simpa using (operatorSum 𝕜 H).le_of_opNorm_le (norm_operatorSum_le 𝕜 H) c

/-- Each represented rank-one expansion is genuinely summable in operator norm. -/
theorem summable_atoms (c : TraceCoefficients 𝕜 H) :
    Summable (fun a => c a • atomOperator (𝕜 := 𝕜) a) := by
  exact
    (lp.memℓp (lp.mapCLM 1 (atomMap (𝕜 := 𝕜) (H := H)) zero_le_one norm_atomMap_le c)).summable_of_one

/-- Expansions of the zero operator form a closed subspace. -/
instance operatorSum_ker_isClosed :
    IsClosed ((operatorSum 𝕜 H).ker : Set (TraceCoefficients 𝕜 H)) :=
  (operatorSum 𝕜 H).isClosed_ker

end TraceCoefficients

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Trace-class operators, represented by nuclear expansions modulo equality of operators. -/
abbrev TraceClass := TraceCoefficients 𝕜 H ⧸ (TraceCoefficients.operatorSum 𝕜 H).ker

namespace TraceClass

/-- The nuclear quotient is complete. -/
theorem completeSpace : CompleteSpace (TraceClass 𝕜 H) := inferInstance

/-- The quotient's actual continuous-linear interpretation as bounded operators. -/
def inclusion : TraceClass 𝕜 H →L[𝕜] (H →L[𝕜] H) :=
  (TraceCoefficients.operatorSum 𝕜 H).ker.liftQL
    (TraceCoefficients.operatorSum 𝕜 H) le_rfl

/-- Two quotient elements with the same bounded operator are equal. -/
theorem inclusion_injective : Function.Injective (inclusion 𝕜 H) := by
  exact LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ le_rfl le_rfl)

/-- An absolutely summable expansion determines a trace-class element. -/
def ofCoefficients : TraceCoefficients 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  (TraceCoefficients.operatorSum 𝕜 H).ker.mkQL

/-- Quotienting an expansion preserves its actual operator sum. -/
@[simp]
theorem inclusion_ofCoefficients (c : TraceCoefficients 𝕜 H) :
    inclusion 𝕜 H (ofCoefficients 𝕜 H c) = TraceCoefficients.operatorSum 𝕜 H c := rfl

/-- An expansion bounds the quotient norm from above. -/
theorem norm_ofCoefficients_le (c : TraceCoefficients 𝕜 H) :
    ‖ofCoefficients 𝕜 H c‖ ≤ ‖c‖ :=
  Submodule.Quotient.norm_mk_le _ c

/-- The bounded-operator norm is at most the nuclear quotient norm. -/
theorem norm_inclusion_apply_le (t : TraceClass 𝕜 H) :
    ‖inclusion 𝕜 H t‖ ≤ ‖t‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, rfl, hc⟩ := Submodule.Quotient.norm_mk_lt t hε
  exact ((TraceCoefficients.norm_operatorSum_apply_le 𝕜 H c).trans_lt hc).le

/-- The inclusion is a contraction between the two distinct operator norms. -/
theorem norm_inclusion_le : ‖inclusion 𝕜 H‖ ≤ 1 :=
  (inclusion 𝕜 H).opNorm_le_bound zero_le_one
    (fun t => (norm_inclusion_apply_le 𝕜 H t).trans_eq (one_mul ‖t‖).symm)

end TraceClass

end KdV.OperatorIdeals
