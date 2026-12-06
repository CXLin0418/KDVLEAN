import KdVLean.OperatorIdeals.TraceClassRankOne

/-!
# Bounded multiplication in trace class

Two-sided multiplication is constructed on actual rank-one expansions and
descends through equality of their realized bounded operators.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals.TraceCoefficients

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Applying bounded outer factors to a normalized rank-one atom. -/
def idealAtom (A B : H →L[𝕜] H) (a : TraceAtom H) : TraceClass 𝕜 H :=
  TraceClass.rankOne 𝕜 (A a.1.1) ((B†) a.1.2)

/-- A transformed atom has nuclear norm bounded by the outer operator norms. -/
theorem norm_idealAtom_le (A B : H →L[𝕜] H) (a : TraceAtom H) :
    ‖idealAtom A B a‖ ≤ ‖A‖ * ‖B‖ := by
  rw [idealAtom, TraceClass.norm_rankOne]
  have hA : ‖A a.1.1‖ ≤ ‖A‖ := by
    simpa using (A.le_opNorm a.1.1).trans
      (mul_le_mul_of_nonneg_left a.2.1 (norm_nonneg A))
  have hB : ‖(B†) a.1.2‖ ≤ ‖B‖ := by
    simpa using ((B†).le_opNorm a.1.2).trans
      (mul_le_mul_of_nonneg_left a.2.2 (norm_nonneg (B†)))
  exact mul_le_mul hA hB (norm_nonneg _) (norm_nonneg A)

/-- The transformed atom realizes the bounded two-sided product. -/
@[simp] theorem inclusion_idealAtom (A B : H →L[𝕜] H) (a : TraceAtom H) :
    TraceClass.inclusion 𝕜 H (idealAtom A B a) = A.comp ((atomOperator a).comp B) := by
  simp [idealAtom, atomOperator, InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp]

/-- Scalar coefficients act on the transformed atom. -/
def idealAtomMap (A B : H →L[𝕜] H) (a : TraceAtom H) : 𝕜 →L[𝕜] TraceClass 𝕜 H :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (idealAtom A B a)

/-- The transformed coefficient map has a uniform norm bound. -/
theorem norm_idealAtomMap_le (A B : H →L[𝕜] H) (a : TraceAtom H) :
    ‖idealAtomMap A B a‖ ≤ ‖A‖ * ‖B‖ := by
  simpa [idealAtomMap] using norm_idealAtom_le A B a

/-- Two-sided multiplication of an absolutely summable rank-one expansion. -/
def idealSum (A B : H →L[𝕜] H) : TraceCoefficients 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  (lp.tsumCLM (𝕜 := 𝕜) (α := TraceAtom H) (E := TraceClass 𝕜 H)).comp
    (lp.mapCLM 1 (idealAtomMap A B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
      (norm_idealAtomMap_le A B))

@[simp] theorem idealSum_apply (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    idealSum A B c = ∑' a, c a • idealAtom A B a := rfl

/-- The coefficient-to-trace-class action has the ideal norm bound. -/
theorem norm_idealSum_le (A B : H →L[𝕜] H) : ‖idealSum A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul
    (lp.norm_tsumCLM_le (𝕜 := 𝕜) (α := TraceAtom H) (E := TraceClass 𝕜 H))
    (lp.norm_mapCLM_le 1 (idealAtomMap A B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
      (norm_idealAtomMap_le A B))
    (norm_nonneg (lp.mapCLM 1 (idealAtomMap A B)
      (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_idealAtomMap_le A B))) zero_le_one

/-- The transformed sum is bounded by the l1 coefficient norm. -/
theorem norm_idealSum_apply_le (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    ‖idealSum A B c‖ ≤ (‖A‖ * ‖B‖) * ‖c‖ := by
  exact (idealSum A B).le_of_opNorm_le (norm_idealSum_le A B) c

/-- The transformed atoms are actually summable in trace norm. -/
theorem summable_idealAtoms (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    Summable (fun a => c a • idealAtom A B a) := by
  exact (lp.memℓp (lp.mapCLM 1 (idealAtomMap A B)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_idealAtomMap_le A B) c)).summable_of_one

/-- Realization preserves the convergent transformed rank-one expansion. -/
theorem hasSum_inclusion_idealSum (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    HasSum (fun a => c a • A.comp ((atomOperator a).comp B))
      (TraceClass.inclusion 𝕜 H (idealSum A B c)) := by
  simpa using (TraceClass.inclusion 𝕜 H).hasSum (summable_idealAtoms A B c).hasSum

/-- Bounded composition preserves the original convergent operator expansion. -/
theorem hasSum_ideal_operatorSum (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    HasSum (fun a => c a • A.comp ((atomOperator a).comp B))
      (A.comp ((operatorSum 𝕜 H c).comp B)) := by
  simpa using (((ContinuousLinearMap.compL 𝕜 H H H A).comp
    ((ContinuousLinearMap.compL 𝕜 H H H).flip B)).hasSum (summable_atoms 𝕜 H c).hasSum)

/-- The transformed expansion realizes actual two-sided composition. -/
@[simp] theorem inclusion_idealSum (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    TraceClass.inclusion 𝕜 H (idealSum A B c) = A.comp ((operatorSum 𝕜 H c).comp B) := by
  exact (hasSum_inclusion_idealSum A B c).unique (hasSum_ideal_operatorSum A B c)

/-- Equal realized operators have equal transformed trace-class sums. -/
theorem operatorSum_ker_le_idealSum_ker (A B : H →L[𝕜] H) :
    (operatorSum 𝕜 H).ker ≤ (idealSum A B).ker := by
  intro c hc
  apply TraceClass.inclusion_injective 𝕜 H
  change TraceClass.inclusion 𝕜 H (idealSum A B c) = TraceClass.inclusion 𝕜 H 0
  rw [inclusion_idealSum, show operatorSum 𝕜 H c = 0 from hc]
  simp

end KdV.OperatorIdeals.TraceCoefficients

namespace KdV.OperatorIdeals.TraceClass

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The actual two-sided bounded action on the trace-class quotient. -/
def idealAction (A B : H →L[𝕜] H) : TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  (TraceCoefficients.operatorSum 𝕜 H).ker.liftQL (TraceCoefficients.idealSum A B)
    (TraceCoefficients.operatorSum_ker_le_idealSum_ker A B)

@[simp] theorem idealAction_ofCoefficients (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    idealAction A B (ofCoefficients 𝕜 H c) = TraceCoefficients.idealSum A B c := rfl

/-- The quotient action realizes two-sided bounded-operator composition. -/
@[simp] theorem inclusion_idealAction (A B : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    inclusion 𝕜 H (idealAction A B t) = A.comp ((inclusion 𝕜 H t).comp B) := by
  exact Submodule.Quotient.induction_on _ t (fun c => TraceCoefficients.inclusion_idealSum A B c)

/-- Two-sided bounded multiplication satisfies the nuclear ideal bound. -/
theorem norm_idealAction_apply_le (A B : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    ‖idealAction A B t‖ ≤ (‖A‖ * ‖B‖) * ‖t‖ := by
  rcases (mul_nonneg (norm_nonneg A) (norm_nonneg B)).eq_or_lt' with h | h
  case inr =>
    rw [← not_lt, ← lt_div_iff₀' h]
    intro ht
    obtain ⟨c, rfl, hc⟩ := Submodule.Quotient.norm_mk_lt t (sub_pos.mpr ht)
    have hc' : ‖c‖ < ‖TraceCoefficients.idealSum A B c‖ / (‖A‖ * ‖B‖) := by
      simpa [idealAction] using hc
    exact ((lt_div_iff₀' h).mp hc').not_ge (TraceCoefficients.norm_idealSum_apply_le A B c)
  refine Submodule.Quotient.induction_on _ t ?_
  intro c
  simpa [idealAction, h] using TraceCoefficients.norm_idealSum_apply_le A B c

/-- The two-sided action has the corresponding continuous-linear-map norm bound. -/
theorem norm_idealAction_le (A B : H →L[𝕜] H) : ‖idealAction A B‖ ≤ ‖A‖ * ‖B‖ := by
  exact (idealAction A B).opNorm_le_bound (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (norm_idealAction_apply_le A B)

/-- Left multiplication by a bounded operator preserves trace class. -/
def leftMultiply (A : H →L[𝕜] H) : TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  idealAction A (ContinuousLinearMap.id 𝕜 H)

/-- Right multiplication by a bounded operator preserves trace class. -/
def rightMultiply (B : H →L[𝕜] H) : TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  idealAction (ContinuousLinearMap.id 𝕜 H) B

/-- Left multiplication has operator norm at most the outer bounded-operator norm. -/
theorem norm_leftMultiply_le (A : H →L[𝕜] H) : ‖leftMultiply A‖ ≤ ‖A‖ := by
  refine (norm_idealAction_le A (ContinuousLinearMap.id 𝕜 H)).trans ?_
  simpa using mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := H)) (norm_nonneg A)

/-- Left multiplication obeys the trace-norm ideal estimate. -/
theorem norm_leftMultiply_apply_le (A : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    ‖leftMultiply A t‖ ≤ ‖A‖ * ‖t‖ := by
  exact (leftMultiply A).le_of_opNorm_le (norm_leftMultiply_le A) t

/-- Left multiplication agrees with bounded-operator composition. -/
@[simp] theorem inclusion_leftMultiply (A : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    inclusion 𝕜 H (leftMultiply A t) = A.comp (inclusion 𝕜 H t) := by
  simp [leftMultiply]

/-- Right multiplication has operator norm at most the outer bounded-operator norm. -/
theorem norm_rightMultiply_le (B : H →L[𝕜] H) : ‖rightMultiply B‖ ≤ ‖B‖ := by
  refine (norm_idealAction_le (ContinuousLinearMap.id 𝕜 H) B).trans ?_
  simpa using mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := H)) (norm_nonneg B)

/-- Right multiplication obeys the trace-norm ideal estimate. -/
theorem norm_rightMultiply_apply_le (B : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    ‖rightMultiply B t‖ ≤ ‖t‖ * ‖B‖ := by
  simpa [mul_comm] using (rightMultiply B).le_of_opNorm_le (norm_rightMultiply_le B) t

/-- Right multiplication agrees with bounded-operator composition. -/
@[simp] theorem inclusion_rightMultiply (B : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    inclusion 𝕜 H (rightMultiply B t) = (inclusion 𝕜 H t).comp B := by
  simp [rightMultiply]

/-- Left multiplication is additive in the bounded operator. -/
theorem leftMultiply_add (A₁ A₂ : H →L[𝕜] H) :
    leftMultiply (A₁ + A₂) = leftMultiply A₁ + leftMultiply A₂ := by
  ext t : 1
  apply inclusion_injective 𝕜 H
  simp [ContinuousLinearMap.add_comp]

/-- Left multiplication is linear in the bounded operator. -/
theorem leftMultiply_smul (c : 𝕜) (A : H →L[𝕜] H) :
    leftMultiply (c • A) = c • leftMultiply A := by
  ext t : 1
  apply inclusion_injective 𝕜 H
  simp

private def leftActionLinear : (H →L[𝕜] H) →ₗ[𝕜] TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H where
  toFun := leftMultiply
  map_add' := leftMultiply_add
  map_smul' := leftMultiply_smul

/-- The bounded-operator/trace-class left product as a continuous bilinear map. -/
def leftAction : (H →L[𝕜] H) →L[𝕜] TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  LinearMap.mkContinuous (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := H →L[𝕜] H)
    (F := TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H) (σ := RingHom.id 𝕜)
    (leftActionLinear (𝕜 := 𝕜) (H := H)) 1
    (fun A => (norm_leftMultiply_le A).trans_eq (one_mul ‖A‖).symm)

@[simp] theorem leftAction_apply (A : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    leftAction A t = leftMultiply A t := rfl

/-- Right multiplication is additive in the bounded operator. -/
theorem rightMultiply_add (B₁ B₂ : H →L[𝕜] H) :
    rightMultiply (B₁ + B₂) = rightMultiply B₁ + rightMultiply B₂ := by
  ext t : 1
  apply inclusion_injective 𝕜 H
  simp [ContinuousLinearMap.comp_add]

/-- Right multiplication is linear in the bounded operator. -/
theorem rightMultiply_smul (c : 𝕜) (B : H →L[𝕜] H) :
    rightMultiply (c • B) = c • rightMultiply B := by
  ext t : 1
  apply inclusion_injective 𝕜 H
  simp

private def rightActionLinear : (H →L[𝕜] H) →ₗ[𝕜] TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H where
  toFun := rightMultiply
  map_add' := rightMultiply_add
  map_smul' := rightMultiply_smul

/-- The trace-class/bounded-operator right product as a continuous bilinear map,
curried with the bounded operator first. -/
def rightAction : (H →L[𝕜] H) →L[𝕜] TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  LinearMap.mkContinuous (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := H →L[𝕜] H)
    (F := TraceClass 𝕜 H →L[𝕜] TraceClass 𝕜 H) (σ := RingHom.id 𝕜)
    (rightActionLinear (𝕜 := 𝕜) (H := H)) 1
    (fun B => (norm_rightMultiply_le B).trans_eq (one_mul ‖B‖).symm)

@[simp] theorem rightAction_apply (B : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    rightAction B t = rightMultiply B t := rfl

end KdV.OperatorIdeals.TraceClass
