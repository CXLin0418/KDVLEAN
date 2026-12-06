import KdVLean.DegreeOneTrace
import KdVLean.OperatorIdeals.TracePowers

/-!
# The finite Schwartz traces and their legal resolvent rotation

The source degree is explicit: degree one uses the exceptional Schwartz
trace-class sandwich, and degrees n+2 use the existing actual mixed HS
product. The unused degree zero is zero. No smallness is assumed.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate BoundedContinuousFunction

namespace KdV

/-- The actual trace-class element underlying each source Schwartz trace. -/
def TTraceClass (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    ℕ → 𝓢(ℝ, ℝ) → TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ))
  | 0, _ => 0
  | 1, h => sandwichSchwartzTC κ hκ h
  | n + 2, h => tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (A κ hκ (schwartzToHMinusOne q)) (A κ hκ (schwartzToHMinusOne h)) n

/-- The source finite trace, real-valued; agreement with the complex trace is proved below. -/
def T (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (ℓ : ℕ) (h : 𝓢(ℝ, ℝ)) : ℝ :=
  (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (TTraceClass κ hκ q ℓ h)).re

/-- Degree zero is an unused totalization, with no trace of the identity. -/
@[simp]
theorem T_zero (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) : T κ hκ q 0 h = 0 := by
  simp [T, TTraceClass]

/-- The source's exceptional degree-one value uses K02. -/
@[simp]
theorem T_one (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    T κ hκ q 1 h = (2 * κ)⁻¹ * ∫ x : ℝ, h x := by
  simp [T, TTraceClass, trace_sandwich_schwartz]

/-- Degrees n+2 are the actual mixed trace used in the alpha differential. -/
theorem T_add_two (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) h =
      (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (A κ hκ (schwartzToHMinusOne q)) (A κ hκ (schwartzToHMinusOne h)) n)).re := rfl

/-- Taking the real part loses no trace information for real Schwartz profiles. -/
theorem ofReal_T (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (ℓ : ℕ) :
    (T κ hκ q ℓ h : ℂ) =
      TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (TTraceClass κ hκ q ℓ h) := by
  rcases ℓ with _ | (_ | n)
  case succ.succ =>
    have hi := trace_tcPowMul_im_eq_zero
      (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (A κ hκ (schwartzToHMinusOne q)) (A κ hκ (schwartzToHMinusOne h))
      (A_selfAdjoint κ hκ (schwartzToHMinusOne q))
      (A_selfAdjoint κ hκ (schwartzToHMinusOne h)) n
    exact Complex.ext rfl hi.symm
  all_goals simp [T, TTraceClass, trace_sandwich_schwartz]

/-- In positive higher degrees the representative is the ordered source operator product. -/
theorem inclusion_TTraceClass_add_two (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (TTraceClass κ hκ q (n + 2) h) =
      sandwichSchwartz κ hκ q ^ (n + 1) * sandwichSchwartz κ hκ h := by
  rw [TTraceClass, inclusion_tcPowMul]
  change (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
    (A κ hκ (schwartzToHMinusOne q))) ^ (n + 1) *
    (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (A κ hκ (schwartzToHMinusOne h))) = _
  rw [A_eq_sandwich_schwartz, A_eq_sandwich_schwartz]

/-- The genuine Hilbert–Schmidt factor `q S` for a real Schwartz profile. -/
def schwartzMulSqrtHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  weightedSqrtHS κ hκ
    (MemLp.ae_eq (Filter.Eventually.of_forall fun x =>
      (SchwartzMap.toBoundedContinuousFunction_apply (schwartzComplexify q) x).symm)
      ((schwartzComplexify q).memLp 2 volume))

/-- The weighted factor has precisely the bounded-operator action `q S`. -/
@[simp]
theorem inclusion_schwartzMulSqrtHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (schwartzMulSqrtHS κ hκ q) =
      (schwartzL2Multiplier (schwartzComplexify q)).comp (sqrtR0 κ hκ) := by
  exact inclusion_weightedSqrtHS κ hκ (schwartzComplexify q).toBoundedContinuousFunction _

/-- The legal two-HS factorization `(q S) (S h)` of the intermediate `q R0 h`. -/
def profileResolventProfileTC (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertSchmidt.product ℂ (Lp ℂ 2 (volume : Measure ℝ)) (schwartzMulSqrtHS κ hκ q)
    (adjointColumns (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (schwartzMulSqrtHS κ hκ h))

/-- The intermediate trace-class product is the actual ordered `q R0 h` operator. -/
@[simp]
theorem inclusion_profileResolventProfileTC (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (profileResolventProfileTC κ hκ q h) =
      schwartzL2Multiplier (schwartzComplexify q) * R0 κ hκ *
        schwartzL2Multiplier (schwartzComplexify h) := by
  rw [profileResolventProfileTC, HilbertSchmidt.inclusion_product]
  have hin (r : 𝓢(ℝ, ℝ)) :
      toOperator (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        (schwartzMulSqrtHS κ hκ r) =
        (schwartzL2Multiplier (schwartzComplexify r)).comp (sqrtR0 κ hκ) :=
    inclusion_schwartzMulSqrtHS κ hκ r
  simp only [HilbertSchmidt.inclusion, operatorInclusion_apply, toOperator_adjointColumns,
    hin, ContinuousLinearMap.adjoint_comp, (sqrtR0_selfAdjoint κ hκ).adjoint_eq,
    (schwartzL2Multiplier_real_selfAdjoint h).adjoint_eq]
  ext f : 1
  exact congrArg (schwartzL2Multiplier (schwartzComplexify q))
    (DFunLike.congr_fun (sqrtR0_sq κ hκ) (schwartzL2Multiplier (schwartzComplexify h) f))

private theorem sandwich_power_identity {M : Type*} [Monoid M] (S Q H : M) (n : ℕ) :
    (S * Q * S) ^ (n + 1) * (S * H * S) =
      S * ((Q * (S * S)) ^ n * (Q * (S * S) * H)) * S := by
  simp only [mul_assoc]
  rw [← mul_assoc ((S * (Q * S)) ^ (n + 1)) S (H * S), mul_pow_mul]
  simp [pow_succ, mul_assoc]

/-- A trace-class representative of `(R0 q)^(n+1) R0 h`, built from the legal intermediate. -/
def resolventTraceClass (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  TraceClass.leftMultiply (R0 κ hκ)
    (TraceClass.leftMultiply ((schwartzL2Multiplier (schwartzComplexify q) * R0 κ hκ) ^ n)
      (profileResolventProfileTC κ hκ q h))

/-- The resolvent representative realizes the source's ordered product, in every degree n+2. -/
@[simp]
theorem inclusion_resolventTraceClass (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (resolventTraceClass κ hκ q h n) =
      (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify q)) ^ (n + 1) *
        (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify h)) := by
  simp only [resolventTraceClass, TraceClass.inclusion_leftMultiply,
    inclusion_profileResolventProfileTC]
  change R0 κ hκ *
    ((schwartzL2Multiplier (schwartzComplexify q) * R0 κ hκ) ^ n *
      (schwartzL2Multiplier (schwartzComplexify q) * R0 κ hκ *
        schwartzL2Multiplier (schwartzComplexify h))) = _
  rw [← mul_assoc, ← mul_pow_mul]
  simp [pow_succ, mul_assoc]

private theorem TTraceClass_eq_idealAction (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    TTraceClass κ hκ q (n + 2) h =
      TraceClass.idealAction (sqrtR0 κ hκ) (sqrtR0 κ hκ)
        (TraceClass.leftMultiply ((schwartzL2Multiplier (schwartzComplexify q) * R0 κ hκ) ^ n)
          (profileResolventProfileTC κ hκ q h)) := by
  apply TraceClass.inclusion_injective ℂ (Lp ℂ 2 (volume : Measure ℝ))
  rw [inclusion_TTraceClass_add_two, TraceClass.inclusion_idealAction,
    TraceClass.inclusion_leftMultiply, inclusion_profileResolventProfileTC]
  have hp := sandwich_power_identity (sqrtR0 κ hκ)
    (schwartzL2Multiplier (schwartzComplexify q)) (schwartzL2Multiplier (schwartzComplexify h)) n
  have hs : sqrtR0 κ hκ * sqrtR0 κ hκ = R0 κ hκ := sqrtR0_sq κ hκ
  rw [hs] at hp
  exact hp

private theorem trace_sqrtR0_idealAction (κ : ℝ) (hκ : 0 < κ)
    (t : TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (TraceClass.idealAction (sqrtR0 κ hκ) (sqrtR0 κ hκ) t) =
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (TraceClass.leftMultiply (R0 κ hκ) t) := by
  have hl : TraceClass.idealAction (sqrtR0 κ hκ) (sqrtR0 κ hκ) t =
      TraceClass.leftMultiply (sqrtR0 κ hκ) (TraceClass.rightMultiply (sqrtR0 κ hκ) t) := by
    apply TraceClass.inclusion_injective ℂ (Lp ℂ 2 (volume : Measure ℝ))
    rw [TraceClass.inclusion_idealAction, TraceClass.inclusion_leftMultiply,
      TraceClass.inclusion_rightMultiply]
  have hr : TraceClass.rightMultiply (sqrtR0 κ hκ) (TraceClass.rightMultiply (sqrtR0 κ hκ) t) =
      TraceClass.rightMultiply (R0 κ hκ) t := by
    apply TraceClass.inclusion_injective ℂ (Lp ℂ 2 (volume : Measure ℝ))
    simp [ContinuousLinearMap.comp_assoc, sqrtR0_sq]
  rw [hl, ← TraceClass.trace_rightMultiply_eq_left (sqrtR0 κ hκ)
    (TraceClass.rightMultiply (sqrtR0 κ hκ) t), hr, TraceClass.trace_rightMultiply_eq_left]

/-- The complex sandwich trace equals the legal resolvent-product trace. -/
theorem ofReal_T_eq_resolvent_trace (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (T κ hκ q (n + 2) h : ℂ) =
      TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (resolventTraceClass κ hκ q h n) := by
  rw [ofReal_T, TTraceClass_eq_idealAction, trace_sqrtR0_idealAction, resolventTraceClass]

/-- K03's real-valued sandwich-to-resolvent trace identity, with degree ℓ=n+2. -/
theorem T_eq_resolvent_trace (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) h =
      (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (resolventTraceClass κ hκ q h n)).re := by
  simpa using congrArg Complex.re (ofReal_T_eq_resolvent_trace κ hκ q h n)

/-- Any trace-class realization of the source resolvent product has this same trace. -/
theorem ofReal_T_eq_resolvent_trace_of_inclusion (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) (t : TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (ht : TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) t =
      (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify q)) ^ (n + 1) *
        (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify h))) :
    (T κ hκ q (n + 2) h : ℂ) = TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) t := by
  have heq : t = resolventTraceClass κ hκ q h n :=
    TraceClass.inclusion_injective ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (ht.trans (inclusion_resolventTraceClass κ hκ q h n).symm)
  rw [heq, ofReal_T_eq_resolvent_trace]

end KdV
