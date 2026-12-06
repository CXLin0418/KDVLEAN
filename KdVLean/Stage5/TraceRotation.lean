import KdVLean.Stage5.GreenOperator
import KdVLean.Stage5.Alpha
import Mathlib.Analysis.PSeries

/-! Rotating bounded resolvent square roots in legal periodic trace-class products. -/

noncomputable section
open KdV.OperatorIdeals
namespace KdV.Stage5

/-- In dimension one the resolvent weights are summable, including the separate constant mode. -/
theorem resolventWeight_summable (κ : ℝ) : 0 < κ → Summable (resolventWeight κ) := by
  intro hκ
  have hz := (hasSum_ite_eq (0 : ℤ) ((κ ^ 2)⁻¹)).summable
  have hp := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  apply (hz.add hp).of_nonneg_of_le (fun j => by unfold resolventWeight; positivity)
  intro j
  by_cases hj : j = 0
  · simp [hj, resolventWeight, frequency]
  · have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hf : (j : ℝ) ^ 2 ≤ frequency j ^ 2 := by
      have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi, sq_nonneg (2 * Real.pi - 1)]
      simpa only [one_mul, frequency, mul_pow] using mul_le_mul_of_nonneg_right hπ (sq_nonneg (j : ℝ))
    change resolventWeight κ j ≤ (if j = 0 then (κ ^ 2)⁻¹ else 0) + 1 / (j : ℝ) ^ 2
    simp only [hj, ↓reduceIte, zero_add, resolventWeight, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hj') (hf.trans (le_add_of_nonneg_right (sq_nonneg κ)))

/-- The periodic square root is Hilbert–Schmidt since its squared eigenvalues have finite sum. -/
theorem circleSqrtR0_hilbertSchmidt (κ : ℝ) (hκ : 0 < κ) :
    IsHilbertSchmidt (fourierBasis (T := 1)) (circleSqrtR0 κ hκ) := by
  have hs (n : ℤ) : ‖circleSqrtR0 κ hκ ((fourierBasis (T := 1)) n)‖ ^ 2 = resolventWeight κ n := by
    rw [circleSqrtR0_basis, norm_smul, (fourierBasis (T := 1)).orthonormal.1 n, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
    rfl
  apply memℓp_gen
  have ht := (resolventWeight_summable κ hκ).congr (fun n => (hs n).symm)
  simpa using ht

private def middle (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) : TraceClass ℂ CircleL2 :=
  let b := fourierBasis (T := (1 : ℝ))
  let root := ofOperator b (circleSqrtR0 κ hκ) (circleSqrtR0_hilbertSchmidt κ hκ)
  hsProduct b (hsPowSucc b (weightedGreenColumns κ q.complexWeight) n)
    (leftMultiply (profileMultiplier h) root)

private theorem middle_inclusion (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) :
    TraceClass.inclusion ℂ CircleL2 (middle κ hκ n q h) =
      ((profileMultiplier q * circleR0 κ hκ) ^ (n + 1)) * (profileMultiplier h * circleSqrtR0 κ hκ) := by
  simp only [middle, inclusion_hsProduct, toOperator_hsPowSucc, weightedGreen_toOperator κ hκ,
    continuousMultiplier_profile, toOperator_leftMultiply, toOperator_ofOperator, ContinuousLinearMap.mul_def]

private theorem move_root {M : Type*} [Monoid M] (S Q H : M) (m : ℕ) :
    (S * (Q * S)) ^ m * (S * (H * S)) = S * ((Q * (S * S)) ^ m * (H * S)) := by
  rw [← mul_assoc, mul_pow_mul]
  simp only [mul_assoc]

private theorem sandwich_left (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) :
    tcPowMul (fourierBasis (T := 1)) (sandwichHS κ hκ (toSobolev (-1) q))
      (sandwichHS κ hκ (toSobolev (-1) h)) n = TraceClass.leftMultiply (circleSqrtR0 κ hκ) (middle κ hκ n q h) := by
  apply TraceClass.inclusion_injective ℂ CircleL2
  rw [inclusion_tcPowMul, sandwichHS_toOperator_smooth, sandwichHS_toOperator_smooth,
    TraceClass.inclusion_leftMultiply, middle_inclusion, ← circleSqrtR0_sq κ hκ]
  exact move_root (circleSqrtR0 κ hκ) (profileMultiplier q) (profileMultiplier h) (n + 1)

private theorem green_right (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) :
    tcPowMul (fourierBasis (T := 1)) (weightedGreenColumns κ q.complexWeight)
      (weightedGreenColumns κ h.complexWeight) n = TraceClass.rightMultiply (circleSqrtR0 κ hκ) (middle κ hκ n q h) := by
  apply TraceClass.inclusion_injective ℂ CircleL2
  simp only [inclusion_tcPowMul, weightedGreen_toOperator κ hκ, continuousMultiplier_profile,
    TraceClass.inclusion_rightMultiply, middle_inclusion]
  change (profileMultiplier q * circleR0 κ hκ) ^ (n + 1) * (profileMultiplier h * circleR0 κ hκ) =
    (((profileMultiplier q * circleR0 κ hκ) ^ (n + 1)) * (profileMultiplier h * circleSqrtR0 κ hκ)) * circleSqrtR0 κ hκ
  rw [mul_assoc, mul_assoc (profileMultiplier h), show circleSqrtR0 κ hκ * circleSqrtR0 κ hκ = circleR0 κ hκ from circleSqrtR0_sq κ hκ]

/-- Trace cyclicity at a trace-class middle factor identifies the mixed weighted-kernel product. -/
theorem mixedTrace_eq_weightedGreen (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) :
    mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) h) =
      TraceClass.trace ℂ CircleL2 (tcPowMul (fourierBasis (T := 1))
        (weightedGreenColumns κ q.complexWeight) (weightedGreenColumns κ h.complexWeight) n) := by
  rw [mixedTrace, sandwich_left, green_right κ hκ, TraceClass.trace_rightMultiply_eq_left]

/-- The pure degree-n+2 sandwich trace has the corresponding periodic kernel realization. -/
theorem powerTrace_eq_weightedGreen (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Profile) :
    powerTrace κ hκ n (toSobolev (-1) q) = TraceClass.trace ℂ CircleL2
      (tcPow (fourierBasis (T := 1)) (weightedGreenColumns κ q.complexWeight) n) :=
  mixedTrace_eq_weightedGreen κ hκ n q q

end KdV.Stage5
