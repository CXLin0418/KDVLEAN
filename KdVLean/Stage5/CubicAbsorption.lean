import KdVLean.Stage5.Hamiltonians
import KdVLean.Stage5.Integer
import Mathlib.Analysis.MeanInequalities

/-! Absorption of the cubic correction using the full-period Gagliardo–Nirenberg estimate. -/

noncomputable section
open MeasureTheory
namespace KdV.Stage5

/-- The cubic mass term is present even for a nonzero constant profile. -/
def cubicAllowance (Z : ℝ) : ℝ :=
  2*Z^3 + ((3/4 : ℝ) * (2 : ℝ)^(5/3 : ℝ)) * Z^(10/3 : ℝ)

private theorem mass_integral (q : Profile) :
    (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) = ‖toSobolev 0 q‖ ^ 2 := by
  rw [← mass_eq_norm_zero_sq]
  simpa only [momentQ, mul_zero, pow_zero, one_mul] using (fourierCoeff_parseval q).tsum_eq.symm

private theorem dx_integral (q : Profile) :
    (∫ x in (0 : ℝ)..1, deriv q.pullback x ^ 2) = momentQ 1 q := by
  rw [momentQ_eq_integral]
  change _ = ∫ x in (0 : ℝ)..1, iteratedDeriv 1 q.pullback x ^ 2
  simp only [iteratedDeriv_one]

private theorem cubic_pointwise (q : Profile) (x : ℝ) :
    |q.pullback x| ≤ ‖toSobolev 0 q‖ + Real.sqrt (2*‖toSobolev 0 q‖*Real.sqrt (momentQ 1 q)) := by
  let Z := ‖toSobolev 0 q‖
  let X := momentQ 1 q
  have hp : Function.Periodic q.pullback 1 := fun t =>
    congrArg q.toContinuousMap (AddCircle.coe_add_period (1 : ℝ) t)
  have h := periodic_first_derivative_bound q.pullback q.smooth hp x
  rw [mass_integral, dx_integral, Real.sqrt_sq (norm_nonneg _)] at h
  have hZ : 0 ≤ Z := norm_nonneg _
  have hn : 0 ≤ 2 * Z * Real.sqrt X := by positivity
  have ht := Real.sq_sqrt hn
  change |q.pullback x| ≤ Z + Real.sqrt (2 * Z * Real.sqrt X)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  change (q.pullback x)^2 ≤ Z^2 + 2*Z*Real.sqrt X at h
  nlinarith [mul_nonneg hZ (Real.sqrt_nonneg (2 * Z * Real.sqrt X))]

private theorem cubic_young {X Z : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    2 * Real.sqrt (2*Z*Real.sqrt X) * Z^2 ≤ X/2 + ((3/4 : ℝ) * (2 : ℝ)^(5/3 : ℝ)) * Z^(10/3:ℝ) := by
  let a := (2*X)^(1/4:ℝ)
  let b := (2:ℝ)^(5/4:ℝ) * Z^(5/2:ℝ)
  have hy := Real.young_inequality_of_nonneg (a := a) (b := b) (p := 4) (q := 4/3)
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) (by norm_num [Real.holderConjugate_iff])
  have ha : a^(4:ℝ)=2*X := by
    rw [show a=(2*X)^(1/4:ℝ) from rfl, ← Real.rpow_mul (by positivity : 0 ≤ 2*X)]
    norm_num
  have hb : b^(4/3:ℝ) = (2:ℝ)^(5/3:ℝ)*Z^(10/3:ℝ) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_mul hZ]
    norm_num
  have heq : 2 * Real.sqrt (2*Z*Real.sqrt X) * Z^2 = a*b := by
    simp only [a,b,Real.sqrt_eq_rpow]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num : (0:ℝ)≤2) hZ,
      ← Real.rpow_mul hX, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX]
    have hz : Z^(1/2:ℝ)*Z^2=Z^(5/2:ℝ) := by
      rw [← Real.rpow_natCast Z 2, ← Real.rpow_add_of_nonneg hZ (by norm_num) (by norm_num)]
      norm_num
    have htwo : (2:ℝ)*(2:ℝ)^(1/2:ℝ) = (2:ℝ)^(1/4:ℝ) * (2:ℝ)^(5/4:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [show (1/2:ℝ)*(1/2)=1/4 by norm_num]
    linear_combination (X^(1/4:ℝ) * (Z^(1/2:ℝ)*Z^2)) * htwo +
      ((2:ℝ)^(1/4:ℝ) * (2:ℝ)^(5/4:ℝ)* X^(1/4:ℝ)) * hz
  rw [ha,hb] at hy
  rw [heq]
  linarith only [hy]

theorem cubic_absorption : ∀ q : Profile, |P 1 q| ≤ momentQ 1 q / 2 + cubicAllowance ‖toSobolev 0 q‖ := by
  intro q
  let Z := ‖toSobolev 0 q‖
  let X := momentQ 1 q
  let S := Z + Real.sqrt (2 * Z * Real.sqrt X)
  have hZ : 0 ≤ Z := norm_nonneg _
  have hX : 0 ≤ X := by
    rw [show X = momentQ 1 q from rfl, ← dx_integral]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hc := q.smooth.continuous
  have hi : |∫ x in (0 : ℝ)..1, q.pullback x ^ 3| ≤ S * Z^2 := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, |q.pullback x ^ 3| := by
        simpa only [intervalIntegral.integral_of_le zero_le_one] using
          (abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc 0 1)) (f := fun x => q.pullback x^3))
      _ ≤ ∫ x in (0 : ℝ)..1, S * q.pullback x^2 := by
        apply intervalIntegral.integral_mono_on zero_le_one ((hc.pow 3).abs.intervalIntegrable _ _)
          ((continuous_const.mul (hc.pow 2)).intervalIntegrable _ _)
        intro x _
        change |q.pullback x ^ 3| ≤ S * q.pullback x ^ 2
        rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (cubic_pointwise q x) (sq_nonneg _)
      _ = _ := by rw [intervalIntegral.integral_const_mul, mass_integral]
  have hy := cubic_young hX hZ
  rw [P_one, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  change _ ≤ X / 2 + cubicAllowance Z
  dsimp only [S] at hi
  unfold cubicAllowance
  linarith only [mul_le_mul_of_nonneg_left hi (zero_le_two : (0 : ℝ) ≤ 2), hy]

end KdV.Stage5
