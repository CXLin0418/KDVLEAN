import KdVLean.Stage5.Negative
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fourier control of the periodic supremum at the intermediate order 2/3. -/

noncomputable section
open MeasureTheory
namespace KdV.Stage5

theorem twoThirds_weight_summable : Summable (fun j : ℤ => (1 + frequency j ^ 2) ^ (-2/3 : ℝ)) := by
  apply Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 4/3))
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with j hj
  have hpos : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (2 * Real.pi - 1)]
  have hw : (j : ℝ) ^ 2 ≤ 1 + frequency j ^ 2 := by
    unfold frequency
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (j : ℝ))]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    show -(4/3 : ℝ) = 2 * (-2/3) by ring, Real.rpow_mul hpos.le, Real.rpow_two, sq_abs]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (by exact_mod_cast hj)) hw (by norm_num)

private theorem coefficient_bound (q : Profile) (F : Finset ℤ) :
    ∑ j ∈ F, ‖q.coeff j‖ ≤ Real.sqrt (∑' j : ℤ, (1 + frequency j ^ 2) ^ (-2/3 : ℝ)) * ‖toSobolev (2/3) q‖ := by
  let f := fun j : ℤ => (1 + frequency j ^ 2) ^ (-2/3 : ℝ)
  let g := fun j : ℤ => (1 + frequency j ^ 2) ^ (2/3 : ℝ) * ‖q.coeff j‖ ^ 2
  have hf (j : ℤ) : 0 ≤ f j := by dsimp [f]; positivity
  have hg (j : ℤ) : 0 ≤ g j := by dsimp [g]; positivity
  have he (j : ℤ) : Real.sqrt (f j) * Real.sqrt (g j) = ‖q.coeff j‖ := by
    rw [← Real.sqrt_mul (hf j)]
    dsimp only [f, g]
    rw [← mul_assoc, ← Real.rpow_add (by positivity), show (-2/3 : ℝ) + 2/3 = 0 by ring,
      Real.rpow_zero, one_mul, Real.sqrt_sq (norm_nonneg _)]
  have hcs := Real.sum_sqrt_mul_sqrt_le F hf hg
  simp_rw [he] at hcs
  have hs := smooth_weighted_summable q (2/3)
  have hgs : HasSum g (‖toSobolev (2/3) q‖ ^ 2) := (norm_toSobolev_sq _ _).symm ▸ hs.hasSum
  refine hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact Real.sqrt_le_sqrt (twoThirds_weight_summable.sum_le_tsum F (fun j _ => hf j))
  · simpa only [hgs.tsum_eq, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (hgs.summable.sum_le_tsum F (fun j _ => hg j))

theorem sup_le_twoThirds (q : Profile) : ‖q.toContinuousMap‖ ≤
    Real.sqrt (∑' j : ℤ, (1 + frequency j ^ 2) ^ (-2/3 : ℝ)) * ‖toSobolev (2/3) q‖ := by
  have hnorm := summable_of_sum_le (fun j : ℤ => norm_nonneg (q.coeff j)) (coefficient_bound q)
  have hs : Summable (fourierCoeff q.complexWeight) := hnorm.of_norm
  have htotal := Real.tsum_le_of_sum_le (fun j : ℤ => norm_nonneg (q.coeff j)) (coefficient_bound q)
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
  intro x
  have he := has_pointwise_sum_fourier_series_of_summable hs x
  have hcoeff (j : ℤ) : fourierCoeff q.complexWeight j = q.coeff j := rfl
  have hsum : Summable (fun j : ℤ => ‖fourierCoeff q.complexWeight j • fourier j x‖) := by
    simpa only [norm_smul, fourier_apply, Circle.norm_coe, mul_one, hcoeff] using hnorm
  calc
    ‖q.toContinuousMap x‖ = ‖q.complexWeight x‖ := (Complex.norm_real _).symm
    _ = _ := congrArg norm he.tsum_eq.symm
    _ ≤ _ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := by
      simpa only [norm_smul, fourier_apply, Circle.norm_coe, mul_one, hcoeff] using htotal

end KdV.Stage5
