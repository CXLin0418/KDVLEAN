import KdVLean.SandwichExtension

/-!
# The pointwise large-kappa condition

R05 specializes the proved fixed-parameter bound when kappa is at least one.
The strict smallness condition concerns one profile; it supplies no trajectory
admissibility or global flow assertion.
-/

noncomputable section

namespace KdV

/-- R05: the source upper HS bound in the actual H-minus-one normalization. -/
theorem A_hsNorm_sq_le (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ) (q : HMinusOne) :
    ‖A κ hκ q‖ ^ 2 ≤ ‖q‖ ^ 2 / κ := by
  have hc : max (1 : ℝ) ((4 * κ ^ 2)⁻¹) = 1 :=
    max_eq_left (inv_le_one_of_one_le₀ (by nlinarith))
  have hs := pow_le_pow_left₀ (norm_nonneg _) (A_norm_le κ hκ q) 2
  rw [hc, mul_one, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hκ.le)] at hs
  simpa [div_eq_mul_inv, mul_comm] using hs

/-- R05: the stated large-kappa condition gives strict HS smallness at this profile. -/
theorem A_small_of_kappa_large (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hlarge : 1 + ‖q‖ ^ 2 ≤ κ) : ‖A κ hκ q‖ < 1 := by
  have hs := (A_hsNorm_sq_le κ hκ (by nlinarith [sq_nonneg ‖q‖]) q).trans_lt
    ((div_lt_one hκ).mpr (by linarith))
  nlinarith [norm_nonneg (A κ hκ q)]

end KdV
