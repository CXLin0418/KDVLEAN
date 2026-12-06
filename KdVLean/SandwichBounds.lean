import KdVLean.SandwichKernel
import KdVLean.SobolevReal

/-!
# Fixed-parameter bounds before the H-minus-one extension

R04 requires a bound for every positive kappa. It is derived directly from
R03 and the exact source Sobolev norm, without using the downstream R05 node.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap

namespace KdV

/-- The fixed-positive-kappa comparison with the source H-minus-one weight. -/
theorem resolvent_sobolev_weight_le (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    (ξ ^ 2 + 4 * κ ^ 2)⁻¹ ≤ max 1 ((4 * κ ^ 2)⁻¹) * (1 + ξ ^ 2)⁻¹ := by
  rw [← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left 1 ((4 * κ ^ 2)⁻¹)) (sq_nonneg ξ),
    mul_le_mul_of_nonneg_right (le_max_right 1 ((4 * κ ^ 2)⁻¹))
      (show 0 ≤ 4 * κ ^ 2 by positivity),
    inv_mul_cancel₀ (show 4 * κ ^ 2 ≠ 0 by positivity)]

/-- The weighted Fourier integral used by R03 is absolutely integrable. -/
theorem integrable_schwartz_resolvent_norm (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ => ‖angularFourierSchwartz q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2)) := by
  refine ((integrable_sobolev_norm_integrand (-1) q).const_mul
    (max 1 ((4 * κ ^ 2)⁻¹))).mono_nonneg
      (((angularFourierSchwartz q).continuous.norm.pow 2).div (by fun_prop)
        (fun ξ => by positivity)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by positivity) ?_
  filter_upwards [] with ξ
  simpa [Real.rpow_neg_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (resolvent_sobolev_weight_le κ hκ ξ)
      (sq_nonneg ‖angularFourierSchwartz q ξ‖)

/-- R04's squared bound before extension, valid for every positive kappa. -/
theorem sandwichSchwartzHS_bound_sq (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    ‖sandwichSchwartzHS κ hκ q‖ ^ 2 ≤
      (κ⁻¹ * max 1 ((4 * κ ^ 2)⁻¹)) * ‖schwartzToHMinusOne q‖ ^ 2 := by
  rw [sandwich_schwartz_hsNorm_sq, norm_schwartzToSobolevReal_sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply integral_mono (integrable_schwartz_resolvent_norm κ hκ (schwartzComplexify q))
    ((integrable_sobolev_norm_integrand (-1) (schwartzComplexify q)).const_mul _)
  intro ξ
  simpa [Real.rpow_neg_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (resolvent_sobolev_weight_le κ hκ ξ)
      (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)

/-- The norm estimate needed by the dense real-linear extension API. -/
theorem sandwichSchwartzHS_bound (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    ‖sandwichSchwartzHS κ hκ q‖ ≤
      Real.sqrt (κ⁻¹ * max 1 ((4 * κ ^ 2)⁻¹)) * ‖schwartzToHMinusOne q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact sandwichSchwartzHS_bound_sq κ hκ q

/-- The concrete HS sandwich is additive in the real Schwartz profile. -/
theorem sandwichSchwartzHS_add (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    sandwichSchwartzHS κ hκ (q + h) = sandwichSchwartzHS κ hκ q + sandwichSchwartzHS κ hκ h := by
  simp only [sandwichSchwartzHS, ← kernelToHS_toLp, ← map_add]
  congr 2
  apply MemLp.toLp_congr _
    ((sandwichFourierKernel_memLp κ hκ q).add (sandwichFourierKernel_memLp κ hκ h))
  filter_upwards [] with z
  simp [sandwichFourierKernel, mul_add, add_mul, smul_add]

/-- Real profile scaling gives real scalar multiplication in the complex HS space. -/
theorem sandwichSchwartzHS_smul (κ : ℝ) (hκ : 0 < κ) (a : ℝ) (q : 𝓢(ℝ, ℝ)) :
    sandwichSchwartzHS κ hκ (a • q) = a • sandwichSchwartzHS κ hκ q := by
  simp only [sandwichSchwartzHS, ← kernelToHS_toLp]
  rw [← (HilbertSchmidt.conjugate angularFourierL2.symm).map_smul_of_tower a,
    ← LinearMapClass.map_smul_of_tower (kernelToHS (volume : Measure ℝ)) a]
  congr 2
  apply MemLp.toLp_congr _ ((sandwichFourierKernel_memLp κ hκ q).const_smul a)
  filter_upwards [] with z
  simp [sandwichFourierKernel, LinearMapClass.map_smul_of_tower angularFourierSchwartz,
    mul_assoc, mul_comm, mul_left_comm]

/-- The actual Schwartz sandwich, bundled over the real profile scalar field. -/
def sandwichSchwartzHSLinear (κ : ℝ) (hκ : 0 < κ) :
    𝓢(ℝ, ℝ) →ₗ[ℝ] HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  toFun := sandwichSchwartzHS κ hκ
  map_add' := sandwichSchwartzHS_add κ hκ
  map_smul' := sandwichSchwartzHS_smul κ hκ

@[simp]
theorem sandwichSchwartzHSLinear_apply (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    sandwichSchwartzHSLinear κ hκ q = sandwichSchwartzHS κ hκ q := rfl

end KdV
