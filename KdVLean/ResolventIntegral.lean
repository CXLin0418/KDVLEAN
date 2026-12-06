import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The scalar free-resolvent convolution integral

This is R02 of the approved Stage 1 source. All integrals use real Lebesgue
measure. The positive parameter κ is fixed; the shift ξ may be zero.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace KdV

/-- A single positive resolvent weight is integrable on the real line. -/
theorem integrable_resolvent_weight {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : ℝ => (x ^ 2 + κ ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_div hκ.ne').const_mul ((κ ^ 2)⁻¹)
  apply h.congr
  filter_upwards [] with x
  field_simp
  ring

/-- The product in R02 is absolutely integrable for every real shift. -/
theorem integrable_resolvent_weight_product {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    Integrable (fun x : ℝ => 1 / (((x + ξ) ^ 2 + κ ^ 2) * (x ^ 2 + κ ^ 2))) := by
  refine ((integrable_resolvent_weight hκ).const_mul ((κ ^ 2)⁻¹)).mono'
    ((continuous_const.div (by fun_prop) (fun x => by positivity)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, mul_inv]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg (x + ξ))

/-- A real primitive of the product weight when the shift is nonzero. -/
def resolventPrimitive (κ ξ x : ℝ) : ℝ :=
  (Real.arctan ((x + ξ) / κ) + Real.arctan (x / κ)) / (κ * (ξ ^ 2 + 4 * κ ^ 2)) +
    (Real.log ((x + ξ) ^ 2 + κ ^ 2) - Real.log (x ^ 2 + κ ^ 2)) /
      (ξ * (ξ ^ 2 + 4 * κ ^ 2))

/-- The primitive differentiates to the source integrand without a complex contour argument. -/
theorem hasDerivAt_resolventPrimitive {κ : ℝ} (hκ : 0 < κ) {ξ : ℝ}
    (hξ : ξ ≠ 0) (x : ℝ) :
    HasDerivAt (resolventPrimitive κ ξ)
      (1 / (((x + ξ) ^ 2 + κ ^ 2) * (x ^ 2 + κ ^ 2))) x := by
  have hA := ((((hasDerivAt_id x).add_const ξ).div_const κ).arctan.add
    (((hasDerivAt_id x).div_const κ).arctan)).div_const (κ * (ξ ^ 2 + 4 * κ ^ 2))
  have hL := (((((hasDerivAt_id x).add_const ξ).pow 2).add_const (κ ^ 2)).log
    (show (x + ξ) ^ 2 + κ ^ 2 ≠ 0 by positivity)).sub
      ((((hasDerivAt_id x).pow 2).add_const (κ ^ 2)).log
        (show x ^ 2 + κ ^ 2 ≠ 0 by positivity))
  apply (hA.add (hL.div_const (ξ * (ξ ^ 2 + 4 * κ ^ 2)))).congr_deriv
  dsimp
  field_simp
  ring

/-- The two quadratic weights have ratio tending to one at either infinite endpoint. -/
theorem tendsto_resolvent_weight_ratio {l : Filter ℝ} (κ ξ : ℝ)
    (hi : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x : ℝ => ((x + ξ) ^ 2 + κ ^ 2) / (x ^ 2 + κ ^ 2)) l (𝓝 1) := by
  have hnum : Tendsto (fun x : ℝ => (1 + ξ * x⁻¹) ^ 2 + (κ * x⁻¹) ^ 2) l (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul ξ)).pow 2).add
      ((hi.const_mul κ).pow 2)
  have hden : Tendsto (fun x : ℝ => 1 + (κ * x⁻¹) ^ 2) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hi.const_mul κ).pow 2)
  have h := hnum.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [hne] with x hx
  dsimp
  field_simp

/-- The logarithmic part of the primitive vanishes at both infinite endpoints. -/
theorem tendsto_resolvent_log_difference {l : Filter ℝ} {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ)
    (hi : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x : ℝ => Real.log ((x + ξ) ^ 2 + κ ^ 2) - Real.log (x ^ 2 + κ ^ 2))
      l (𝓝 0) := by
  have h := (tendsto_resolvent_weight_ratio κ ξ hi hne).log one_ne_zero
  have hpos (x : ℝ) : x ^ 2 + κ ^ 2 ≠ 0 := by positivity
  simpa [Real.log_div (hpos _) (hpos _)] using h

/-- The positive-infinity endpoint of the nonzero-shift primitive. -/
theorem tendsto_resolventPrimitive_atTop {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    Tendsto (resolventPrimitive κ ξ) atTop (𝓝 (Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)))) := by
  have hshift : Tendsto (fun x : ℝ => (x + ξ) / κ) atTop atTop :=
    Tendsto.atTop_div_const hκ (tendsto_atTop_add_const_right atTop ξ tendsto_id)
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hshift
  have hb := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Tendsto.atTop_div_const hκ (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have hl := tendsto_resolvent_log_difference hκ ξ tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  unfold resolventPrimitive
  simpa [Function.comp_def, ← add_div] using
    ((ha.add hb).div_const (κ * (ξ ^ 2 + 4 * κ ^ 2))).add
      (hl.div_const (ξ * (ξ ^ 2 + 4 * κ ^ 2)))

/-- The negative-infinity endpoint of the nonzero-shift primitive. -/
theorem tendsto_resolventPrimitive_atBot {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    Tendsto (resolventPrimitive κ ξ) atBot (𝓝 (-Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)))) := by
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
    (Tendsto.atBot_div_const hκ (tendsto_atBot_add_const_right atBot ξ tendsto_id))
  have hb := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
    (Tendsto.atBot_div_const hκ (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot))
  have hl := tendsto_resolvent_log_difference hκ ξ tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  unfold resolventPrimitive
  simpa [Function.comp_def, ← neg_add, ← add_div] using
    ((ha.add hb).div_const (κ * (ξ ^ 2 + 4 * κ ^ 2))).add
      (hl.div_const (ξ * (ξ ^ 2 + 4 * κ ^ 2)))

/-- R02 for a nonzero shift, with absolute integrability established independently. -/
theorem resolvent_weight_convolution_of_ne_zero {κ : ℝ} (hκ : 0 < κ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ x : ℝ, 1 / (((x + ξ) ^ 2 + κ ^ 2) * (x ^ 2 + κ ^ 2))) =
      2 * Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)) := by
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_resolventPrimitive hκ hξ)
    (integrable_resolvent_weight_product hκ ξ) (tendsto_resolventPrimitive_atBot hκ ξ)
    (tendsto_resolventPrimitive_atTop hκ ξ)
  simpa [neg_div, sub_neg_eq_add, ← two_mul, ← mul_div_assoc] using h

/-- The primitive for the removable zero-shift case. -/
def squaredResolventPrimitive (κ x : ℝ) : ℝ :=
  Real.arctan (x / κ) / (2 * κ ^ 3) + (x / (x ^ 2 + κ ^ 2)) / (2 * κ ^ 2)

/-- The zero-shift primitive differentiates to the squared resolvent weight. -/
theorem hasDerivAt_squaredResolventPrimitive {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    HasDerivAt (squaredResolventPrimitive κ) (1 / ((x ^ 2 + κ ^ 2) ^ 2)) x := by
  have hA := (((hasDerivAt_id x).div_const κ).arctan).div_const (2 * κ ^ 3)
  have hR := ((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).add_const (κ ^ 2))
    (show x ^ 2 + κ ^ 2 ≠ 0 by positivity)).div_const (2 * κ ^ 2)
  apply (hA.add hR).congr_deriv
  dsimp
  field_simp
  ring

/-- The rational correction in the zero-shift primitive vanishes at infinity. -/
theorem tendsto_linear_resolvent_weight {l : Filter ℝ} (κ : ℝ)
    (hi : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x : ℝ => x / (x ^ 2 + κ ^ 2)) l (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ => 1 + (κ * x⁻¹) ^ 2) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hi.const_mul κ).pow 2)
  have h : Tendsto (fun x : ℝ => x⁻¹ / (1 + (κ * x⁻¹) ^ 2)) l (𝓝 0) := by
    simpa [Pi.div_def] using hi.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
  apply h.congr'
  filter_upwards [hne] with x hx
  field_simp

/-- The positive-infinity endpoint in the zero-shift case. -/
theorem tendsto_squaredResolventPrimitive_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (squaredResolventPrimitive κ) atTop (𝓝 (Real.pi / (4 * κ ^ 3))) := by
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Tendsto.atTop_div_const hκ (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have hr := tendsto_linear_resolvent_weight κ tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  unfold squaredResolventPrimitive
  convert (ha.div_const (2 * κ ^ 3)).add (hr.div_const (2 * κ ^ 2)) using 1
  · rfl
  · congr 1
    ring

/-- The negative-infinity endpoint in the zero-shift case follows by oddness. -/
theorem tendsto_squaredResolventPrimitive_atBot {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (squaredResolventPrimitive κ) atBot (𝓝 (-Real.pi / (4 * κ ^ 3))) := by
  have h := (tendsto_squaredResolventPrimitive_atTop hκ).neg.comp tendsto_neg_atBot_atTop
  unfold squaredResolventPrimitive
  simpa [squaredResolventPrimitive, Function.comp_def, neg_div, add_comm] using h

/-- The squared-weight integral, which is the removable zero-shift case of R02. -/
theorem integral_squared_resolvent_weight {κ : ℝ} (hκ : 0 < κ) :
    (∫ x : ℝ, 1 / ((x ^ 2 + κ ^ 2) ^ 2)) = Real.pi / (2 * κ ^ 3) := by
  have hi : Integrable (fun x : ℝ => 1 / ((x ^ 2 + κ ^ 2) ^ 2)) := by
    simpa [pow_two] using integrable_resolvent_weight_product hκ 0
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_squaredResolventPrimitive hκ) hi
    (tendsto_squaredResolventPrimitive_atBot hκ) (tendsto_squaredResolventPrimitive_atTop hκ)]
  ring

/-- The exact scalar convolution integral in the source normalization, including zero shift. -/
theorem resolvent_weight_convolution {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    (∫ x : ℝ, 1 / (((x + ξ) ^ 2 + κ ^ 2) * (x ^ 2 + κ ^ 2))) =
      2 * Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, add_zero, zero_pow two_ne_zero, zero_add, ← pow_two]
    rw [integral_squared_resolvent_weight hκ]
    ring
  · exact resolvent_weight_convolution_of_ne_zero hκ hξ

end KdV
