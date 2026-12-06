import KdVLean.FreeKernel
import KdVLean.SchwartzCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar integration by parts across two Green-kernel cusps

The product g(a-x)g(x-b) is exponential on the outer intervals and constant
between a and b. Boundary primitives package the three integrations by parts
without taking a classical derivative at either cusp.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap Topology

namespace KdV

/-- A real Schwartz profile times the normalized left exponential is integrable on its half-line. -/
theorem schwartz_mul_exp_integrableOn_Iic (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => q x * Real.exp (c * (x - a))) (Iic a) := by
  have hi := (integrableOn_exp_mul_Iic hc a).bdd_mul q.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => schwartz_norm_bound q x))
  simpa [IntegrableOn, mul_sub, Real.exp_sub, mul_div_assoc] using hi.div_const (Real.exp (c * a))

/-- A real Schwartz profile times the normalized right exponential is integrable on its half-line. -/
theorem schwartz_mul_exp_integrableOn_Ioi (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : c < 0) :
    IntegrableOn (fun x : ℝ => q x * Real.exp (c * (x - a))) (Ioi a) := by
  have hi := (integrableOn_exp_mul_Ioi hc a).bdd_mul q.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => schwartz_norm_bound q x))
  simpa [IntegrableOn, mul_sub, Real.exp_sub, mul_div_assoc] using hi.div_const (Real.exp (c * a))

/-- The left exponential boundary factor tends to zero at minus infinity. -/
theorem tendsto_schwartz_mul_exp_atBot (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => q x * Real.exp (c * (x - a))) atBot (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (c * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
  simpa [mul_sub, Real.exp_sub, mul_div_assoc] using
    ((q.tendsto_cocompact.mono_left atBot_le_cocompact).mul he).div_const (Real.exp (c * a))

/-- The right exponential boundary factor tends to zero at plus infinity. -/
theorem tendsto_schwartz_mul_exp_atTop (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : c < 0) :
    Tendsto (fun x : ℝ => q x * Real.exp (c * (x - a))) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (c * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
  simpa [mul_sub, Real.exp_sub, mul_div_assoc] using
    ((q.tendsto_cocompact.mono_left atTop_le_cocompact).mul he).div_const (Real.exp (c * a))

private theorem hasDerivAt_exp_boundaryPrimitive (q : 𝓢(ℝ, ℝ)) (c a x : ℝ) :
    HasDerivAt (fun y : ℝ =>
      (-deriv (deriv (q : ℝ → ℝ)) y + c * deriv (q : ℝ → ℝ) y) *
        Real.exp (c * (y - a)))
      ((-deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) *
        Real.exp (c * (x - a))) x := by
  convert (((schwartz_deriv (schwartz_deriv q)).hasDerivAt x).neg.add
    (((schwartz_deriv q).hasDerivAt x).const_mul c)).mul
    ((((hasDerivAt_id x).sub_const a).const_mul c).exp) using 1
  · rfl
  · change (-deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) *
        Real.exp (c * (x - a)) =
      (-deriv (deriv (deriv (q : ℝ → ℝ))) x + c * deriv (deriv (q : ℝ → ℝ)) x) *
        Real.exp (c * (x - a)) +
      (-deriv (deriv (q : ℝ → ℝ)) x + c * deriv (q : ℝ → ℝ) x) *
        (Real.exp (c * (x - a)) * (c * 1))
    ring

/-- The third-derivative combination on the left half-line, including its endpoint term. -/
theorem integral_exp_boundaryPrimitive_Iic (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : 0 < c) :
    (∫ x in Iic a,
      (-deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) *
        Real.exp (c * (x - a))) =
      -deriv (deriv (q : ℝ → ℝ)) a + c * deriv (q : ℝ → ℝ) a := by
  have hi := schwartz_mul_exp_integrableOn_Iic
    (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)) + c ^ 2 • schwartz_deriv q) c a hc
  have hz := tendsto_schwartz_mul_exp_atBot
    (-schwartz_deriv (schwartz_deriv q) + c • schwartz_deriv q) c a hc
  simpa using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => hasDerivAt_exp_boundaryPrimitive q c a x) hi hz

/-- The third-derivative combination on the right half-line, with the opposite boundary sign. -/
theorem integral_exp_boundaryPrimitive_Ioi (q : 𝓢(ℝ, ℝ)) (c a : ℝ) (hc : c < 0) :
    (∫ x in Ioi a,
      (-deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) *
        Real.exp (c * (x - a))) =
      deriv (deriv (q : ℝ → ℝ)) a - c * deriv (q : ℝ → ℝ) a := by
  have hi := schwartz_mul_exp_integrableOn_Ioi
    (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)) + c ^ 2 • schwartz_deriv q) c a hc
  have hz := tendsto_schwartz_mul_exp_atTop
    (-schwartz_deriv (schwartz_deriv q) + c • schwartz_deriv q) c a hc
  simpa [neg_add_rev, sub_eq_add_neg, add_comm] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hasDerivAt_exp_boundaryPrimitive q c a x) hi hz

/-- The middle interval has constant kernel weight; its primitive has no exponential factor. -/
theorem integral_boundaryPrimitive_Ioc (q : 𝓢(ℝ, ℝ)) (c a b : ℝ) (hab : a ≤ b) :
    (∫ x in Ioc a b,
      -deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) =
      (-deriv (deriv (q : ℝ → ℝ)) b + c ^ 2 * q b) -
        (-deriv (deriv (q : ℝ → ℝ)) a + c ^ 2 * q a) := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ =>
      -deriv (deriv (q : ℝ → ℝ)) y + c ^ 2 * q y)
      (-deriv (deriv (deriv (q : ℝ → ℝ))) x + c ^ 2 * deriv (q : ℝ → ℝ) x) x :=
    fun x => ((schwartz_deriv (schwartz_deriv q)).hasDerivAt x).neg.add
      ((q.hasDerivAt x).const_mul (c ^ 2))
  simpa [intervalIntegral.integral_of_le hab] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((-schwartz_deriv (schwartz_deriv (schwartz_deriv q)) +
        c ^ 2 • schwartz_deriv q).integrable.intervalIntegrable (a := a) (b := b))

/-- To the left of both cusps the product is a normalized growing exponential. -/
theorem freeKernel_product_left (κ a b x : ℝ) (hab : a ≤ b) (hx : x ≤ a) :
    freeKernel κ (a - x) * freeKernel κ (x - b) =
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) * Real.exp (2 * κ * (x - a)) := by
  simp only [freeKernel, abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonpos (sub_nonpos.mpr (hx.trans hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
  have he : -κ * (a - x) + -κ * -(x - b) = -κ * -(a - b) + 2 * κ * (x - a) := by ring
  simpa [Real.exp_add, mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun y => (2 * κ)⁻¹ * (2 * κ)⁻¹ * Real.exp y) he

/-- Between the two cusps the product is constant. -/
theorem freeKernel_product_middle (κ a b x : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    freeKernel κ (a - x) * freeKernel κ (x - b) =
      (2 * κ)⁻¹ * freeKernel κ (a - b) := by
  simp only [freeKernel, abs_of_nonpos (sub_nonpos.mpr hax),
    abs_of_nonpos (sub_nonpos.mpr hxb), abs_of_nonpos (sub_nonpos.mpr (hax.trans hxb))]
  have he : -κ * -(a - x) + -κ * -(x - b) = -κ * -(a - b) := by ring
  simpa [Real.exp_add, mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun y => (2 * κ)⁻¹ * (2 * κ)⁻¹ * Real.exp y) he

/-- To the right of both cusps the product is a normalized decaying exponential. -/
theorem freeKernel_product_right (κ a b x : ℝ) (hab : a ≤ b) (hx : b ≤ x) :
    freeKernel κ (a - x) * freeKernel κ (x - b) =
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) * Real.exp (-(2 * κ) * (x - b)) := by
  simp only [freeKernel, abs_of_nonpos (sub_nonpos.mpr (hab.trans hx)),
    abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hab)]
  have he : -κ * -(a - x) + -κ * (x - b) = -κ * -(a - b) + -(2 * κ) * (x - b) := by ring
  simpa [Real.exp_add, mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun y => (2 * κ)⁻¹ * (2 * κ)⁻¹ * Real.exp y) he

/-- Schwartz decay gives absolute integrability against the two bounded Green factors. -/
theorem schwartz_freeKernel_product_integrable (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) :
    Integrable (fun x : ℝ => q x * freeKernel κ (a - x) * freeKernel κ (x - b)) := by
  have hg : ∀ y, ‖freeKernel κ y‖ ≤ (2 * κ)⁻¹ := fun y => by
    simpa [Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ y)] using freeKernel_le κ hκ y
  exact (q.integrable.mul_bdd
    ((continuous_freeKernel κ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (fun x => hg (a - x)))).mul_bdd
    ((continuous_freeKernel κ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall (fun x => hg (x - b)))

private theorem integral_split_three {f : ℝ → ℝ} (hf : Integrable f)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ x, f x) = (∫ x in Iic a, f x) + (∫ x in Ioc a b, f x) + (∫ x in Ioi b, f x) := by
  have hl := intervalIntegral.integral_Iic_add_Ioi
    (hf.integrableOn (s := Iic a)) (hf.integrableOn (s := Ioi a))
  have hr : (∫ x in Ioc a b, f x) + (∫ x in Ioi b, f x) = (∫ x in Ioi a, f x) := by
    simpa [intervalIntegral.integral_of_le hab] using
      intervalIntegral.integral_interval_add_Ioi
        (hf.integrableOn (s := Ioi a)) (hf.integrableOn (s := Ioi b))
  linarith

/-- Split the actual two-kernel integral into its three elementary weights. -/
theorem integral_freeKernel_product_split (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ x, q x * freeKernel κ (a - x) * freeKernel κ (x - b)) =
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) *
          (∫ x in Iic a, q x * Real.exp (2 * κ * (x - a))) +
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) * (∫ x in Ioc a b, q x) +
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) *
          (∫ x in Ioi b, q x * Real.exp (-(2 * κ) * (x - b))) := by
  rw [integral_split_three (schwartz_freeKernel_product_integrable q κ hκ a b) a b hab]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals rw [← integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_Iic (fun x hx => ?_)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      congrArg (q x * ·) (freeKernel_product_left κ a b x hab hx)
  · refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      congrArg (q x * ·) (freeKernel_product_middle κ a b x hx.1.le hx.2)
  · refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      congrArg (q x * ·) (freeKernel_product_right κ a b x hab hx.le)

private theorem integral_boundaryCombination (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ x, (-deriv (deriv (deriv (q : ℝ → ℝ))) x + (2 * κ) ^ 2 * deriv (q : ℝ → ℝ) x) *
      freeKernel κ (a - x) * freeKernel κ (x - b)) =
      ((2 * κ)⁻¹ * freeKernel κ (a - b)) *
        (2 * κ * (deriv (q : ℝ → ℝ) a + deriv (q : ℝ → ℝ) b) +
          (2 * κ) ^ 2 * (q b - q a)) := by
  have hs := integral_freeKernel_product_split
    (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)) + (2 * κ) ^ 2 • schwartz_deriv q)
    κ hκ a b hab
  simp only [add_apply, neg_apply, smul_apply,
    smul_eq_mul, schwartz_deriv_apply] at hs
  rw [show (schwartz_deriv (schwartz_deriv q) : ℝ → ℝ) = deriv (deriv (q : ℝ → ℝ)) from rfl] at hs
  rw [integral_exp_boundaryPrimitive_Iic q (2 * κ) a (by positivity),
    integral_boundaryPrimitive_Ioc q (2 * κ) a b hab] at hs
  have hr := integral_exp_boundaryPrimitive_Ioi q (-(2 * κ)) b (by linarith)
  rw [neg_sq] at hr
  rw [hs, hr]
  ring

/-- The source integration-by-parts identity with the cusps ordered from left to right. -/
theorem freeKernel_two_cusp_ibp_of_lt (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (hab : a < b) :
    (∫ x, -deriv (deriv (deriv (q : ℝ → ℝ))) x * freeKernel κ (a - x) * freeKernel κ (x - b)) =
      -4 * κ ^ 2 * (∫ x, deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b)) +
      freeKernel κ (a - b) * (deriv (q : ℝ → ℝ) a + deriv (q : ℝ → ℝ) b) +
      2 * deriv (freeKernel κ) (a - b) * (q b - q a) := by
  have h1 : Integrable (fun x => deriv (q : ℝ → ℝ) x *
      freeKernel κ (a - x) * freeKernel κ (x - b)) :=
    schwartz_freeKernel_product_integrable (schwartz_deriv q) κ hκ a b
  have h3 : Integrable (fun x => -deriv (deriv (deriv (q : ℝ → ℝ))) x *
      freeKernel κ (a - x) * freeKernel κ (x - b)) :=
    schwartz_freeKernel_product_integrable (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))
      κ hκ a b
  have hl :
      (∫ x, (-deriv (deriv (deriv (q : ℝ → ℝ))) x + (2 * κ) ^ 2 * deriv (q : ℝ → ℝ) x) *
        freeKernel κ (a - x) * freeKernel κ (x - b)) =
      (∫ x, -deriv (deriv (deriv (q : ℝ → ℝ))) x * freeKernel κ (a - x) * freeKernel κ (x - b)) +
        (2 * κ) ^ 2 * (∫ x, deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b)) := by
    simpa [add_mul, mul_assoc, integral_const_mul] using integral_add h3 (h1.const_mul ((2 * κ) ^ 2))
  rw [integral_boundaryCombination q κ hκ a b hab.le] at hl
  rw [eq_sub_iff_add_eq.mpr hl.symm,
    (hasDerivAt_freeKernel_neg κ (a - b) (sub_neg.mpr hab)).deriv]
  field_simp [hκ.ne']
  ring

/-- K05: threefold scalar integration by parts, with all cusp terms and explicit spatial derivatives. -/
theorem freeKernel_two_cusp_ibp (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (hab : a ≠ b) :
    (∫ x, -deriv (deriv (deriv (q : ℝ → ℝ))) x * freeKernel κ (a - x) * freeKernel κ (x - b)) =
      -4 * κ ^ 2 * (∫ x, deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b)) +
      freeKernel κ (a - b) * (deriv (q : ℝ → ℝ) a + deriv (q : ℝ → ℝ) b) +
      2 * deriv (freeKernel κ) (a - b) * (q b - q a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact freeKernel_two_cusp_ibp_of_lt q κ hκ a b hlt
  · have he : ∀ u v, freeKernel κ (u - v) = freeKernel κ (v - u) :=
      fun u v => by simpa [neg_sub] using freeKernel_even κ (v - u)
    have hd : deriv (freeKernel κ) (b - a) = -deriv (freeKernel κ) (a - b) := by
      simpa [neg_sub] using freeKernel_deriv_neg κ (a - b) (sub_ne_zero.mpr hab)
    have hs := freeKernel_two_cusp_ibp_of_lt q κ hκ b a hgt
    rw [hd, he b a] at hs
    have hp : ∀ x, freeKernel κ (b - x) * freeKernel κ (x - a) =
        freeKernel κ (a - x) * freeKernel κ (x - b) := fun x => by
      simp [he b x, he x a, mul_comm]
    simp only [mul_assoc, hp] at hs
    simpa [mul_assoc, ← mul_neg, neg_sub, add_comm] using hs

end KdV
