import KdVLean.FreeResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The free Green kernel in the source normalization

The scalar part of K01 computes the exact Fourier integral and proves
integrability, symmetry, Lipschitz regularity, and the derivative jump.
Identification with the existing L² resolvent is a separate obligation.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace KdV

/-- The scalar free Green kernel from the approved source. -/
def freeKernel (κ z : ℝ) : ℝ := (2 * κ)⁻¹ * Real.exp (-κ * |z|)

private theorem freeKernel_phase_eq (κ ξ x : ℝ) :
    Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ) =
      (2 * (κ : ℂ))⁻¹ * Complex.exp (-(κ : ℂ) * |x| - Complex.I * ξ * x) := by
  simp only [freeKernel, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem freeKernel_phase_of_nonpos (κ ξ x : ℝ) (hx : x ≤ 0) :
    Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ) =
      (2 * (κ : ℂ))⁻¹ * Complex.exp (((κ : ℂ) - Complex.I * ξ) * x) := by
  rw [freeKernel_phase_eq, abs_of_nonpos hx, Complex.ofReal_neg]
  simp [sub_mul]

private theorem freeKernel_phase_of_nonneg (κ ξ x : ℝ) (hx : 0 ≤ x) :
    Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ) =
      (2 * (κ : ℂ))⁻¹ * Complex.exp ((-(κ : ℂ) - Complex.I * ξ) * x) := by
  rw [freeKernel_phase_eq, abs_of_nonneg hx, sub_mul]

private theorem integrableOn_freeKernel_phase_Iic (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I) *
      (freeKernel κ x : ℂ)) (Iic 0) := by
  have h := (integrableOn_exp_mul_complex_Iic
    (a := (κ : ℂ) - Complex.I * ξ) (by simpa using hκ) 0).const_mul (2 * (κ : ℂ))⁻¹
  exact IntegrableOn.congr_fun h
    (fun x hx => (freeKernel_phase_of_nonpos κ ξ x hx).symm) measurableSet_Iic

private theorem integrableOn_freeKernel_phase_Ioi (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I) *
      (freeKernel κ x : ℂ)) (Ioi 0) := by
  have h := (integrableOn_exp_mul_complex_Ioi
    (a := -(κ : ℂ) - Complex.I * ξ) (by simpa using hκ) 0).const_mul (2 * (κ : ℂ))⁻¹
  exact IntegrableOn.congr_fun h
    (fun x hx => (freeKernel_phase_of_nonneg κ ξ x hx.le).symm) measurableSet_Ioi

/-- The Fourier integral of the free kernel is absolutely convergent at every frequency. -/
theorem integrable_freeKernel_phase (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I) *
      (freeKernel κ x : ℂ)) volume := by
  simpa using (integrableOn_freeKernel_phase_Iic κ hκ ξ).union
    (integrableOn_freeKernel_phase_Ioi κ hκ ξ)

private theorem integral_freeKernel_phase_Iic (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    (∫ x : ℝ in Iic 0, Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ)) =
      (2 * (κ : ℂ))⁻¹ * ((κ : ℂ) - Complex.I * ξ)⁻¹ := by
  rw [setIntegral_congr_fun measurableSet_Iic
    (fun x hx => freeKernel_phase_of_nonpos κ ξ x hx)]
  simp [integral_const_mul, integral_exp_mul_complex_Iic
    (show 0 < ((κ : ℂ) - Complex.I * ξ).re by simpa using hκ)]

private theorem integral_freeKernel_phase_Ioi (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    (∫ x : ℝ in Ioi 0, Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ)) =
      (2 * (κ : ℂ))⁻¹ * ((κ : ℂ) + Complex.I * ξ)⁻¹ := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => freeKernel_phase_of_nonneg κ ξ x hx.le)]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi
    (show (-(κ : ℂ) - Complex.I * ξ).re < 0 by simpa using hκ) 0]
  simp [sub_eq_add_neg, ← neg_add, -neg_add_rev]

/-- K01: the unnormalized angular Fourier integral is exactly the R01 multiplier. -/
theorem integral_freeKernel_phase (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (freeKernel κ x : ℂ)) =
      (((ξ ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (integrableOn_freeKernel_phase_Iic κ hκ ξ)
    (integrableOn_freeKernel_phase_Ioi κ hκ ξ),
    integral_freeKernel_phase_Iic κ hκ ξ, integral_freeKernel_phase_Ioi κ hκ ξ]
  have hm : (κ : ℂ) - Complex.I * ξ ≠ 0 := by
    exact fun hz => hκ.ne' (by simpa using congrArg Complex.re hz)
  have hp : (κ : ℂ) + Complex.I * ξ ≠ 0 := by
    exact fun hz => hκ.ne' (by simpa using congrArg Complex.re hz)
  have hs : (ξ : ℂ) ^ 2 + (κ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg ξ) (sq_pos_of_pos hκ)).ne'
  push_cast
  field_simp [hm, hp, hs, hκ.ne']
  ring_nf
  simp

/-- The free kernel is integrable on the whole real line. -/
theorem integrable_freeKernel (κ : ℝ) (hκ : 0 < κ) :
    Integrable (freeKernel κ) volume := by
  simpa using (integrable_freeKernel_phase κ hκ 0).re

/-- Evenness is valid at the cusp as well as away from it. -/
theorem freeKernel_even (κ : ℝ) : Function.Even (freeKernel κ) := by
  intro x
  simp [freeKernel]

/-- The free kernel is continuous, including at zero. -/
theorem continuous_freeKernel (κ : ℝ) : Continuous (freeKernel κ) := by
  exact (Real.continuous_exp.comp (continuous_const.neg.mul continuous_abs)).const_mul _

/-- The positive-kappa Green kernel is strictly positive. -/
theorem freeKernel_pos (κ : ℝ) (hκ : 0 < κ) (x : ℝ) : 0 < freeKernel κ x := by
  exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) hκ)) (Real.exp_pos _)

/-- The maximum of the Green kernel is attained at the cusp. -/
theorem freeKernel_le (κ : ℝ) (hκ : 0 < κ) (x : ℝ) :
    freeKernel κ x ≤ (2 * κ)⁻¹ := by
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
      (abs_nonneg x)))

/-- The scalar Green kernel lies in L²; this is a one-variable statement. -/
theorem memLp_freeKernel (κ : ℝ) (hκ : 0 < κ) :
    MemLp (freeKernel κ) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (continuous_freeKernel κ).aestronglyMeasurable).mpr
  have hb : ∀ x, ‖freeKernel κ x‖ ≤ (2 * κ)⁻¹ := by
    simpa [Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ _)] using freeKernel_le κ hκ
  simpa [pow_two] using (integrable_freeKernel κ hκ).bdd_mul
    (continuous_freeKernel κ).aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The left half-line derivative has positive sign. -/
theorem hasDerivAt_freeKernel_neg (κ x : ℝ) (hx : x < 0) :
    HasDerivAt (freeKernel κ) (κ * freeKernel κ x) x := by
  convert (((hasDerivAt_abs_neg hx).const_mul (-κ)).exp).const_mul (2 * κ)⁻¹ using 1
  all_goals simp [funext_iff, freeKernel, mul_comm, mul_left_comm, mul_assoc]

/-- The right half-line derivative has negative sign. -/
theorem hasDerivAt_freeKernel_pos (κ x : ℝ) (hx : 0 < x) :
    HasDerivAt (freeKernel κ) (-κ * freeKernel κ x) x := by
  convert (((hasDerivAt_abs_pos hx).const_mul (-κ)).exp).const_mul (2 * κ)⁻¹ using 1
  all_goals simp [funext_iff, freeKernel, mul_comm, mul_left_comm, mul_assoc]

/-- Away from zero the spatial derivative is odd. -/
theorem freeKernel_deriv_neg (κ x : ℝ) (hx : x ≠ 0) :
    deriv (freeKernel κ) (-x) = -deriv (freeKernel κ) x := by
  rcases hx.lt_or_gt with hx | hx
  · simp [(hasDerivAt_freeKernel_neg κ x hx).deriv,
      (hasDerivAt_freeKernel_pos κ (-x) (neg_pos.mpr hx)).deriv, freeKernel_even κ x]
  · simp [(hasDerivAt_freeKernel_pos κ x hx).deriv,
      (hasDerivAt_freeKernel_neg κ (-x) (neg_neg_of_pos hx)).deriv, freeKernel_even κ x]

/-- Off the cusp, the derivative magnitude is exactly kappa times the kernel. -/
theorem abs_deriv_freeKernel (κ : ℝ) (hκ : 0 < κ) (x : ℝ) (hx : x ≠ 0) :
    |deriv (freeKernel κ) x| = κ * freeKernel κ x := by
  rcases hx.lt_or_gt with hx | hx
  · simp [(hasDerivAt_freeKernel_neg κ x hx).deriv, abs_mul, abs_of_pos hκ,
      abs_of_pos (freeKernel_pos κ hκ x)]
  · simp [(hasDerivAt_freeKernel_pos κ x hx).deriv, abs_mul, abs_of_pos hκ,
      abs_of_pos (freeKernel_pos κ hκ x)]

/-- The source derivative estimate holds almost everywhere with Lebesgue measure. -/
theorem freeKernel_deriv_bound (κ : ℝ) (hκ : 0 < κ) :
    ∀ᵐ x : ℝ ∂volume, |deriv (freeKernel κ) x| ≤ κ * freeKernel κ x := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  exact (abs_deriv_freeKernel κ hκ x hx).le

/-- The left-hand limit of the spatial derivative at zero. -/
theorem tendsto_freeKernel_deriv_left (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (deriv (freeKernel κ)) (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
  have h : Tendsto (fun x => κ * freeKernel κ x) (𝓝[<] 0)
      (𝓝 (κ * freeKernel κ 0)) :=
    ((continuous_freeKernel κ).const_mul κ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun x => κ * freeKernel κ x) =ᶠ[𝓝[<] 0] deriv (freeKernel κ) :=
    Filter.Eventually.mono self_mem_nhdsWithin
      (fun x hx => (hasDerivAt_freeKernel_neg κ x hx).deriv.symm)
  simpa [freeKernel, hκ.ne', mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.congr' he

/-- The right-hand limit of the spatial derivative at zero. -/
theorem tendsto_freeKernel_deriv_right (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (deriv (freeKernel κ)) (𝓝[>] 0) (𝓝 (-1 / 2 : ℝ)) := by
  have h : Tendsto (fun x => -κ * freeKernel κ x) (𝓝[>] 0)
      (𝓝 (-κ * freeKernel κ 0)) :=
    ((continuous_freeKernel κ).const_mul (-κ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun x => -κ * freeKernel κ x) =ᶠ[𝓝[>] 0] deriv (freeKernel κ) :=
    Filter.Eventually.mono self_mem_nhdsWithin
      (fun x hx => (hasDerivAt_freeKernel_pos κ x hx).deriv.symm)
  simpa [freeKernel, hκ.ne', div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using h.congr' he

/-- K01: the actual one-sided derivative limits have jump minus one. -/
theorem freeKernel_deriv_jump (κ : ℝ) (hκ : 0 < κ) :
    limUnder (𝓝[>] 0) (deriv (freeKernel κ)) -
      limUnder (𝓝[<] 0) (deriv (freeKernel κ)) = -1 := by
  rw [(tendsto_freeKernel_deriv_right κ hκ).limUnder_eq,
    (tendsto_freeKernel_deriv_left κ hκ).limUnder_eq]
  norm_num

private theorem lipschitzOn_freeKernel_radial (κ : ℝ) (hκ : 0 < κ) :
    LipschitzOnWith (1 / 2) (fun x : ℝ => (2 * κ)⁻¹ * Real.exp (-κ * x)) (Ici 0) := by
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun x => (2 * κ)⁻¹ * (Real.exp (-κ * x) * (-κ))) ?_ ?_
  · intro x _
    simpa using ((((hasDerivAt_id x).const_mul (-κ)).exp).const_mul
      (2 * κ)⁻¹).hasDerivWithinAt (s := Ici 0)
  · intro x hx
    rw [← NNReal.coe_le_coe]
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hκ.ne',
      mul_comm, mul_left_comm, mul_assoc] using mul_nonneg hκ.le hx

/-- K01: the Green kernel is globally one-half-Lipschitz, across its cusp. -/
theorem lipschitzWith_freeKernel (κ : ℝ) (hκ : 0 < κ) :
    LipschitzWith (1 / 2) (freeKernel κ) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  have h := (lipschitzOn_freeKernel_radial κ hκ).dist_le_mul
    |x| (abs_nonneg x) |y| (abs_nonneg y)
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using lipschitzWith_one_norm.dist_le_mul x y)
    (by positivity))

end KdV
