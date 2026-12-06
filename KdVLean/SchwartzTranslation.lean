import KdVLean.SchwartzFourier
import KdVLean.SchwartzCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Translation of real Schwartz profiles in the source Sobolev norm

F03 uses the convention `tau_a q(x) = q(x+a)`. The derivative required
by the finite trace argument is a derivative in the actual H-minus-one norm.
-/

noncomputable section

open MeasureTheory FourierTransform Filter
open scoped SchwartzMap Topology RealInnerProductSpace

namespace KdV

/-- Spatial translation with the sign convention of the approved source. -/
def schwartzTranslate (a : ℝ) : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  SchwartzMap.compSubConstCLM ℝ (-a)

@[simp]
theorem schwartzTranslate_apply (a : ℝ) (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzTranslate a q x = q (x + a) := by
  simp [schwartzTranslate]

@[simp]
theorem schwartzTranslate_zero (q : 𝓢(ℝ, ℝ)) : schwartzTranslate 0 q = q := by
  simp [schwartzTranslate]

/-- F03: translation has the positive source angular-frequency phase. -/
theorem fourier_translate (a : ℝ) (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    angularFourierSchwartz (schwartzComplexify (schwartzTranslate a q)) ξ =
      Complex.exp ((a * ξ : ℝ) * Complex.I) *
        angularFourierSchwartz (schwartzComplexify q) ξ := by
  have hf := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure ℝ) (innerₗ ℝ) (fun x : ℝ => (q x : ℂ)) a) (ξ / (2 * Real.pi))
  simp [Circle.smul_def, Real.fourierChar_apply] at hf
  have hp : 2 * (Real.pi : ℂ) * ((ξ : ℂ) / (2 * Real.pi) * a) * Complex.I =
      (a * ξ : ℝ) * Complex.I := by
    push_cast
    field_simp
  rw [hp] at hf
  have ht : (schwartzComplexify (schwartzTranslate a q) : ℝ → ℂ) =
      (fun x : ℝ => (q x : ℂ)) ∘ (fun x => x + a) := by
    exact funext (fun x => by simp)
  have hc : (schwartzComplexify q : ℝ → ℂ) = (fun x : ℝ => (q x : ℂ)) := by
    exact funext (fun _ => rfl)
  simpa [angularFourierSchwartz_apply, ht, hc, FourierTransform.fourier,
    Real.instFourierTransform, smul_eq_mul, mul_assoc, mul_left_comm] using
      congrArg (fun z : ℂ => (Real.sqrt (2 * Real.pi))⁻¹ • z) hf

/-- F03: real Schwartz translations preserve the actual H-minus-one norm. -/
theorem norm_translate (a : ℝ) (q : 𝓢(ℝ, ℝ)) :
    ‖schwartzToHMinusOne (schwartzTranslate a q)‖ = ‖schwartzToHMinusOne q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_schwartzToSobolevReal_sq, norm_schwartzToSobolevReal_sq]
  simp [fourier_translate, Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_mul]

private def translationPhaseError (a ξ : ℝ) : ℂ :=
  (a : ℂ)⁻¹ * (Complex.exp ((a * ξ : ℝ) * Complex.I) - 1) - Complex.I * ξ

private theorem tendsto_translationPhaseError (ξ : ℝ) :
    Tendsto (fun a => translationPhaseError a ξ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hd : HasDerivAt (fun a : ℝ => Complex.exp ((a * ξ : ℝ) * Complex.I))
      (Complex.I * ξ) 0 := by
    simpa [mul_comm] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const ξ).ofReal_comp.mul_const Complex.I).cexp)
  simpa [translationPhaseError, slope, Complex.real_smul] using
    hd.tendsto_slope.sub (tendsto_const_nhds (x := Complex.I * (ξ : ℂ)))

private theorem norm_translationPhaseError_le (a ξ : ℝ) (ha : a ≠ 0) :
    ‖translationPhaseError a ξ‖ ≤ 2 * ‖ξ‖ := by
  have he : ‖Complex.exp ((a * ξ : ℝ) * Complex.I) - 1‖ ≤ ‖a‖ * ‖ξ‖ := by
    simpa [mul_comm, -Complex.ofReal_mul] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * ξ))
  have hs : ‖(a : ℂ)⁻¹ * (Complex.exp ((a * ξ : ℝ) * Complex.I) - 1)‖ ≤ ‖ξ‖ := by
    simpa [norm_mul, ← mul_assoc, ha] using
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (norm_nonneg a))
  exact (norm_sub_le _ _).trans (by
    simpa [norm_mul, two_mul] using add_le_add_right hs ‖Complex.I * (ξ : ℂ)‖)

private theorem fourier_translation_error (a : ℝ) (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    angularFourierSchwartz (schwartzComplexify
      (a⁻¹ • (schwartzTranslate a q - q) - SchwartzMap.derivCLM ℝ ℝ q)) ξ =
      translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ := by
  simp only [map_sub, map_smul, LinearMapClass.map_smul_of_tower angularFourierSchwartz,
    sub_apply, smul_apply, fourier_translate, fourier_deriv_schwartz, Complex.real_smul]
  simp [translationPhaseError, mul_sub, sub_mul, mul_assoc]

private theorem tendsto_translation_error_integral (q : 𝓢(ℝ, ℝ)) :
    Tendsto (fun a : ℝ => ∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) *
      ‖translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hm (a : ℝ) : AEStronglyMeasurable (fun ξ : ℝ => (1 + ξ ^ 2) ^ (-1 : ℝ) *
      ‖translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2)
      volume := by
    simp_rw [← fourier_translation_error]
    exact (integrable_sobolev_norm_integrand (-1) (schwartzComplexify
      (a⁻¹ • (schwartzTranslate a q - q) - SchwartzMap.derivCLM ℝ ℝ q))).aestronglyMeasurable
  have hi : Integrable (fun ξ : ℝ => 4 * ((1 + ξ ^ 2) ^ (-1 : ℝ) *
      ‖angularFourierSchwartz (schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q)) ξ‖ ^ 2))
      volume := (integrable_sobolev_norm_integrand (-1)
        (schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q))).const_mul 4
  have hb (a : ℝ) (ha : a ≠ 0) (ξ : ℝ) :
      (1 + ξ ^ 2) ^ (-1 : ℝ) *
          ‖translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 ≤
        4 * ((1 + ξ ^ 2) ^ (-1 : ℝ) *
          ‖angularFourierSchwartz (schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q)) ξ‖ ^ 2) := by
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_translationPhaseError_le a ξ ha) 2)
      (mul_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + ξ ^ 2 by positivity) (-1))
        (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖))
    simpa [fourier_deriv_schwartz, norm_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm,
      (show (2 : ℝ) ^ 2 = 4 by norm_num)] using hs
  have hl (ξ : ℝ) : Tendsto (fun a : ℝ => (1 + ξ ^ 2) ^ (-1 : ℝ) *
      ‖translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (((tendsto_translationPhaseError ξ).mul_const
      (angularFourierSchwartz (schwartzComplexify q) ξ)).norm.pow 2).const_mul
        ((1 + ξ ^ 2) ^ (-1 : ℝ))
  have hbound : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), ∀ᵐ ξ : ℝ,
      ‖(1 + ξ ^ 2) ^ (-1 : ℝ) *
          ‖translationPhaseError a ξ * angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2‖ ≤
        4 * ((1 + ξ ^ 2) ^ (-1 : ℝ) *
          ‖angularFourierSchwartz (schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q)) ξ‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine Eventually.of_forall (fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb a ha ξ
  simpa using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : ℝ => (0 : ℝ)) _ (Eventually.of_forall hm) hbound hi
    (Eventually.of_forall hl)

/-- F03: the translation curve has the spatial derivative q' in H-minus-one norm. -/
theorem hasDerivAt_translate_hminusOne (q : 𝓢(ℝ, ℝ)) :
    HasDerivAt (fun a : ℝ => schwartzToHMinusOne (schwartzTranslate a q))
      (schwartzToHMinusOne (schwartz_deriv q)) 0 := by
  have hs : Tendsto (fun a : ℝ => ‖schwartzToHMinusOne
      (a⁻¹ • (schwartzTranslate a q - q) - SchwartzMap.derivCLM ℝ ℝ q)‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simp_rw [norm_schwartzToSobolevReal_sq, fourier_translation_error]
    exact tendsto_translation_error_integral q
  have hn : Tendsto (fun a : ℝ => ‖schwartzToHMinusOne
      (a⁻¹ • (schwartzTranslate a q - q) - SchwartzMap.derivCLM ℝ ℝ q)‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hs.sqrt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  simpa [slope, map_sub, map_smul, schwartz_deriv] using hn

end KdV
