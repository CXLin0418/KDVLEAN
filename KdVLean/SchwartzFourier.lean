import KdVLean.SobolevDistribution

/-!
# Spatial differentiation in the source Fourier convention

F01 requires the Fourier transform of the spatial derivative `q'` to be
`i ξ qhat(ξ)`. All derivatives below are spatial derivatives of Schwartz profiles;
the frequency is the exact angular variable fixed in D00. Real profiles are
included explicitly in ℂ.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace KdV

/-- Fourier transformation takes the spatial derivative to multiplication by iξ. -/
theorem angularFourierSchwartz_deriv (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz (SchwartzMap.derivCLM ℂ ℂ q) ξ =
      Complex.I * (ξ : ℂ) * angularFourierSchwartz q ξ := by
  simp_rw [angularFourierSchwartz_apply]
  change (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (deriv (q : ℝ → ℂ)) (ξ / (2 * Real.pi)) = _
  rw [Real.fourier_deriv q.integrable q.differentiable
    (SchwartzMap.derivCLM ℂ ℂ q).integrable]
  have hphase : (2 * (Real.pi : ℂ) * Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.I * (ξ : ℂ) := by
    push_cast
    field_simp
  simp only [hphase]
  exact smul_comm (Real.sqrt (2 * Real.pi))⁻¹ (Complex.I * (ξ : ℂ)) _

/-- The real-to-complex inclusion commutes with the explicit spatial derivative. -/
theorem schwartzComplexify_deriv (q : 𝓢(ℝ, ℝ)) :
    schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q) =
      SchwartzMap.derivCLM ℂ ℂ (schwartzComplexify q) := by
  ext x
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (q.hasDerivAt x)).deriv.symm

/-- F01: the exact source Fourier derivative identity for a real Schwartz profile. -/
theorem fourier_deriv_schwartz (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    angularFourierSchwartz (schwartzComplexify (SchwartzMap.derivCLM ℝ ℝ q)) ξ =
      Complex.I * (ξ : ℂ) * angularFourierSchwartz (schwartzComplexify q) ξ := by
  simpa [schwartzComplexify_deriv] using angularFourierSchwartz_deriv (schwartzComplexify q) ξ

end KdV
