import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The source angular-frequency Fourier normalization

The approved source uses `(2π)⁻¹ᐟ² ∫ exp(-ixξ) q(x) dx`. The pinned
Fourier transform uses `exp(-2πixξ)`. We construct the explicit Schwartz
rescaling before using the source frequency variable or its Sobolev norms.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace KdV

/-- The source frequency ξ corresponds to the pinned frequency ξ / (2π). -/
def angularFrequencyScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 ((2 * Real.pi)⁻¹) (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))

@[simp]
theorem angularFrequencyScale_apply (ξ : ℝ) :
    angularFrequencyScale ξ = ξ / (2 * Real.pi) := by
  simp [angularFrequencyScale, div_eq_mul_inv]

@[simp]
theorem angularFrequencyScale_symm_apply (ξ : ℝ) :
    angularFrequencyScale.symm ξ = ξ * (2 * Real.pi) := by
  simp [angularFrequencyScale]

/-- The normalized frequency rescaling on complex Schwartz functions. -/
def angularRescale : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyScale

@[simp]
theorem angularRescale_apply (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularRescale q ξ = (Real.sqrt (2 * Real.pi))⁻¹ • q (ξ / (2 * Real.pi)) := by
  simp [angularRescale]

/-- The inverse normalized frequency rescaling on complex Schwartz functions. -/
def angularUnscale : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  Real.sqrt (2 * Real.pi) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyScale.symm

@[simp]
theorem angularUnscale_apply (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularUnscale q ξ = Real.sqrt (2 * Real.pi) • q (ξ * (2 * Real.pi)) := by
  simp [angularUnscale]

@[simp]
theorem angularUnscale_angularRescale (q : 𝓢(ℝ, ℂ)) :
    angularUnscale (angularRescale q) = q := by
  ext ξ
  rw [angularUnscale_apply, angularRescale_apply, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 Real.two_pi_pos).ne', one_smul]
  simp [Real.pi_ne_zero]

@[simp]
theorem angularRescale_angularUnscale (q : 𝓢(ℝ, ℂ)) :
    angularRescale (angularUnscale q) = q := by
  ext ξ
  rw [angularRescale_apply, angularUnscale_apply, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 Real.two_pi_pos).ne', one_smul]
  simp [Real.pi_ne_zero]

/-- The normalized source frequency rescaling is a continuous linear equivalence. -/
def angularRescaleEquiv : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse angularRescale angularUnscale
    angularUnscale_angularRescale angularRescale_angularUnscale

@[simp]
theorem angularRescaleEquiv_apply (q : 𝓢(ℝ, ℂ)) :
    angularRescaleEquiv q = angularRescale q := rfl

/-- The angular-frequency Fourier transform on complex Schwartz functions. -/
def angularFourierSchwartz : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  (fourierCLE ℂ 𝓢(ℝ, ℂ)).trans angularRescaleEquiv

/-- The exact adapter from the pinned Fourier convention to the approved source convention. -/
theorem angularFourierSchwartz_apply (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz q ξ =
      (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (q : ℝ → ℂ) (ξ / (2 * Real.pi)) := by
  simp [angularFourierSchwartz, SchwartzMap.fourier_coe]

/-- The constructed transform has exactly the exponential-integral formula in the source. -/
theorem angularFourierSchwartz_eq_integral (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz q ξ = (Real.sqrt (2 * Real.pi))⁻¹ •
      ∫ x : ℝ, Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * q x := by
  rw [angularFourierSchwartz_apply, Real.fourier_real_eq_integral_exp_smul]
  have hphase (x : ℝ) : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -(x * ξ) := by
    field_simp
  simp_rw [hphase, smul_eq_mul]

/-- The amplitude and frequency changes cancel exactly in the squared L² integral. -/
theorem integral_norm_sq_angularRescale (q : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, ‖angularRescale q ξ‖ ^ 2) = ∫ x : ℝ, ‖q x‖ ^ 2 := by
  simp_rw [angularRescale_apply, norm_smul, mul_pow, integral_const_mul]
  rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt Real.two_pi_pos.le,
    Measure.integral_comp_div (fun x => ‖q x‖ ^ 2) (2 * Real.pi),
    abs_of_pos Real.two_pi_pos, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The actual L² class of a Schwartz function has its squared integral norm. -/
theorem schwartz_norm_toL2_sq (q : 𝓢(ℝ, ℂ)) :
    ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 = ∫ x : ℝ, ‖q x‖ ^ 2 := by
  have h := SchwartzMap.inner_toL2_toL2_eq q q (volume : Measure ℝ)
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact RCLike.ofReal_injective (K := ℂ) h

/-- Plancherel in the exact angular-frequency convention of the source. -/
theorem integral_norm_sq_angularFourierSchwartz (q : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, ‖angularFourierSchwartz q ξ‖ ^ 2) = ∫ x : ℝ, ‖q x‖ ^ 2 := by
  exact (integral_norm_sq_angularRescale (𝓕 q)).trans
    (SchwartzMap.integral_norm_sq_fourier q)

/-- The source-normalized Schwartz transform preserves the actual bundled L² norm. -/
theorem norm_angularFourierSchwartz_toL2 (q : 𝓢(ℝ, ℂ)) :
    ‖(angularFourierSchwartz q).toLp 2 (volume : Measure ℝ)‖ =
      ‖q.toLp 2 (volume : Measure ℝ)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [schwartz_norm_toL2_sq, schwartz_norm_toL2_sq, integral_norm_sq_angularFourierSchwartz]

/-- The source-normalized unitary Fourier transform on the whole complex L² space. -/
def angularFourierL2 :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  angularFourierSchwartz.toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 (volume : Measure ℝ)).toLinearMap
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 (volume : Measure ℝ)).toLinearMap
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top)
    norm_angularFourierSchwartz_toL2

@[simp]
theorem norm_angularFourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourierL2 f‖ = ‖f‖ := by
  exact angularFourierL2.norm_map f

/-- The L² extension agrees with the exact Schwartz integral transform. -/
@[simp]
theorem angularFourierL2_toLp (q : 𝓢(ℝ, ℂ)) :
    angularFourierL2 (q.toLp 2 (volume : Measure ℝ)) =
      (angularFourierSchwartz q).toLp 2 (volume : Measure ℝ) := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ q

/-- The inverse L² extension also preserves the Schwartz realization. -/
@[simp]
theorem angularFourierL2_symm_toLp (q : 𝓢(ℝ, ℂ)) :
    angularFourierL2.symm (q.toLp 2 (volume : Measure ℝ)) =
      (angularFourierSchwartz.symm q).toLp 2 (volume : Measure ℝ) := by
  exact LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ q

/-- The source exponential integral is absolutely convergent on Schwartz inputs. -/
theorem integrable_angularFourier_integrand (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * q x) volume := by
  apply q.integrable.bdd_mul (c := 1)
  · exact (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x =>
      (Complex.norm_exp_ofReal_mul_I (-(x * ξ))).le)

end KdV
