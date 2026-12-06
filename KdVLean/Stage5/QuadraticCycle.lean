import KdVLean.Stage5.OrbitalIdentity
import KdVLean.Stage5.CycleTaylor

/-! The quadratic zero-winding integral and the exponentially small periodic trace correction. -/

noncomputable section
open MeasureTheory
namespace KdV.Stage5

/-- Autocorrelation of a real smooth profile on one period. -/
def periodicCorrelation (q : Profile) (h : ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * q.pullback (x+h)

private abbrev profileL2 (p : Profile) : CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ p.complexWeight

private theorem profileL2_inner (q : Profile) (h : ℝ) :
    inner ℂ (profileL2 q) (profileL2 (q.translate h)) = (periodicCorrelation q h : ℂ) := by
  let r := q.translate h
  have hq : profileL2 q =ᵐ[AddCircle.haarAddCircle] q.complexWeight := ContinuousMap.coeFn_toLp _ _
  have hr : profileL2 r =ᵐ[AddCircle.haarAddCircle] r.complexWeight := ContinuousMap.coeFn_toLp _ _
  rw [L2.inner_def]
  change (∫ z, inner ℂ (profileL2 q z) (profileL2 r z) ∂AddCircle.haarAddCircle) = _
  calc
    _ = ∫ z, ((q.toContinuousMap z * r.toContinuousMap z : ℝ) : ℂ) ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [hq,hr] with z h1 h2
      rw [h1,h2]
      change inner ℂ (q.toContinuousMap z : ℂ) (r.toContinuousMap z : ℂ) = _
      simp [RCLike.inner_apply, mul_comm]
    _ = _ := by
      rw [integral_complex_ofReal, AddCircle.integral_haarAddCircle, inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, periodicCorrelation,
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [zero_add]
      rfl

theorem correlation_fourier : ∀ (q : Profile) (h : ℝ),
    HasSum (fun j : ℤ => Complex.exp (Complex.I * (h : ℂ) * (frequency j : ℂ)) *
      ((‖q.coeff j‖^2 : ℝ) : ℂ)) (periodicCorrelation q h : ℂ) := by
  intro q h
  let b := fourierBasis (T := (1 : ℝ))
  have hc (p : Profile) (j : ℤ) : inner ℂ (b j) (profileL2 p) = p.coeff j := by
    rw [← b.repr_apply_apply, fourierBasis_repr]
    exact fourierCoeff_toLp p.complexWeight j
  rw [← profileL2_inner]
  apply (b.hasSum_inner_mul_inner (profileL2 q) (profileL2 (q.translate h))).congr_fun
  intro j
  rw [← inner_conj_symm (profileL2 q) (b j), hc, hc, fourierCoeff_translate]
  rw [mul_left_comm, Complex.conj_mul']
  push_cast
  rfl

private def kernelMode (κ : ℝ) (q : Profile) (j : ℤ) (x : ℝ) : ℂ :=
  (Complex.exp ((-(x * (-(frequency j)/κ)) : ℝ) * Complex.I) * (freeKernel 2 x : ℂ)) *
    ((‖q.coeff j‖^2 : ℝ) : ℂ)

private theorem kernelMode_integrable (κ : ℝ) (q : Profile) (j : ℤ) :
    Integrable (kernelMode κ q j) :=
  (integrable_freeKernel_phase 2 (by norm_num) (-(frequency j)/κ)).mul_const _

private theorem kernelMode_norm (κ : ℝ) (q : Profile) (j : ℤ) (x : ℝ) :
    ‖kernelMode κ q j x‖ = freeKernel 2 x * ‖q.coeff j‖^2 := by
  simp only [kernelMode, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (freeKernel_pos 2 (by norm_num) x).le, Real.norm_of_nonneg (sq_nonneg _)]

private theorem kernelMode_sum (κ : ℝ) (q : Profile) (x : ℝ) :
    HasSum (fun j => kernelMode κ q j x) ((freeKernel 2 x * periodicCorrelation q (κ⁻¹*x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul]
  apply ((correlation_fourier q (κ⁻¹*x)).mul_left (freeKernel 2 x : ℂ)).congr_fun
  intro j
  have he : ((-(x * (-(frequency j)/κ)) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((κ⁻¹*x : ℝ) : ℂ) * (frequency j : ℂ) := by push_cast; ring
  rw [kernelMode, he]
  ring

private theorem kernelMode_integral (κ : ℝ) (hκ : 0 < κ) (q : Profile) (j : ℤ) :
    (∫ x, kernelMode κ q j x) = ((κ^2 * (‖q.coeff j‖^2 / (frequency j^2+4*κ^2)) : ℝ) : ℂ) := by
  unfold kernelMode
  rw [integral_mul_const, integral_freeKernel_phase 2 (by norm_num), ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have h1 : 0 < (-(frequency j)/κ)^2+(2 : ℝ)^2 := by positivity
  have h2 : 0 < frequency j^2+4*κ^2 := by positivity
  field_simp
  ring

private theorem weighted_correlation (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    (∫ x, freeKernel 2 x * periodicCorrelation q (κ⁻¹*x)) = κ^2 * spectralI 0 κ q := by
  have hsum : Summable (fun j : ℤ => ∫ x, ‖kernelMode κ q j x‖) := by
    simp_rw [kernelMode_norm, integral_mul_const]
    exact (fourierCoeff_parseval q).summable.mul_left _
  have hi := hasSum_integral_of_summable_integral_norm (kernelMode_integrable κ q) hsum
  simp_rw [(kernelMode_sum κ q _).tsum_eq, kernelMode_integral κ hκ] at hi
  rw [integral_complex_ofReal] at hi
  have hs := ((spectralI_summable 0 κ q hκ).hasSum.mul_left (κ^2))
  simp only [Nat.mul_zero, pow_zero, one_mul] at hs
  have hc := Complex.ofRealCLM.hasSum hs
  have he := hi.unique hc
  change ((_ : ℝ) : ℂ) = ((κ^2 * (∑' j : ℤ, ‖q.coeff j‖^2/(frequency j^2+4*κ^2)) : ℝ) : ℂ) at he
  simpa only [Complex.ofReal_re, spectralI, Nat.mul_zero, pow_zero, one_mul] using congrArg Complex.re he

theorem quadratic_scaled_cycle : ∀ (κ : ℝ), 0 < κ → ∀ q : Profile, scaledCycle 0 q κ = spectralI 0 κ q / κ := by
  intro κ hκ q
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp e.measurableEmbedding
    (fun x : ℝ => freeKernel 2 x * periodicCorrelation q (κ⁻¹*x))
  change (∫ y : Fin 1 → ℝ, freeKernel 2 (y 0) * periodicCorrelation q (κ⁻¹*y 0)) = _ at hp
  have hn (y : Fin 1 → ℝ) : Real.exp (-Stage4.L y) * periodicF q.toContinuousMap y κ⁻¹ =
      4 * (freeKernel 2 (y 0) * periodicCorrelation q (κ⁻¹*y 0)) := by
    have hl : Stage4.L y = 2*|y 0| := by simp [Stage4.L,Stage4.vertex,Finset.sum_range_succ,two_mul]
    have hf : periodicF q.toContinuousMap y κ⁻¹ = periodicCorrelation q (κ⁻¹*y 0) := by
      simp only [periodicF, periodicCorrelation, Fin.prod_univ_one, Profile.pullback]
    rw [hl,hf,freeKernel,neg_mul]
    ring
  change (∫ y : Fin 1 → ℝ, Real.exp (-Stage4.L y) * periodicF q.toContinuousMap y κ⁻¹) /
    ((2 : ℝ)^2*κ^3) = _
  simp_rw [hn]
  rw [integral_const_mul, hp, weighted_correlation κ hκ]
  field_simp
  ring

theorem quadratic_correction_bound : ∀ (κ : ℝ) (hκ : 2 ≤ κ) (q : Profile), |quadraticCorrection κ (by linarith) q| ≤
    5/4 * ‖toSobolev 0 q‖^2 / κ^3 * Real.exp (-(κ/2)) := by
  intro κ hκ q
  have hk : 0 < κ := by linarith
  have h := trace_cycle_comparison κ hκ q 0
  change ‖powerTrace κ hk 0 (toSobolev (-1) q) - (scaledCycle 0 q κ : ℂ)‖ ≤
    Real.exp (-(κ/2)) * (Real.sqrt 10 * ‖toSobolev 0 q‖ / (2*κ^(3/2 : ℝ)))^2 at h
  rw [quadratic_scaled_cycle κ hk q] at h
  have ha := (Complex.abs_re_le_norm (powerTrace κ hk 0 (toSobolev (-1) q) - (spectralI 0 κ q / κ : ℝ))).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at ha
  have he : quadraticCorrection κ hk q = ((powerTrace κ hk 0 (toSobolev (-1) q)).re -
      spectralI 0 κ q / κ) / 2 := by unfold quadraticCorrection; ring
  rw [he, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  apply (div_le_div_of_nonneg_right ha (zero_le_two : (0 : ℝ) ≤ 2)).trans_eq
  have hpow : (κ^(3/2 : ℝ))^2 = κ^3 := by rw [← Real.rpow_mul_natCast hk.le]; norm_num
  rw [div_pow, mul_pow, mul_pow, hpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  ring

end KdV.Stage5
