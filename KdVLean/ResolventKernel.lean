import KdVLean.FreeKernel
import KdVLean.ResolventSchwartz
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The actual free-resolvent integral kernel

K01 identifies the source exponential kernel with the R01 Fourier operator.
The Schwartz identity is extended to arbitrary complex L² inputs using density.
-/

noncomputable section

open MeasureTheory FourierTransform Filter Set
open scoped SchwartzMap Topology Convolution

namespace KdV

/-- The existing free resolvent restricted to Schwartz functions. -/
def R0Schwartz (κ : ℝ) (hκ : 0 < κ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (sqrtR0Schwartz κ hκ).comp (sqrtR0Schwartz κ hκ)

/-- The Schwartz action agrees with the already constructed L² resolvent. -/
@[simp]
theorem R0_toLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    R0 κ hκ (q.toLp 2 (volume : Measure ℝ)) =
      (R0Schwartz κ hκ q).toLp 2 (volume : Measure ℝ) := by
  rw [← sqrtR0_sq]
  simp [R0Schwartz]

/-- The resolvent's Schwartz restriction has the source multiplier pointwise. -/
theorem R0Schwartz_fourier_apply (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz (R0Schwartz κ hκ q) ξ =
      R0Symbol κ hκ ξ * angularFourierSchwartz q ξ := by
  simp only [R0Schwartz, ContinuousLinearMap.comp_apply, sqrtR0Schwartz_fourier_apply,
    R0Symbol_apply, div_div]
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (show 0 ≤ ξ ^ 2 + κ ^ 2 by positivity)]
  simp [div_eq_mul_inv, mul_comm]

private theorem fourier_freeKernel (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (freeKernel κ x : ℂ)) ξ = R0Symbol κ hκ (2 * Real.pi * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hp (x : ℝ) : -2 * Real.pi * x * ξ = -(x * (2 * Real.pi * ξ)) := by ring
  simp_rw [hp, smul_eq_mul]
  exact integral_freeKernel_phase κ hκ (2 * Real.pi * ξ)

private theorem fourier_R0Schwartz (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (R0Schwartz κ hκ q : ℝ → ℂ) ξ =
      R0Symbol κ hκ (2 * Real.pi * ξ) * 𝓕 (q : ℝ → ℂ) ξ := by
  apply smul_right_injective ℂ (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have h := R0Schwartz_fourier_apply κ hκ q (2 * Real.pi * ξ)
  simp_rw [angularFourierSchwartz_apply, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
    mul_smul_comm] at h
  exact h

private theorem fourier_freeKernel_convolution (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    𝓕 ((q : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun x : ℝ => (freeKernel κ x : ℂ))) =
      𝓕 (R0Schwartz κ hκ q : ℝ → ℂ) := by
  funext ξ
  rw [Real.fourier_mul_convolution_eq (f₂ := fun x : ℝ => (freeKernel κ x : ℂ))
    q.integrable (integrable_freeKernel κ hκ).ofReal]
  simp [fourier_freeKernel κ hκ, fourier_R0Schwartz, mul_comm]

private theorem freeKernel_convolution_eq (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    ((q : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun x : ℝ => (freeKernel κ x : ℂ))) = (R0Schwartz κ hκ q : ℝ → ℂ) := by
  have hi : Integrable ((q : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun x : ℝ => (freeKernel κ x : ℂ))) volume :=
    q.integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (integrable_freeKernel κ hκ).ofReal
  have hb : BddAbove (range (fun x : ℝ => ‖(freeKernel κ x : ℂ)‖)) :=
    ⟨(2 * κ)⁻¹, forall_mem_range.mpr (fun x => by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ x)]
        using freeKernel_le κ hκ x)⟩
  have hc := hb.continuous_convolution_right_of_integrable (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.mul ℂ ℂ)
    q.integrable (Complex.continuous_ofReal.comp (continuous_freeKernel κ))
  have hiF : Integrable (𝓕 (R0Schwartz κ hκ q : ℝ → ℂ)) volume :=
    (𝓕 (R0Schwartz κ hκ q)).integrable
  rw [← hc.fourierInv_fourier_eq hi ((fourier_freeKernel_convolution κ hκ q).symm ▸ hiF),
    fourier_freeKernel_convolution κ hκ q]
  exact (R0Schwartz κ hκ q).continuous.fourierInv_fourier_eq
    (R0Schwartz κ hκ q).integrable hiF

/-- On Schwartz inputs the existing resolvent is the explicit kernel integral pointwise. -/
theorem R0Schwartz_kernel (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    R0Schwartz κ hκ q x = ∫ y : ℝ, (freeKernel κ (x - y) : ℂ) * q y := by
  simpa [convolution_def, mul_comm] using congrFun (freeKernel_convolution_eq κ hκ q).symm x

/-- Every fixed output point gives an integrable kernel pairing with any L² input. -/
theorem integrable_freeKernel_mul_L2 (κ : ℝ) (hκ : 0 < κ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun y : ℝ => (freeKernel κ (x - y) : ℂ) * f y) volume := by
  simpa [ConvolutionExistsAt, mul_comm] using
    ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
      (Lp.memLp f) ((memLp_freeKernel κ hκ).ofReal (K := ℂ)) x

private theorem continuous_freeKernel_pairing (κ : ℝ) (hκ : 0 < κ) (x : ℝ) :
    Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) =>
      ∫ y : ℝ, (freeKernel κ (x - y) : ℂ) * f y) := by
  have hm : MemLp (fun y : ℝ => (freeKernel κ (x - y) : ℂ)) 2 volume :=
    ((memLp_freeKernel κ hκ).ofReal (K := ℂ)).comp_measurePreserving
      ((volume : Measure ℝ).measurePreserving_sub_left x)
  have he (f : Lp ℂ 2 (volume : Measure ℝ)) :
      (∫ y : ℝ, (freeKernel κ (x - y) : ℂ) * f y) =
        inner ℂ (hm.toLp _) f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with y hy
    simp [hy, RCLike.inner_apply, mul_comm]
  exact (innerSL ℂ (hm.toLp _)).continuous.congr (fun f => (he f).symm)

/-- K01: the explicit Green kernel represents the actual R01 operator on every L² input. -/
theorem R0_kernel (κ : ℝ) (hκ : 0 < κ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (R0 κ hκ f : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℝ, (freeKernel κ (x - y) : ℂ) * f y := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top).induction_on f ?_ ?_
  · apply IsSeqClosed.isClosed
    intro s f hs hf
    obtain ⟨ns, hns, hR⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((R0 κ hκ).continuous.tendsto f |>.comp hf)).exists_seq_tendsto_ae
    filter_upwards [hR, ae_all_iff.mpr hs] with x hx hxs
    have hp := ((continuous_freeKernel_pairing κ hκ x).tendsto f).comp
      (hf.comp hns.tendsto_atTop)
    exact tendsto_nhds_unique hx (hp.congr'
      (Filter.Eventually.of_forall (fun n => (hxs (ns n)).symm)))
  · intro q
    change (R0 κ hκ (q.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℝ, (freeKernel κ (x - y) : ℂ) * q.toLp 2 volume y
    rw [R0_toLp]
    filter_upwards [(R0Schwartz κ hκ q).coeFn_toLp 2 volume] with x hx
    rw [hx, R0Schwartz_kernel]
    exact integral_congr_ae ((q.coeFn_toLp 2 volume).mono (fun y hy =>
      congrArg (fun z : ℂ => (freeKernel κ (x - y) : ℂ) * z) hy.symm))

end KdV
