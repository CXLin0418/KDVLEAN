import KdVLean.ResolventKernel
import KdVLean.ResolventIntegral
import KdVLean.OperatorIdeals.KernelIsometry
import KdVLean.OperatorIdeals.TraceCyclicity

/-!
# Weighted square-root resolvent kernels

The mixed position/frequency kernel realizes multiplication followed by the
actual square-root resolvent. Its L² norm supplies the Hilbert–Schmidt factor
needed for the exceptional degree-one trace. All constants use the approved
angular Fourier normalization.
-/

noncomputable section

open MeasureTheory FourierTransform Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate BoundedContinuousFunction

namespace KdV

/-- The inverse angular Fourier transform has the source's positive phase. -/
theorem angularFourierSchwartz_symm_eq_integral (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    angularFourierSchwartz.symm q x = (Real.sqrt (2 * Real.pi))⁻¹ •
      ∫ ξ : ℝ, Complex.exp (((x * ξ) : ℝ) * Complex.I) * q ξ := by
  change (𝓕⁻ (angularUnscale q) : 𝓢(ℝ, ℂ)) x = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have hphase (v : ℝ) : -2 * Real.pi * v * -x = x * (v * (2 * Real.pi)) := by ring
  simp_rw [hphase, angularUnscale_apply, smul_comm _ (Real.sqrt (2 * Real.pi)),
    integral_smul, smul_eq_mul]
  rw [Measure.integral_comp_mul_right
    (fun ξ : ℝ => Complex.exp (((x * ξ) : ℝ) * Complex.I) * q ξ) (2 * Real.pi),
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_smul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  exact Real.sq_sqrt Real.two_pi_pos.le

/-- The inverse angular integral is absolutely integrable for Schwartz inputs. -/
theorem integrable_angularFourier_inverse_integrand (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun ξ : ℝ => Complex.exp (((x * ξ) : ℝ) * Complex.I) * q ξ) volume := by
  simpa [mul_neg, mul_comm] using integrable_angularFourier_integrand q (-x)

/-- The single resolvent weight has its exact positive-κ integral. -/
theorem integral_resolvent_weight (κ : ℝ) (hκ : 0 < κ) :
    (∫ ξ : ℝ, (ξ ^ 2 + κ ^ 2)⁻¹) = Real.pi / κ := by
  have hs (ξ : ℝ) : (ξ ^ 2 + κ ^ 2)⁻¹ =
      (κ ^ 2)⁻¹ * (1 + (ξ / κ) ^ 2)⁻¹ := by
    field_simp
    exact add_comm _ _
  simp_rw [hs, integral_const_mul,
    Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) κ,
    integral_univ_inv_one_add_sq, abs_of_pos hκ, smul_eq_mul]
  field_simp

/-- The mixed position/frequency kernel for a weighted square-root resolvent. -/
def weightedSqrtKernel (κ : ℝ) (hκ : 0 < κ) (a : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    (a z.1 * Complex.exp (((z.1 * z.2) : ℝ) * Complex.I) * sqrtR0Symbol κ hκ z.2)

/-- The mixed kernel's squared norm separates the spatial and frequency weights. -/
theorem norm_weightedSqrtKernel_sq (κ : ℝ) (hκ : 0 < κ) (a : ℝ → ℂ) (z : ℝ × ℝ) :
    ‖weightedSqrtKernel κ hκ a z‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖a z.1‖ ^ 2 * (z.2 ^ 2 + κ ^ 2)⁻¹ := by
  simp only [weightedSqrtKernel, norm_smul, norm_mul, mul_pow,
    Complex.norm_exp_ofReal_mul_I, mul_one, sqrtR0Symbol_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_inv, inv_pow]
  rw [Real.sq_sqrt Real.two_pi_pos.le,
    Real.sq_sqrt (show 0 ≤ z.2 ^ 2 + κ ^ 2 by positivity), mul_assoc]

private theorem weightedSqrtKernel_aestronglyMeasurable (κ : ℝ) (hκ : 0 < κ)
    {a : ℝ → ℂ} (ha : AEStronglyMeasurable a volume) :
    AEStronglyMeasurable (weightedSqrtKernel κ hκ a) (volume.prod volume) := by
  exact (((ha.comp_fst (ν := (volume : Measure ℝ))).mul
    (by fun_prop : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (((z.1 * z.2) : ℝ) * Complex.I))).aestronglyMeasurable).mul
    ((sqrtR0Symbol κ hκ).continuous.comp continuous_snd).aestronglyMeasurable).const_smul
      ((Real.sqrt (2 * Real.pi))⁻¹)

/-- A square-integrable spatial weight gives an actual L² kernel. -/
theorem weightedSqrtKernel_memLp (κ : ℝ) (hκ : 0 < κ) {a : ℝ → ℂ}
    (ha : MemLp a 2 volume) :
    MemLp (weightedSqrtKernel κ hκ a) 2 (volume.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm
    (weightedSqrtKernel_aestronglyMeasurable κ hκ ha.aestronglyMeasurable)).mpr
  simpa [norm_weightedSqrtKernel_sq, mul_assoc] using
    (ha.norm.integrable_sq.mul_prod (integrable_resolvent_weight hκ)).const_mul
      ((2 * Real.pi)⁻¹)

/-- The source-normalized exact squared L² norm of the mixed kernel. -/
theorem integral_norm_weightedSqrtKernel_sq (κ : ℝ) (hκ : 0 < κ) {a : ℝ → ℂ}
    (ha : MemLp a 2 volume) :
    (∫ z, ‖weightedSqrtKernel κ hκ a z‖ ^ 2 ∂volume.prod volume) =
      (2 * κ)⁻¹ * ∫ x : ℝ, ‖a x‖ ^ 2 := by
  rw [integral_prod _ (weightedSqrtKernel_memLp κ hκ ha).norm.integrable_sq]
  simp_rw [norm_weightedSqrtKernel_sq, integral_const_mul,
    integral_resolvent_weight κ hκ, integral_mul_const, integral_const_mul]
  field_simp

private theorem weightedSqrtKernel_schwartz (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ → ℂ) (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ ξ : ℝ, weightedSqrtKernel κ hκ a (x, ξ) * q ξ) =
      a x * angularFourierSchwartz.symm
        (SchwartzMap.smulLeftCLM ℂ (sqrtR0Symbol κ hκ) q) x := by
  rw [angularFourierSchwartz_symm_eq_integral]
  simp only [weightedSqrtKernel,
    SchwartzMap.smulLeftCLM_apply (sqrtR0Symbol_hasTemperateGrowth κ hκ),
    smul_eq_mul, smul_mul_assoc, mul_assoc, integral_smul, integral_const_mul]
  rw [mul_smul_comm]

private theorem kernelOperator_weightedSqrtKernel_toLp (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ →ᵇ ℂ) (ha : MemLp (a : ℝ → ℂ) 2 volume) (q : 𝓢(ℝ, ℂ)) :
    kernelOperator (weightedSqrtKernel_memLp κ hκ ha) (q.toLp 2 (volume : Measure ℝ)) =
      boundedMultiplier a (angularFourierL2.symm
        (boundedMultiplier (sqrtR0Symbol κ hκ) (q.toLp 2 (volume : Measure ℝ)))) := by
  rw [boundedMultiplier_toLp _ (sqrtR0Symbol_hasTemperateGrowth κ hκ),
    angularFourierL2_symm_toLp]
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (weightedSqrtKernel_memLp κ hκ ha) (q.toLp 2 volume),
    coeFn_boundedMultiplier a
      ((angularFourierSchwartz.symm (SchwartzMap.smulLeftCLM ℂ (sqrtR0Symbol κ hκ) q)).toLp
        2 volume),
    (angularFourierSchwartz.symm (SchwartzMap.smulLeftCLM ℂ (sqrtR0Symbol κ hκ) q)).coeFn_toLp
      2 volume] with x hK hM hF
  rw [kernelOperator_apply, hK, hM, hF,
    kernelApply_congr_input _ (q.coeFn_toLp 2 volume)]
  exact weightedSqrtKernel_schwartz κ hκ a q x

/-- The mixed kernel realizes the actual multiplier and inverse Fourier operator on L². -/
theorem kernelOperator_weightedSqrtKernel (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ →ᵇ ℂ) (ha : MemLp (a : ℝ → ℂ) 2 volume) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    kernelOperator (weightedSqrtKernel_memLp κ hκ ha) f =
      boundedMultiplier a (angularFourierL2.symm (boundedMultiplier (sqrtR0Symbol κ hκ) f)) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top).induction_on f ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact kernelOperator_weightedSqrtKernel_toLp κ hκ a ha

/-- The concrete Hilbert–Schmidt factor obtained by returning the input to position space. -/
def weightedSqrtHS (κ : ℝ) (hκ : 0 < κ) {a : ℝ → ℂ} (ha : MemLp a 2 volume) :
    HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  rightMultiply (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    angularFourierL2.toLinearIsometry.toContinuousLinearMap
    (hs_of_l2_kernel (weightedSqrtKernel_memLp κ hκ ha))

private theorem norm_fourierRightMultiply
    (v : HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ‖rightMultiply (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      angularFourierL2.toLinearIsometry.toContinuousLinearMap v‖ = ‖v‖ := by
  rw [rightMultiply_apply, norm_adjointColumns]
  have hU : angularFourierL2.toLinearIsometry.toContinuousLinearMap.adjoint =
      angularFourierL2.symm.toLinearIsometry.toContinuousLinearMap :=
    angularFourierL2.adjoint_eq_symm
  rw [hU, ← norm_adjointColumns (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) v]
  simp [lp.norm_eq_tsum_rpow (show 0 < (2 : ENNReal).toReal by norm_num)]

/-- The actual weighted Hilbert–Schmidt factor has the exact source-normalized norm. -/
theorem norm_weightedSqrtHS_sq (κ : ℝ) (hκ : 0 < κ) {a : ℝ → ℂ}
    (ha : MemLp a 2 volume) :
    ‖weightedSqrtHS κ hκ ha‖ ^ 2 = (2 * κ)⁻¹ * ∫ x : ℝ, ‖a x‖ ^ 2 := by
  rw [weightedSqrtHS, norm_fourierRightMultiply, hsNorm_sq_kernel,
    integral_norm_weightedSqrtKernel_sq κ hκ ha]

/-- The faithful HS inclusion is the genuine bounded operator `a S`. -/
@[simp]
theorem inclusion_weightedSqrtHS (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ →ᵇ ℂ) (ha : MemLp (a : ℝ → ℂ) 2 volume) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (weightedSqrtHS κ hκ ha) =
      (boundedMultiplier a).comp (sqrtR0 κ hκ) := by
  ext f : 1
  simpa [weightedSqrtHS, HilbertSchmidt.inclusion, hs_of_l2_kernel, sqrtR0, fourierMultiplier]
    using kernelOperator_weightedSqrtKernel κ hκ a ha (angularFourierL2 f)

/-- A bounded square-integrable spatial coefficient makes `a S` Hilbert–Schmidt. -/
theorem weighted_sqrtR0_hs (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ →ᵇ ℂ) (ha : MemLp (a : ℝ → ℂ) 2 volume) :
    IsHilbertSchmidt (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      ((boundedMultiplier a).comp (sqrtR0 κ hκ)) := by
  rw [← inclusion_weightedSqrtHS κ hκ a ha]
  exact isHilbertSchmidt_toOperator _ _

private theorem weightedSqrtKernel_factor (κ : ℝ) (hκ : 0 < κ)
    (a : ℝ → ℂ) (z : ℝ × ℝ) :
    weightedSqrtKernel κ hκ a z = a z.1 * weightedSqrtKernel κ hκ (fun _ => 1) z := by
  rw [weightedSqrtKernel, weightedSqrtKernel, one_mul, mul_smul_comm, mul_assoc]

private theorem weightedSqrtKernel_pair (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ → ℂ) (z : ℝ × ℝ) :
    conj (weightedSqrtKernel κ hκ a z) * weightedSqrtKernel κ hκ b z =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (conj (a z.1) * b z.1) *
        (((z.2 ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [weightedSqrtKernel_factor κ hκ a, weightedSqrtKernel_factor κ hκ b, map_mul,
    mul_mul_mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, norm_weightedSqrtKernel_sq]
  simp [mul_assoc, mul_comm, mul_left_comm]

private theorem inner_weightedSqrtKernel (κ : ℝ) (hκ : 0 < κ) {a b : ℝ → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    inner ℂ (hs_of_l2_kernel (weightedSqrtKernel_memLp κ hκ ha))
      (hs_of_l2_kernel (weightedSqrtKernel_memLp κ hκ hb)) =
      (((2 * κ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, conj (a x) * b x := by
  rw [inner_hs_of_l2_kernel, integral_prod
    (fun z => conj (weightedSqrtKernel κ hκ a z) * weightedSqrtKernel κ hκ b z)
    (by
      simpa [Pi.mul_def] using (weightedSqrtKernel_memLp κ hκ ha).star.integrable_mul
        (weightedSqrtKernel_memLp κ hκ hb))]
  simp only [weightedSqrtKernel_pair, integral_const_mul, integral_complex_ofReal,
    integral_resolvent_weight κ hκ, integral_mul_const]
  push_cast
  field_simp

/-- The HS pairing of two weighted square-root resolvents is the actual spatial pairing. -/
theorem inner_weightedSqrtHS (κ : ℝ) (hκ : 0 < κ) {a b : ℝ → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    inner ℂ (weightedSqrtHS κ hκ ha) (weightedSqrtHS κ hκ hb) =
      (((2 * κ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, conj (a x) * b x := by
  let U : HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) →ₗᵢ[ℂ]
      HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    { (rightMultiply (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        angularFourierL2.toLinearIsometry.toContinuousLinearMap).toLinearMap with
      norm_map' := norm_fourierRightMultiply }
  change inner ℂ (U (hs_of_l2_kernel (weightedSqrtKernel_memLp κ hκ ha)))
    (U (hs_of_l2_kernel (weightedSqrtKernel_memLp κ hκ hb))) = _
  rw [U.inner_map_map, inner_weightedSqrtKernel κ hκ ha hb]

/-- The legal two-HS product trace of weighted factors is the spatial pairing. -/
theorem trace_weightedSqrtHS_product (κ : ℝ) (hκ : 0 < κ) {a b : ℝ → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (HilbertSchmidt.product ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (adjointColumns (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (weightedSqrtHS κ hκ ha)) (weightedSqrtHS κ hκ hb)) =
      (((2 * κ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, conj (a x) * b x := by
  change TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
    (hsProduct _ (adjointColumns _ (weightedSqrtHS κ hκ ha)) (weightedSqrtHS κ hκ hb)) = _
  rw [trace_hsProduct_comm, trace_hsProduct, adjointColumns_adjointColumns, ← lp.inner_eq_tsum]
  exact inner_weightedSqrtHS κ hκ ha hb

end KdV
