import KdVLean.WeightedResolventKernel
import KdVLean.SandwichExtension
import Mathlib.Basic.Sign.Basic

/-!
# The exceptional degree-one Schwartz trace

For a real Schwartz profile h, the actual sandwich S h S is represented in
trace class by B† sign(h) B, where B = sqrt(abs(h)) S. The spatial L¹
information proves B is Hilbert–Schmidt. No diagonal trace of an arbitrary
L² kernel is used.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate BoundedContinuousFunction

namespace KdV

private theorem schwartzSqrtAbs_bound (h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ‖(Real.sqrt |h x| : ℂ)‖ ≤ Real.sqrt ‖h.toBoundedContinuousFunction‖ := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (h.toBoundedContinuousFunction.norm_coe_le_norm x)

/-- The source weight `sqrt(abs(h))` as a bounded continuous complex coefficient. -/
def schwartzSqrtAbs (h : 𝓢(ℝ, ℝ)) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => (Real.sqrt |h x| : ℂ))
    (by fun_prop) (Real.sqrt ‖h.toBoundedContinuousFunction‖) (schwartzSqrtAbs_bound h)

@[simp]
theorem schwartzSqrtAbs_apply (h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzSqrtAbs h x = (Real.sqrt |h x| : ℂ) := rfl

/-- The squared spatial weight is exactly `abs(h)`. -/
theorem norm_schwartzSqrtAbs_sq (h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ‖schwartzSqrtAbs h x‖ ^ 2 = |h x| := by
  rw [schwartzSqrtAbs_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (abs_nonneg _)]

/-- Schwartz L¹ integrability supplies the extra L² information on `sqrt(abs(h))`. -/
theorem schwartzSqrtAbs_memLp (h : 𝓢(ℝ, ℝ)) :
    MemLp (schwartzSqrtAbs h : ℝ → ℂ) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (schwartzSqrtAbs h).continuous.aestronglyMeasurable).mpr
  simpa [norm_schwartzSqrtAbs_sq, Real.norm_eq_abs] using (h.integrable (μ := volume)).norm

/-- The source's exact Hilbert–Schmidt norm for the square-root absolute-value factor. -/
theorem norm_schwartzSqrtAbsHS_sq (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    ‖weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)‖ ^ 2 =
      (2 * κ)⁻¹ * ∫ x : ℝ, |h x| := by
  simpa [norm_schwartzSqrtAbs_sq] using norm_weightedSqrtHS_sq κ hκ (schwartzSqrtAbs_memLp h)

/-- The real sign of h, embedded in the complex coefficient field; its value at zero is zero. -/
def schwartzSign (h : 𝓢(ℝ, ℝ)) (x : ℝ) : ℂ := ((SignType.sign (h x) : ℝ) : ℂ)

private theorem schwartzSign_eq_ite (h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzSign h x = if 0 < h x then 1 else if h x < 0 then -1 else 0 := by
  rcases lt_trichotomy (h x) 0 with hn | hz | hp
  all_goals simp_all [schwartzSign, sign_apply, not_lt_of_gt]

/-- The sign coefficient is measurable even at zeros of the profile. -/
theorem measurable_schwartzSign (h : 𝓢(ℝ, ℝ)) : Measurable (schwartzSign h) := by
  rw [show schwartzSign h = (fun x => if 0 < h x then 1 else if h x < 0 then -1 else 0)
    from funext (schwartzSign_eq_ite h)]
  exact measurable_const.ite (measurableSet_lt measurable_const h.continuous.measurable)
    (measurable_const.ite (measurableSet_lt h.continuous.measurable measurable_const) measurable_const)

/-- The sign coefficient is bounded in modulus by one. -/
theorem norm_schwartzSign_le (h : 𝓢(ℝ, ℝ)) (x : ℝ) : ‖schwartzSign h x‖ ≤ 1 := by
  rw [schwartzSign_eq_ite]
  split_ifs <;> simp

/-- The sign coefficient defines a genuine L∞ class on the real line. -/
theorem schwartzSign_memLp_top (h : 𝓢(ℝ, ℝ)) : MemLp (schwartzSign h) ⊤ volume := by
  exact memLp_top_of_bound (measurable_schwartzSign h).aestronglyMeasurable 1
    (Eventually.of_forall (norm_schwartzSign_le h))

/-- Multiplication by the measurable sign coefficient, using the actual L∞ × L² map. -/
def schwartzSignMultiplier (h : 𝓢(ℝ, ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2
    ((schwartzSign_memLp_top h).toLp (schwartzSign h))

/-- The sign multiplier has the required pointwise action almost everywhere. -/
theorem schwartzSignMultiplier_coeFn (h : 𝓢(ℝ, ℝ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (schwartzSignMultiplier h f : ℝ → ℂ) =ᵐ[volume] fun x => schwartzSign h x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((schwartzSign_memLp_top h).toLp (schwartzSign h)) f,
    (schwartzSign_memLp_top h).coeFn_toLp] with x hmul hs
  simpa [schwartzSignMultiplier, hs] using hmul

private theorem schwartzSqrtAbs_sign (h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzSqrtAbs h x * schwartzSign h x * schwartzSqrtAbs h x = (h x : ℂ) := by
  simp only [schwartzSqrtAbs_apply, schwartzSign]
  rw [mul_right_comm, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _),
    ← Complex.ofReal_mul, abs_mul_sign]

private theorem schwartzSqrtAbsMultiplier_selfAdjoint (h : 𝓢(ℝ, ℝ)) :
    IsSelfAdjoint (boundedMultiplier (schwartzSqrtAbs h)) := by
  exact boundedMultiplier_selfAdjoint _ (fun x => by simp)

private theorem schwartzSqrtAbs_sign_multipliers (h : 𝓢(ℝ, ℝ)) :
    (boundedMultiplier (schwartzSqrtAbs h)).comp
      ((schwartzSignMultiplier h).comp (boundedMultiplier (schwartzSqrtAbs h))) =
      schwartzL2Multiplier (schwartzComplexify h) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_boundedMultiplier (schwartzSqrtAbs h)
    (schwartzSignMultiplier h (boundedMultiplier (schwartzSqrtAbs h) f)),
    schwartzSignMultiplier_coeFn h (boundedMultiplier (schwartzSqrtAbs h) f),
    coeFn_boundedMultiplier (schwartzSqrtAbs h) f,
    schwartzL2Multiplier_coeFn (schwartzComplexify h) f] with x h₁ h₂ h₃ hh
  simp only [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, hh, schwartzComplexify_apply,
    ← mul_assoc]
  rw [schwartzSqrtAbs_sign]

/-- The source's actual two-HS factorization as a concrete trace-class element. -/
def sandwichSchwartzTC (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertSchmidt.product ℂ (Lp ℂ 2 (volume : Measure ℝ))
    (adjointColumns (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)))
    (leftMultiply (schwartzSignMultiplier h) (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)))

/-- The trace-class representative is exactly the existing bounded sandwich `S h S`. -/
@[simp]
theorem inclusion_sandwichSchwartzTC (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (sandwichSchwartzTC κ hκ h) =
      sandwichSchwartz κ hκ h := by
  rw [sandwichSchwartzTC, HilbertSchmidt.inclusion_product]
  change (toOperator _ (adjointColumns _ (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)))).comp
    (toOperator _ (leftMultiply (schwartzSignMultiplier h)
      (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)))) = _
  rw [toOperator_adjointColumns, toOperator_leftMultiply]
  change (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
    (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h))).adjoint.comp
    ((schwartzSignMultiplier h).comp (HilbertSchmidt.inclusion ℂ
      (Lp ℂ 2 (volume : Measure ℝ)) (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)))) = _
  rw [inclusion_weightedSqrtHS, ContinuousLinearMap.adjoint_comp,
    (schwartzSqrtAbsMultiplier_selfAdjoint h).adjoint_eq, (sqrtR0_selfAdjoint κ hκ).adjoint_eq]
  ext f : 1
  exact congrArg (sqrtR0 κ hκ)
    (DFunLike.congr_fun (schwartzSqrtAbs_sign_multipliers h) (sqrtR0 κ hκ f))

/-- The real Schwartz sandwich is a genuine trace-class operator. -/
theorem sandwich_schwartz_traceClass (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    ∃ T : TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) T = sandwichSchwartz κ hκ h := by
  exact ⟨sandwichSchwartzTC κ hκ h, inclusion_sandwichSchwartzTC κ hκ h⟩

private theorem schwartzSignSqrtAbs_memLp (h : 𝓢(ℝ, ℝ)) :
    MemLp (fun x => schwartzSign h x * schwartzSqrtAbs h x) 2 volume := by
  exact (schwartzSign_memLp_top h).fun_mul (schwartzSqrtAbs_memLp h)

private theorem leftMultiply_sign_weightedSqrtHS (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    leftMultiply (schwartzSignMultiplier h) (weightedSqrtHS κ hκ (schwartzSqrtAbs_memLp h)) =
      weightedSqrtHS κ hκ (schwartzSignSqrtAbs_memLp h) := by
  apply HilbertSchmidt.inclusion_injective
  simp only [HilbertSchmidt.inclusion, operatorInclusion_apply, toOperator_leftMultiply,
    weightedSqrtHS, toOperator_rightMultiply, hs_of_l2_kernel, toOperator_kernelColumns]
  ext f : 1
  apply Lp.ext
  filter_upwards [schwartzSignMultiplier_coeFn h
    (kernelLp (weightedSqrtKernel_memLp κ hκ (schwartzSqrtAbs_memLp h)) (angularFourierL2 f)),
    kernelLp_coeFn (weightedSqrtKernel_memLp κ hκ (schwartzSqrtAbs_memLp h)) (angularFourierL2 f),
    kernelLp_coeFn (weightedSqrtKernel_memLp κ hκ (schwartzSignSqrtAbs_memLp h))
      (angularFourierL2 f)] with x hs ha hb
  change schwartzSignMultiplier h
    (kernelLp (weightedSqrtKernel_memLp κ hκ (schwartzSqrtAbs_memLp h)) (angularFourierL2 f)) x =
    kernelLp (weightedSqrtKernel_memLp κ hκ (schwartzSignSqrtAbs_memLp h)) (angularFourierL2 f) x
  rw [hs, ha, hb]
  simp [kernelApply, weightedSqrtKernel, mul_assoc, integral_const_mul]
  ring

/-- The exceptional degree-one trace, using the source's extra Schwartz L¹ information. -/
theorem trace_sandwich_schwartz (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (sandwichSchwartzTC κ hκ h) =
      (((2 * κ)⁻¹ * ∫ x : ℝ, h x : ℝ) : ℂ) := by
  rw [sandwichSchwartzTC, leftMultiply_sign_weightedSqrtHS, trace_weightedSqrtHS_product]
  have hc (x : ℝ) : conj (schwartzSqrtAbs h x) = schwartzSqrtAbs h x := by simp
  simp_rw [hc, ← mul_assoc, schwartzSqrtAbs_sign]
  rw [integral_complex_ofReal, Complex.ofReal_mul]

/-- This is the same operator as the existing continuous H-minus-one sandwich extension. -/
theorem inclusion_sandwichSchwartzTC_eq_A (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ)) :
    TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (sandwichSchwartzTC κ hκ h) =
      HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (A κ hκ (schwartzToHMinusOne h)) := by
  rw [inclusion_sandwichSchwartzTC, A_eq_sandwich_schwartz]

/-- The value is independent of the trace-class representative of the actual sandwich. -/
theorem trace_sandwich_schwartz_of_inclusion (κ : ℝ) (hκ : 0 < κ) (h : 𝓢(ℝ, ℝ))
    (T : TraceClass ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hT : TraceClass.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) T = sandwichSchwartz κ hκ h) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) T =
      (((2 * κ)⁻¹ * ∫ x : ℝ, h x : ℝ) : ℂ) := by
  have heq : T = sandwichSchwartzTC κ hκ h :=
    TraceClass.inclusion_injective ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (hT.trans (inclusion_sandwichSchwartzTC κ hκ h).symm)
  rw [heq, trace_sandwich_schwartz]

end KdV
