import KdVLean.FreeResolvent
import KdVLean.SobolevWeights

/-!
# Free-resolvent multipliers on Schwartz functions

The explicit square-root symbol has temperate growth, so it acts on actual
Schwartz functions. Its L² action agrees with the previously constructed
square root. Real Schwartz multiplication gives the actual self-adjoint
bounded sandwich; Hilbert–Schmidt membership is a separate obligation.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace KdV

private theorem scaled_sqrt_resolvent_temperate (κ : ℝ) :
    (fun ξ : ℝ => κ⁻¹ * (1 + ‖ξ / κ‖ ^ 2) ^ (-1 / 2 : ℝ)).HasTemperateGrowth := by
  simpa [Function.comp_def, Pi.mul_def, div_eq_mul_inv, mul_comm, mul_pow, inv_pow, sq_abs] using
    (Function.HasTemperateGrowth.const (E := ℝ) κ⁻¹).mul
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1 / 2)).comp
        (κ⁻¹ • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)

private theorem sqrt_resolvent_scaled {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    κ⁻¹ * (1 + ‖ξ / κ‖ ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (ξ ^ 2 + κ ^ 2))⁻¹ := by
  have hden : κ ^ 2 * (1 + ‖ξ / κ‖ ^ 2) = ξ ^ 2 + κ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, div_pow]
    field_simp
    exact add_comm _ _
  rw [Real.rpow_div_two_eq_sqrt (-1) (show 0 ≤ 1 + ‖ξ / κ‖ ^ 2 by positivity),
    Real.rpow_neg_one, ← hden, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le, mul_inv]

/-- The actual square-root symbol is a valid smooth Schwartz multiplier. -/
theorem sqrtR0Symbol_hasTemperateGrowth (κ : ℝ) (hκ : 0 < κ) :
    (sqrtR0Symbol κ hκ : ℝ → ℂ).HasTemperateGrowth := by
  convert Complex.ofRealCLM.hasTemperateGrowth.comp (scaled_sqrt_resolvent_temperate κ) using 1
  funext ξ
  exact congrArg Complex.ofReal (sqrt_resolvent_scaled hκ ξ).symm

/-- Multiplication by the square-root symbol, conjugated on Schwartz space. -/
def sqrtR0Schwartz (κ : ℝ) (hκ : 0 < κ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  angularFourierSchwartz.symm.toContinuousLinearMap.comp
    ((SchwartzMap.smulLeftCLM ℂ (sqrtR0Symbol κ hκ)).comp
      angularFourierSchwartz.toContinuousLinearMap)

/-- The Schwartz construction has the same explicit Fourier multiplier. -/
@[simp]
theorem angularFourierSchwartz_sqrtR0Schwartz (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    angularFourierSchwartz (sqrtR0Schwartz κ hκ q) =
      SchwartzMap.smulLeftCLM ℂ (sqrtR0Symbol κ hκ) (angularFourierSchwartz q) := by
  simp [sqrtR0Schwartz]

/-- Bounded Schwartz multiplication agrees with the actual L² multiplier. -/
theorem boundedMultiplier_toLp (m : ℝ →ᵇ ℂ) (hm : (m : ℝ → ℂ).HasTemperateGrowth)
    (q : 𝓢(ℝ, ℂ)) :
    OperatorIdeals.boundedMultiplier m (q.toLp 2 (volume : Measure ℝ)) =
      (SchwartzMap.smulLeftCLM ℂ m q).toLp 2 (volume : Measure ℝ) := by
  apply Lp.ext
  filter_upwards [OperatorIdeals.coeFn_boundedMultiplier m (q.toLp 2 volume),
    q.coeFn_toLp 2 volume, (SchwartzMap.smulLeftCLM ℂ m q).coeFn_toLp 2 volume]
    with x hmul hq hs
  simp [hmul, hq, hs, SchwartzMap.smulLeftCLM_apply hm, smul_eq_mul]

/-- The Schwartz action is the restriction of the actual L² square root. -/
@[simp]
theorem sqrtR0_toLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) :
    sqrtR0 κ hκ (q.toLp 2 (volume : Measure ℝ)) =
      (sqrtR0Schwartz κ hκ q).toLp 2 (volume : Measure ℝ) := by
  apply angularFourierL2.injective
  simpa [sqrtR0] using boundedMultiplier_toLp (sqrtR0Symbol κ hκ)
    (sqrtR0Symbol_hasTemperateGrowth κ hκ) (angularFourierSchwartz q)

/-- The Schwartz action obeys the source Fourier formula pointwise. -/
theorem sqrtR0Schwartz_fourier_apply (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz (sqrtR0Schwartz κ hκ q) ξ =
      angularFourierSchwartz q ξ / (Real.sqrt (ξ ^ 2 + κ ^ 2) : ℂ) := by
  simp [SchwartzMap.smulLeftCLM_apply (sqrtR0Symbol_hasTemperateGrowth κ hκ),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The actual bounded L² multiplication operator associated to a Schwartz function. -/
def schwartzL2Multiplier (q : 𝓢(ℝ, ℂ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  OperatorIdeals.boundedMultiplier q.toBoundedContinuousFunction

/-- Schwartz multiplication has its usual pointwise action on L² representatives. -/
theorem schwartzL2Multiplier_coeFn (q : 𝓢(ℝ, ℂ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (schwartzL2Multiplier q f : ℝ → ℂ) =ᵐ[volume] fun x => q x * f x := by
  simpa [schwartzL2Multiplier] using
    OperatorIdeals.coeFn_boundedMultiplier q.toBoundedContinuousFunction f

/-- On Schwartz inputs, the L² product is the ordinary Schwartz product. -/
@[simp]
theorem schwartzL2Multiplier_toLp (q f : 𝓢(ℝ, ℂ)) :
    schwartzL2Multiplier q (f.toLp 2 (volume : Measure ℝ)) =
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) q f).toLp 2
        (volume : Measure ℝ) := by
  apply Lp.ext
  filter_upwards [schwartzL2Multiplier_coeFn q (f.toLp 2 volume), f.coeFn_toLp 2 volume,
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) q f).coeFn_toLp 2 volume]
    with x hmul hf hp
  simp [hmul, hf, hp]

/-- Multiplication by a real Schwartz profile is self-adjoint on complex L². -/
theorem schwartzL2Multiplier_real_selfAdjoint (q : 𝓢(ℝ, ℝ)) :
    IsSelfAdjoint (schwartzL2Multiplier (schwartzComplexify q)) := by
  exact OperatorIdeals.boundedMultiplier_selfAdjoint _ (fun x => by simp)

/-- The genuine bounded-operator sandwich for a real Schwartz profile. -/
def sandwichSchwartz (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (sqrtR0 κ hκ).comp ((schwartzL2Multiplier (schwartzComplexify q)).comp (sqrtR0 κ hκ))

/-- The actual Schwartz sandwich is self-adjoint. -/
theorem sandwichSchwartz_selfAdjoint (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    IsSelfAdjoint (sandwichSchwartz κ hκ q) := by
  simpa [sandwichSchwartz, (sqrtR0_selfAdjoint κ hκ).adjoint_eq] using
    (schwartzL2Multiplier_real_selfAdjoint q).adjoint_conj (sqrtR0 κ hκ)

/-- Every factor in the sandwich preserves Schwartz inputs with exact L² agreement. -/
theorem sandwichSchwartz_toLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    sandwichSchwartz κ hκ q (f.toLp 2 (volume : Measure ℝ)) =
      (sqrtR0Schwartz κ hκ
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (schwartzComplexify q)
          (sqrtR0Schwartz κ hκ f))).toLp 2 (volume : Measure ℝ) := by
  simp [sandwichSchwartz]

end KdV
