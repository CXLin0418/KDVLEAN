import KdVLean.OperatorIdeals.L2Multiplier
import KdVLean.FourierNormalization
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The free resolvent and its square root

The operators are defined from the explicit positive-κ symbols using the
source angular Fourier unitary. No unbounded spectral theorem is used.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped ENNReal BoundedContinuousFunction

namespace KdV

/-- A bounded Fourier multiplier in the source angular-frequency normalization. -/
def fourierMultiplier (m : ℝ →ᵇ ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  angularFourierL2.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedMultiplier m).comp
      angularFourierL2.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Fourier transforming the constructed operator recovers its multiplier action. -/
@[simp]
theorem angularFourierL2_fourierMultiplier (m : ℝ →ᵇ ℂ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierL2 (fourierMultiplier m f) = boundedMultiplier m (angularFourierL2 f) := by
  simp [fourierMultiplier]

/-- Fourier conjugation preserves the coefficient norm bound. -/
theorem norm_fourierMultiplier_le (m : ℝ →ᵇ ℂ) : ‖fourierMultiplier m‖ ≤ ‖m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) (fun f => ?_)
  simpa [fourierMultiplier] using ((boundedMultiplier m).le_opNorm (angularFourierL2 f)).trans
    (mul_le_mul_of_nonneg_right (norm_boundedMultiplier_le m) (norm_nonneg _))

/-- Products of Fourier symbols realize composition. -/
theorem fourierMultiplier_mul (m n : ℝ →ᵇ ℂ) :
    fourierMultiplier (m * n) = (fourierMultiplier m).comp (fourierMultiplier n) := by
  ext1 f
  simp [fourierMultiplier, boundedMultiplier_mul]

/-- Pointwise real Fourier symbols yield self-adjoint operators. -/
theorem fourierMultiplier_selfAdjoint (m : ℝ →ᵇ ℂ) (hm : ∀ ξ, star (m ξ) = m ξ) :
    IsSelfAdjoint (fourierMultiplier m) := by
  simpa [fourierMultiplier] using (boundedMultiplier_selfAdjoint m hm).adjoint_conj
    angularFourierL2.toContinuousLinearEquiv.toContinuousLinearMap

private theorem continuous_resolvent_symbol {κ : ℝ} (hκ : 0 < κ) :
    Continuous (fun ξ : ℝ => (((ξ ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ)) := by
  exact Complex.continuous_ofReal.comp (((continuous_id.pow 2).add continuous_const).inv₀
    (fun ξ => (add_pos_of_nonneg_of_pos (sq_nonneg ξ) (sq_pos_of_pos hκ)).ne'))

private theorem norm_resolvent_symbol_le {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    ‖(((ξ ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ (κ ^ 2)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (ξ ^ 2 + κ ^ 2)⁻¹ by positivity)]
  exact inv_anti₀ (sq_pos_of_pos hκ) (le_add_of_nonneg_left (sq_nonneg ξ))

/-- The explicit positive-κ symbol of the free resolvent. -/
def R0Symbol (κ : ℝ) (hκ : 0 < κ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : ℝ => (((ξ ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ))
    (continuous_resolvent_symbol hκ) ((κ ^ 2)⁻¹) (norm_resolvent_symbol_le hκ)

@[simp]
theorem R0Symbol_apply (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    R0Symbol κ hκ ξ = (((ξ ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) := rfl

/-- The uniform symbol bound has the source parameter scaling. -/
theorem norm_R0Symbol_le (κ : ℝ) (hκ : 0 < κ) : ‖R0Symbol κ hκ‖ ≤ (κ ^ 2)⁻¹ := by
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    (continuous_resolvent_symbol hκ) (inv_nonneg.mpr (sq_nonneg κ))
    (norm_resolvent_symbol_le hκ)

private theorem continuous_sqrt_resolvent_symbol {κ : ℝ} (hκ : 0 < κ) :
    Continuous (fun ξ : ℝ => (((Real.sqrt (ξ ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ)) := by
  exact Complex.continuous_ofReal.comp
    (((continuous_id.pow 2).add continuous_const).sqrt.inv₀
      (fun ξ => (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (sq_nonneg ξ) (sq_pos_of_pos hκ))).ne'))

private theorem norm_sqrt_resolvent_symbol_le {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    ‖(((Real.sqrt (ξ ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ)‖ ≤ κ⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ hκ (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ξ)))

/-- The positive real square-root symbol, as a bounded complex coefficient. -/
def sqrtR0Symbol (κ : ℝ) (hκ : 0 < κ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : ℝ => (((Real.sqrt (ξ ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ))
    (continuous_sqrt_resolvent_symbol hκ) κ⁻¹ (norm_sqrt_resolvent_symbol_le hκ)

@[simp]
theorem sqrtR0Symbol_apply (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    sqrtR0Symbol κ hκ ξ = (((Real.sqrt (ξ ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ) := rfl

/-- The square-root symbol is uniformly bounded by κ⁻¹. -/
theorem norm_sqrtR0Symbol_le (κ : ℝ) (hκ : 0 < κ) : ‖sqrtR0Symbol κ hκ‖ ≤ κ⁻¹ := by
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    (continuous_sqrt_resolvent_symbol hκ) (inv_nonneg.mpr hκ.le)
    (norm_sqrt_resolvent_symbol_le hκ)

/-- The chosen positive square-root symbol squares to the resolvent symbol. -/
theorem sqrtR0Symbol_sq (κ : ℝ) (hκ : 0 < κ) :
    sqrtR0Symbol κ hκ * sqrtR0Symbol κ hκ = R0Symbol κ hκ := by
  ext ξ
  simp only [BoundedContinuousFunction.mul_apply, sqrtR0Symbol_apply, R0Symbol_apply,
    ← Complex.ofReal_mul]
  rw [← pow_two, inv_pow, Real.sq_sqrt (show 0 ≤ ξ ^ 2 + κ ^ 2 by positivity)]

/-- The free resolvent defined by its explicit angular Fourier symbol. -/
def R0 (κ : ℝ) (hκ : 0 < κ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  fourierMultiplier (R0Symbol κ hκ)

/-- The positive-symbol square root of the free resolvent. -/
def sqrtR0 (κ : ℝ) (hκ : 0 < κ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  fourierMultiplier (sqrtR0Symbol κ hκ)

/-- The constructed square root composes with itself to the actual resolvent. -/
theorem sqrtR0_sq (κ : ℝ) (hκ : 0 < κ) :
    (sqrtR0 κ hκ).comp (sqrtR0 κ hκ) = R0 κ hκ := by
  rw [sqrtR0, ← fourierMultiplier_mul, sqrtR0Symbol_sq, R0]

/-- The free resolvent is self-adjoint. -/
theorem R0_selfAdjoint (κ : ℝ) (hκ : 0 < κ) : IsSelfAdjoint (R0 κ hκ) := by
  exact fourierMultiplier_selfAdjoint (R0Symbol κ hκ) (fun ξ => by simp)

/-- The explicitly constructed square root is self-adjoint. -/
theorem sqrtR0_selfAdjoint (κ : ℝ) (hκ : 0 < κ) : IsSelfAdjoint (sqrtR0 κ hκ) := by
  exact fourierMultiplier_selfAdjoint (sqrtR0Symbol κ hκ) (fun ξ => by simp)

/-- The free-resolvent operator norm is at most κ⁻². -/
theorem norm_R0_le (κ : ℝ) (hκ : 0 < κ) : ‖R0 κ hκ‖ ≤ (κ ^ 2)⁻¹ :=
  (norm_fourierMultiplier_le (R0Symbol κ hκ)).trans (norm_R0Symbol_le κ hκ)

/-- The square-root operator norm is at most κ⁻¹. -/
theorem norm_sqrtR0_le (κ : ℝ) (hκ : 0 < κ) : ‖sqrtR0 κ hκ‖ ≤ κ⁻¹ :=
  (norm_fourierMultiplier_le (sqrtR0Symbol κ hκ)).trans (norm_sqrtR0Symbol_le κ hκ)

/-- The exact source Fourier formula for the resolvent, for every complex L² input. -/
theorem R0_fourier (κ : ℝ) (hκ : 0 < κ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (angularFourierL2 (R0 κ hκ f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => angularFourierL2 f ξ / ((ξ ^ 2 + κ ^ 2 : ℝ) : ℂ) := by
  simpa [R0, div_eq_mul_inv, mul_comm] using
    coeFn_boundedMultiplier (R0Symbol κ hκ) (angularFourierL2 f)

/-- The exact source Fourier formula for the square root, with the positive real square root. -/
theorem sqrtR0_fourier (κ : ℝ) (hκ : 0 < κ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (angularFourierL2 (sqrtR0 κ hκ f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => angularFourierL2 f ξ / (Real.sqrt (ξ ^ 2 + κ ^ 2) : ℂ) := by
  simpa [sqrtR0, div_eq_mul_inv, mul_comm] using
    coeFn_boundedMultiplier (sqrtR0Symbol κ hκ) (angularFourierL2 f)

end KdV
