import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Bounded multiplication on complex L²

The multiplier is realized by the actual L∞ class of a bounded continuous
coefficient and the L∞ × L² Hölder map. No finite-measure hypothesis is used.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction

namespace KdV.OperatorIdeals

/-- Multiplication by a bounded continuous complex coefficient on the real line. -/
def boundedMultiplier (m : ℝ →ᵇ ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2
    ((m.memLp_top (μ := volume)).toLp m)

/-- The bounded operator represents pointwise multiplication almost everywhere. -/
theorem coeFn_boundedMultiplier (m : ℝ →ᵇ ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (boundedMultiplier m f : ℝ → ℂ) =ᵐ[volume] fun x => m x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((m.memLp_top (μ := volume)).toLp m) f,
    (m.memLp_top (μ := volume)).coeFn_toLp] with x hmul hm
  simpa [boundedMultiplier, hm] using hmul

private theorem norm_coefficient_le (m : ℝ →ᵇ ℂ) :
    ‖(m.memLp_top (μ := volume)).toLp m‖ ≤ ‖m‖ := by
  rw [Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  rw [eLpNorm_exponent_top m.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall m.norm_coe_le_norm)

/-- The multiplier operator norm is bounded by the coefficient's supremum norm. -/
theorem norm_boundedMultiplier_le (m : ℝ →ᵇ ℂ) : ‖boundedMultiplier m‖ ≤ ‖m‖ := by
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure ℝ) ⊤ 2 2‖ *
        ‖(m.memLp_top (μ := volume)).toLp m‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖m‖ := mul_le_mul
      ((ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le.trans
        (ContinuousLinearMap.opNorm_mul_le ℂ ℂ))
      (norm_coefficient_le m) (norm_nonneg _) zero_le_one
    _ = ‖m‖ := one_mul _

/-- Multiplication of coefficients realizes composition of bounded operators. -/
theorem boundedMultiplier_mul (m n : ℝ →ᵇ ℂ) :
    boundedMultiplier (m * n) = (boundedMultiplier m).comp (boundedMultiplier n) := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_boundedMultiplier (m * n) f,
    coeFn_boundedMultiplier m (boundedMultiplier n f), coeFn_boundedMultiplier n f]
    with x hmn hm hn
  simp [hmn, hm, hn, mul_assoc]

/-- A pointwise real coefficient gives a self-adjoint bounded operator. -/
theorem boundedMultiplier_selfAdjoint (m : ℝ →ᵇ ℂ) (hm : ∀ x, star (m x) = m x) :
    IsSelfAdjoint (boundedMultiplier m) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_boundedMultiplier m f, coeFn_boundedMultiplier m g] with x hf hg
  have hx : starRingEnd ℂ (m x) = m x := hm x
  simp [RCLike.inner_apply, hf, hg, hx, mul_comm, mul_left_comm]

end KdV.OperatorIdeals
