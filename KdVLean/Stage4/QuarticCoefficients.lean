import KdVLean.Stage4.CubicSecondCoefficient
import KdVLean.Stage4.QuarticTraceLimit

noncomputable section
open KdV.Stage4 MeasureTheory Finset
namespace KdV

theorem stage4_P_two :
  ∀ q : Profile,
    C 3 1 q = -(15:ℝ)/64 * ∫ x : ℝ, q x * (deriv (q : ℝ → ℝ) x)^2 ∧
    C 4 0 q = (5:ℝ)/32 * ∫ x : ℝ, q x ^ 4 ∧
    P 2 q = 10 * (∫ x : ℝ, q x * (deriv (q : ℝ → ℝ) x)^2) + 5 * ∫ x : ℝ, q x^4 := by
  intro q
  refine ⟨stage4_C_three_one q, stage4_C_four_zero q, ?_⟩
  have h := stage4_P_normalized 2 q
  have hI : Icc 3 4 = ({3,4} : Finset ℕ) := by decide
  norm_num [hI,stage4_C_three_one,stage4_C_four_zero] at h
  linarith

end KdV
