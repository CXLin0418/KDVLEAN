import KdVLean.Stage4.SourceNotation
noncomputable section
open MeasureTheory
namespace KdV
open Stage4

theorem stage4_cubic_moment_reduction :
    ∀ q : Profile, P 1 q = (4/3 : ℝ) * moment 3 0 * ∫ x : ℝ, q x^3 := by
  intro q
  have F0 (y : Fin (3-1) → ℝ) : F y q 0 = ∫ x : ℝ, q x ^ 3 := by
    simp only [F, zero_mul, add_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by norm_num; ring
  have hC : C 3 0 q = (moment 3 0 * ∫ x : ℝ, q x^3)/8 := by
    simp only [C,Nat.mul_zero,iteratedDeriv_zero,F0,integral_mul_const,
      moment,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one]
    norm_num
  norm_num [P, Finset.Icc_self, hC]
  ring

end KdV
