import KdVLean.Stage4.CubicTraceDifference

noncomputable section
open MeasureTheory Real KdV.Stage4
namespace KdV

theorem stage4_cubic_sharp : ∀ (κ : ℝ) (hκ : 0<κ) (q : Profile),
    |T κ hκ q 3 q / 3 - (∫ x : ℝ, q x^3)/(16*κ^5)| ≤
      5/(128*κ^7) * norm4 1 q * Q 1 q := by
  intro κ hk q
  have hf := cubic_frequency_bound q
  let K := 5*π/(64*κ^7)
  have hK : 0≤K := by dsimp [K];positivity
  have hh := norm_integral_le_of_norm_le (hf.1.const_mul K) (f:=cubicDelta κ q)
    (ae_of_all _ fun ξ => by
      rw [cubicDelta,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cubic_symbol_difference hk ξ) (norm_nonneg _))
  rw [integral_const_mul] at hh
  have hd := congrArg norm (cubic_trace_difference hk q)
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_smul,abs_of_pos (by positivity : 0<cubicFourierConstant^3)] at hd
  have ht : |T κ hk q 3 q / 3 - (∫ x : ℝ, q x^3)/(16*κ^5)| =
      cubicFourierConstant^3*‖∫ ξ,cubicDelta κ q ξ‖/3 := by
    rw [← hd,← abs_of_pos (by norm_num : 0<(3:ℝ)),← abs_div]
    congr 1;ring
  have hratio : cubicFourierConstant*sqrt (π/2) = 1/2 := by
    unfold cubicFourierConstant
    rw [← sqrt_inv,← sqrt_mul (by positivity),show (2*π)⁻¹*(π/2) = (1/2:ℝ)^2 by field_simp [pi_ne_zero],sqrt_sq (by norm_num)]
  rw [ht]
  calc
    _ ≤ cubicFourierConstant^3*(K*(6*sqrt (π/2)*norm4 1 q*Q 1 q))/3 := by
      gcongr
      exact hh.trans (mul_le_mul_of_nonneg_left hf.2 hK)
    _ = _ := by
      rw [show cubicFourierConstant^3*(K*(6*sqrt (π/2)*norm4 1 q*Q 1 q))/3 =
        cubicFourierConstant^2*(cubicFourierConstant*sqrt (π/2))*2*K*norm4 1 q*Q 1 q by ring,hratio,cubic_constant_sq]
      dsimp [K];field_simp [pi_ne_zero];ring

end KdV
