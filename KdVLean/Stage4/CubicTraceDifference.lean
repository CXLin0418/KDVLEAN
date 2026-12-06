import KdVLean.Stage4.CubicSymbolBound
import KdVLean.Stage4.CubicFrequencyBound

noncomputable section
open MeasureTheory Real KdV.Stage4
namespace KdV.Stage4
abbrev cubicFourierConstant := (sqrt (2*π))⁻¹

theorem cubic_constant_sq : cubicFourierConstant^2 = (2*π)⁻¹ := by
  rw [show cubicFourierConstant^2 = ((sqrt (2*π))^2)⁻¹ from inv_pow ..,sq_sqrt (by positivity)]

def cubicDelta (κ : ℝ) (q : Profile) (ξ : Fin 2 → ℝ) : ℂ :=
  ((fourierJ κ ξ - 3*π/(8*κ^5) : ℝ):ℂ)*frequencyProduct q ξ

theorem cubic_delta_integrable {κ : ℝ} (hk : 0<κ) (q : Profile) : Integrable (cubicDelta κ q) := by
  let D : ℂ := ((3*π/(8*κ^5) : ℝ):ℂ)
  have h := (integrable_fourierJ_product (d:=2) hk q).sub ((frequencyProduct_integrals (d:=2) q).1.const_mul D)
  unfold cubicDelta
  simp only [Complex.ofReal_sub,sub_mul]
  exact h

theorem cubic_trace_difference {κ : ℝ} (hk : 0<κ) (q : Profile) :
    ((T κ hk q 3 q - 3*(∫ x : ℝ, q x^3)/(16*κ^5) : ℝ):ℂ) =
      cubicFourierConstant^3 • ∫ ξ, cubicDelta κ q ξ := by
  let D : ℂ := ((3*π/(8*κ^5) : ℝ):ℂ)
  let c := cubicFourierConstant
  have hT := (stage4_fourier_cycle 1 κ hk q).2.2.2.2.2
  have hq := zero_sum_frequency_product q 1
  simp only [← Complex.ofReal_pow,integral_complex_ofReal,pow_one] at hq
  have hs : (∫ ξ, cubicDelta κ q ξ) =
      (∫ ξ : Fin 2 → ℝ,(fourierJ κ ξ:ℂ)*frequencyProduct q ξ) - D*∫ ξ : Fin 2 → ℝ,frequencyProduct q ξ := by
    simp only [cubicDelta,Complex.ofReal_sub,sub_mul,D,integral_sub (integrable_fourierJ_product (d:=2) hk q)
      ((frequencyProduct_integrals (d:=2) q).1.const_mul _), integral_const_mul]
  rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,hT,hq,hs]
  simp only [Complex.real_smul]
  have hscl : c^3*(3*π/(8*κ^5)) = 3*c/(16*κ^5) := by
    rw [pow_succ c 2,show c^2 = (2*π)⁻¹ from cubic_constant_sq]
    field_simp [pi_ne_zero,hk.ne'] <;> ring
  have hsc := congrArg Complex.ofReal hscl
  push_cast at hsc
  change (↑(c^3):ℂ)*_ - (↑(3:ℝ):ℂ)*((c:ℂ)*_)/((16*κ^5:ℝ):ℂ) = (↑(c^3):ℂ)*(_-D*_)
  dsimp only [D]
  push_cast
  rw [mul_sub]
  congr 1
  calc
    _ = (3*(c:ℂ)/(16*(κ:ℂ)^5))*(∫ ξ : Fin 2 → ℝ,frequencyProduct q ξ) := by ring
    _ = _ := by rw [← hsc];ring

end KdV.Stage4
