import KdVLean.Stage4.QuarticSymbolLimit
import KdVLean.Stage4.ZeroSumFourierProduct
import KdVLean.Stage4.CycleTaylor

noncomputable section
open MeasureTheory Set Filter Finset KdV.Stage4
open scoped Topology
namespace KdV

private def scaledQuarticTrace (q : Profile) (κ : ℝ) : ℝ :=
  if h : 0<κ then κ^7*T κ h q 4 q else 0

private theorem quartic_trace_value_limit (q : Profile) :
    Tendsto (scaledQuarticTrace q) atTop (𝓝 (C 4 0 q)) := by
  let D := (∫ x : ℝ, |q x|) * (cycleDerivativeBound q 2)^3 * moment 4 2 / 32
  have he : ∀ᶠ κ : ℝ in atTop, ‖scaledQuarticTrace q κ - C 4 0 q‖ ≤ D/κ^2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hκ
    have h := (stage4_cycle_value_taylor.2.2.1 2 0 q κ hκ).2.2.2.2
    norm_num at h
    rw [scaledQuarticTrace, dif_pos hκ, Real.norm_eq_abs]
    calc
      _ = |κ^7*(T κ hκ q 4 q - C 4 0 q/κ^7)| := by congr 1; field_simp
      _ = κ^7 * |T κ hκ q 4 q - C 4 0 q/κ^7| := by rw [abs_mul, abs_of_pos (pow_pos hκ 7)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by unfold D; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun κ => norm_nonneg _) he
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))

theorem stage4_C_four_zero (q : Profile) :
    C 4 0 q = (5:ℝ)/32 * ∫ x : ℝ, q x^4 := by
  let c := (Real.sqrt (2*Real.pi))⁻¹
  let f := frequencyProduct (d:=3) q
  have hi := (frequencyProduct_integrals (d:=3) q).1
  have hsym := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop (α:=ℝ))
    (F:=fun κ (ξ : Fin 3 → ℝ) => ((κ^7*fourierJ κ ξ : ℝ):ℂ)*f ξ)
    (f:=fun ξ => ((5*Real.pi/16:ℝ):ℂ)*f ξ) (fun ξ => Real.pi * ‖f ξ‖)
    ((eventually_gt_atTop (0:ℝ)).mono fun κ hκ => by
      have h := (integrable_fourierJ_product (d:=3) hκ q).const_mul ((κ^7:ℝ):ℂ)
      simpa only [Complex.ofReal_mul,mul_assoc,f] using h.aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun κ hκ => ae_of_all _ fun ξ => by
      have h := fourierJ_bounds (n:=2) hκ ξ
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (pow_pos hκ _) h.2.1)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : fourierJ κ ξ ≤ Real.pi/κ^7 := h.2.2
      linarith [(le_div_iff₀ (pow_pos hκ 7)).mp hb])
    (hi.norm.const_mul Real.pi)
    (ae_of_all _ fun ξ => ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (quartic_symbol_tendsto ξ)).mul_const (f ξ)))
  let a : ℂ := ((c^4:ℝ):ℂ)
  have h := hsym.const_mul a
  have hc : Tendsto (fun κ : ℝ => (scaledQuarticTrace q κ : ℂ)) atTop
      (𝓝 (a * ∫ ξ : Fin 3 → ℝ, ((5*Real.pi/16:ℝ):ℂ)*f ξ)) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hκ
    simp only [scaledQuarticTrace, dif_pos hκ, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    rw [(stage4_fourier_cycle 2 κ hκ q).2.2.2.2.2]
    simp only [a,c,f,Complex.real_smul]
    ring
  have hx := tendsto_nhds_unique
    ((Complex.continuous_ofReal.tendsto _).comp (quartic_trace_value_limit q)) hc
  have hq := zero_sum_frequency_product q 2
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at hq
  apply Complex.ofReal_injective
  rw [hx,Complex.ofReal_mul,hq,integral_const_mul]
  simp only [a,Complex.real_smul,← mul_assoc]
  congr 1
  norm_cast
  change c^4 * (5*Real.pi/16) = (5/32:ℝ)*c^2
  have hc2 : c^2 = (2*Real.pi)⁻¹ := by
    rw [show c^2 = ((Real.sqrt (2*Real.pi))^2)⁻¹ from inv_pow .., Real.sq_sqrt (by positivity)]
  rw [show c^4 = (c^2)^2 by ring,hc2]
  field_simp
  ring

end KdV
