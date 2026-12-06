import KdVLean.Stage4.CubicFrequencyPlane

noncomputable section
open MeasureTheory Set Real
namespace KdV.Stage4

theorem cubic_fourier_L1_bound (q : Profile) :
    (∫ x : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) x‖) ≤ sqrt (π/2)*norm4 1 q := by
  let h := angularFourierSchwartz (schwartzComplexify q)
  let w := fun ξ : ℝ => Real.sqrt (ξ^2 + (2:ℝ)^2)
  let u := fun ξ : ℝ => (w ξ)⁻¹
  let v := fun ξ : ℝ => w ξ * ‖h ξ‖
  have hw (ξ : ℝ) : 0 < w ξ := Real.sqrt_pos.2 (by positivity)
  have hu (ξ : ℝ) : (u ξ)^2 = (ξ^2 + (2:ℝ)^2)⁻¹ := by
    simp [u, w, inv_pow, Real.sq_sqrt (show 0 ≤ ξ^2 + (2:ℝ)^2 by positivity)]
  have hv (ξ : ℝ) : (v ξ)^2 = shiftedSobolevDensity 1 2 q ξ := by
    simp [v,w,h,mul_pow,Real.sq_sqrt (show 0 ≤ ξ^2 + (2:ℝ)^2 by positivity),shiftedSobolevDensity]
  have hucont : Continuous u := (by fun_prop : Continuous w).inv₀ (fun ξ => (hw ξ).ne')
  have hu2 : MemLp u 2 volume := by
    apply (memLp_two_iff_integrable_sq hucont.aestronglyMeasurable).2
    simpa only [hu] using (integrable_resolvent_weight (κ := 2) (by norm_num))
  have hv2 : MemLp v 2 volume := by
    apply (memLp_two_iff_integrable_sq (by fun_prop : Continuous v).aestronglyMeasurable).2
    simpa only [hv,Nat.cast_one] using (WeightConversion.integrable 1 q)
  have hp (ξ : ℝ) : u ξ * v ξ = ‖h ξ‖ := by simp [u,v,(hw ξ).ne']
  have hc := cubic_cauchy_schwarz (u := u) (v := v) (fun ξ => (inv_pos.2 (hw ξ)).le) (fun ξ => mul_nonneg (hw ξ).le (norm_nonneg (h ξ))) hu2 hv2
  simp_rw [hp,hu,hv] at hc
  rw [integral_resolvent_weight 2 (by norm_num)] at hc
  exact hc

def cubicSquares (ξ : Fin 2 → ℝ) := (ξ 0)^2+(ξ 1)^2+(ξ 0+ξ 1)^2

theorem cubic_frequency_bound (q : Profile) :
    Integrable (fun ξ : Fin 2 → ℝ => cubicSquares ξ * ‖frequencyProduct q ξ‖) ∧
    (∫ ξ : Fin 2 → ℝ, cubicSquares ξ * ‖frequencyProduct q ξ‖) ≤
      6*sqrt (π/2)*norm4 1 q*Q 1 q := by
  let f := angularFourierSchwartz (schwartzComplexify q)
  let h (x : ℝ) := ‖f x‖
  let g (x : ℝ) := |x| * h x
  have hi : Integrable h := (f.integrable (μ:=volume)).norm
  have hc : Continuous h := f.continuous.norm
  have gc : Continuous g := continuous_abs.mul hc
  have hs (x : ℝ) : g x^2 = x^2*‖f x‖^2 := by simp [g,h,mul_pow,sq_abs]
  have hm := stage4_moment_plancherel 1 q
  have h2 : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq gc.aestronglyMeasurable).2
    simpa only [hs,Nat.mul_one] using hm.1
  have hQ : (∫ x,g x^2) = Q 1 q := by simp_rw [hs];exact hm.2.symm
  have hn (x : ℝ) : 0≤h x := norm_nonneg _
  have gn (x : ℝ) : 0≤g x := mul_nonneg (abs_nonneg _) (hn x)
  obtain ⟨htri,hpair⟩ := tri_pair_bound hc gc hn gn hi h2
  have htri2 := (tri_integrable_swap12 h g g).mp htri
  have htri3 := (tri_integrable_swap23 g h g).mp htri2
  let U (z : ℝ×ℝ) := 2*(tri h g g z + tri g h g z + tri g g h z)
  have hU : Integrable U := ((htri.add htri2).add htri3).const_mul 2
  let W (ξ : Fin 2 → ℝ) := cubicSquares ξ * ‖frequencyProduct q ξ‖
  let E : (ℝ×ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have he : MeasurePreserving E := (volume_preserving_finTwoArrow ℝ).symm
  have hWpos (ξ : Fin 2 → ℝ) : 0≤W ξ := mul_nonneg (by unfold cubicSquares; positivity) (norm_nonneg _)
  have hpoint (z : ℝ×ℝ) : W (E z) ≤ U z := by
    obtain ⟨x,y⟩ := z
    have hxy : x^2+y^2+(x+y)^2 ≤ 2*(|y| * |-(x+y)| + |x| * |-(x+y)| + |x| * |y|) := by
      rw [← abs_mul,← abs_mul,← abs_mul]
      nlinarith [neg_le_abs (y * -(x+y)),neg_le_abs (x * -(x+y)),neg_le_abs (x*y)]
    calc
      W (E (x,y)) = (x^2+y^2+(x+y)^2)*(h x*h y*h (-(x+y))) := by
        simp [W,E,cubicSquares,frequencyProduct,Fin.prod_univ_two,Fin.sum_univ_two, norm_mul,h,f]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hxy (mul_nonneg (mul_nonneg (hn x) (hn y)) (hn (-(x+y))))
        convert hh using 1 <;> unfold U tri g <;> dsimp <;> ring
  have hWC : Continuous W := (show Continuous (cubicSquares) by unfold cubicSquares;fun_prop).mul (continuous_frequencyProduct q).norm
  have hWE := hU.mono_nonneg (hWC.aestronglyMeasurable.comp_measurePreserving he)
    (ae_of_all _ fun z => hWpos (E z)) (ae_of_all _ hpoint)
  have hW : Integrable W := (he.integrable_comp_emb E.measurableEmbedding).mp hWE
  have hu : (∫ z,U z) = 6*∫ z,tri h g g z := by
    rw [show (∫ z,U z) = 2*((∫ z,tri h g g z)+(∫ z,tri g h g z)+(∫ z,tri g g h z)) by
      unfold U; rw [integral_const_mul,integral_add (f:=fun z => tri h g g z+tri g h g z) (htri.add htri2) htri3,integral_add htri htri2],
      ← tri_swap23 g h g,← tri_swap12 h g g];ring
  refine ⟨hW,?_⟩
  calc
    _ = ∫ z, W (E z) := (he.integral_comp' W).symm
    _ ≤ ∫ z, U z := integral_mono hWE hU hpoint
    _ = 6*∫ z,tri h g g z := hu
    _ ≤ 6*((∫ x,h x)*∫ x,g x^2) := by gcongr
    _ ≤ _ := by
      rw [hQ]
      have hq : 0≤Q 1 q := integral_nonneg fun _ => sq_nonneg _
      have hh := mul_le_mul_of_nonneg_right (cubic_fourier_L1_bound q) hq
      calc
        _ ≤ 6*((sqrt (π/2)*norm4 1 q)*Q 1 q) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = _ := by ring

end KdV.Stage4
