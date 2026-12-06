import KdVLean.Stage4.CubicMomentChambers

noncomputable section
open KdV MeasureTheory Set Filter Real
namespace KdV.Stage4

def cubicMoment (i j : ℕ) : ℝ :=
  ∫ v : Fin 2 → ℝ, Real.exp (-L v) * (v 0)^i * (v 1)^j

private def weight (w : Plane) := exp (-(|w.1|+|w.1-w.2|+|w.2|))
private def gapMon (i j : ℕ) (w : Plane) := exp (-(2*(w.1+w.2)))*w.1^i*w.2^j

private theorem integrable_gapMon (i j : ℕ) : IntegrableOn (gapMon i j) positiveGaps := by
  have h := (KdV.stage4_laplace_abs_integrable (c:=(2:ℝ)) (by norm_num) i).mul_prod
    (KdV.stage4_laplace_abs_integrable (c:=(2:ℝ)) (by norm_num) j)
  apply (h.integrableOn (s:=positiveGaps)).congr_fun _ (measurableSet_Ioi.prod measurableSet_Ioi)
  intro w hw
  obtain ⟨h₁,h₂⟩ : 0<w.1 ∧ 0<w.2 := hw
  simp only [gapMon,abs_of_pos h₁,abs_of_pos h₂,mul_add,neg_add_rev,exp_add]
  ring

private theorem gapPolynomial (a b c : ℝ) :
    gapIntegral (fun w => exp (-(2*(w.1+w.2)))*(a*w.1^2+b*w.1*w.2+c*w.2^2)) =
      a/8+b/16+c/8 := by
  have he : (fun w : Plane => exp (-(2*(w.1+w.2)))*(a*w.1^2+b*w.1*w.2+c*w.2^2)) =
      fun w => a*gapMon 2 0 w + b*gapMon 1 1 w + c*gapMon 0 2 w := by
    funext w; simp [gapMon]; ring
  have hA := (integrable_gapMon 2 0).const_mul a
  have hB := (integrable_gapMon 1 1).const_mul b
  have hC := (integrable_gapMon 0 2).const_mul c
  rw [he,gapIntegral, integral_add (f:=fun w => a*gapMon 2 0 w+b*gapMon 1 1 w) (hA.add hB) hC,
    integral_add hA hB,integral_const_mul, integral_const_mul,integral_const_mul]
  have h20 := gap_monomial 2 0
  have h11 := gap_monomial 1 1
  have h02 := gap_monomial 0 2
  change gapIntegral (gapMon 2 0) = _ at h20
  change gapIntegral (gapMon 1 1) = _ at h11
  change gapIntegral (gapMon 0 2) = _ at h02
  change a*gapIntegral (gapMon 2 0)+b*gapIntegral (gapMon 1 1)+c*gapIntegral (gapMon 0 2) = _
  rw [h20,h11,h02]
  norm_num; ring

private theorem length_pair (w : Plane) : L (MeasurableEquiv.finTwoArrow.symm w : Fin 2 → ℝ) =
    |w.1|+|w.1-w.2|+|w.2| := by
  change L ![w.1,w.2] = _
  simp [L,vertex,Finset.sum_range_succ, abs_sub_comm]

private theorem moment_plane (i j : ℕ) : cubicMoment i j = ∫ w : Plane, weight w*w.1^i*w.2^j := by
  let e := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ Plane)
  rw [cubicMoment, ← (volume_preserving_finTwoArrow ℝ).symm.integral_comp']
  simp only [length_pair]
  rfl

private theorem moment_plane_int (i j : ℕ) : Integrable (fun w : Plane => weight w*w.1^i*w.2^j) := by
  have hi := ((stage4_cycle_moments 2 2 (by decide)).2.2.2.2 ![i,j]).1
  have h := (volume_preserving_finTwoArrow ℝ).symm.integrable_comp_of_integrable hi
  convert h using 1
  funext w
  simp only [Function.comp_def, length_pair, Fin.prod_univ_two, weight]
  change _ = _ * (w.1^i*w.2^j)
  ring

private theorem gapChart (f : Plane → ℝ) (a b c : ℝ)
    (hf : ∀ u v : ℝ, 0<u → 0<v → f (u,v) = exp (-(2*(u+v)))*(a*u^2+b*u*v+c*v^2)) :
    gapIntegral f = a/8+b/16+c/8 := by
  rw [← gapPolynomial]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) (fun w hw => hf w.1 w.2 hw.1 hw.2)

private theorem weight_gap_forms (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    weight (u,u+v) = exp (-(2*(u+v))) ∧ weight (u+v,u) = exp (-(2*(u+v))) ∧
    weight (-u,v) = exp (-(2*(u+v))) := by
  have h := add_pos hu hv
  simp only [weight,abs_of_pos hu,abs_of_pos hv,abs_of_pos h,add_sub_cancel_left,
    sub_add_cancel_left, sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,
    show -u-v = -(u+v) by ring]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

private theorem weight_neg (w : Plane) : weight (-w) = weight w := by
  simp only [weight,Prod.fst_neg,Prod.snd_neg,abs_neg,neg_sub_neg,abs_sub_comm]

theorem cubic_second_moments :
    cubicMoment 2 0 = 5/4 ∧ cubicMoment 0 2 = 5/4 ∧ cubicMoment 1 1 = 5/8 := by
  constructor
  · rw [moment_plane, six_gap_integral (moment_plane_int 2 0) (fun z => by simp [weight_neg])]
    rw [gapChart _ 1 0 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).1]; ring),
      gapChart _ 1 2 1 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.1]; ring),
      gapChart _ 1 0 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.2]; ring)]
    norm_num
  constructor
  · rw [moment_plane, six_gap_integral (moment_plane_int 0 2) (fun z => by simp [weight_neg])]
    rw [gapChart _ 1 2 1 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).1]; ring),
      gapChart _ 1 0 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.1]; ring),
      gapChart _ 0 0 1 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.2]; ring)]
    norm_num
  · rw [moment_plane, six_gap_integral (moment_plane_int 1 1) (fun z => by simp [weight_neg])]
    rw [gapChart _ 1 1 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).1]; ring),
      gapChart _ 1 1 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.1]; ring),
      gapChart _ 0 (-1) 0 (fun u v hu hv => by rw [(weight_gap_forms u v hu hv).2.2]; ring)]
    norm_num

end KdV.Stage4
