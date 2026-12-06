import KdVLean.Stage4.WeightConversion
noncomputable section
open Set MeasureTheory
namespace KdV
open Stage4

/-- The fixed-cutoff estimate at the end of the time-continuity argument. -/
theorem stage4_difference_split :
    ∀ (s K : ℝ), 0 ≤ s → 1 ≤ K → ∀ q p : Profile,
      norm4 s (q-p)^2 ≤ (K^2+4)^(s+1) * norm4 (-1) (q-p)^2 +
        2*(tail4 s K q + tail4 s K p) := by
  intro s K hs hK q p
  let high := {ξ : ℝ | K < |ξ|}
  have hm : MeasurableSet high := measurableSet_fourierTail K
  let f := shiftedSobolevDensity s 2 (q-p)
  let g := shiftedSobolevDensity (-1) 2 (q-p)
  let w := (K^2+4)^(s+1)
  have hf : Integrable f := WeightConversion.integrable _ _
  have hg : Integrable g := WeightConversion.integrable _ _
  have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have low : (∫ ξ in highᶜ, f ξ) ≤ w * ∫ ξ, g ξ := by
    calc
      _ ≤ ∫ ξ in highᶜ, w*g ξ := by
        apply setIntegral_mono_on hf.integrableOn ((hg.const_mul w).integrableOn) hm.compl
        intro ξ hξ
        have ha : |ξ| ≤ K := le_of_not_gt hξ
        have hb : ξ^2 ≤ K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) ha 2
        have hc : 0 < ξ^2+(2:ℝ)^2 := by positivity
        have hd := Real.rpow_le_rpow hc.le (show ξ^2+(2:ℝ)^2 ≤ K^2+4 by linarith)
          (show 0 ≤ s+1 by linarith)
        have he : (ξ^2+(2:ℝ)^2)^s ≤ w*(ξ^2+(2:ℝ)^2)^(-1:ℝ) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hc]
          simpa only [Real.rpow_add_one hc.ne'] using hd
        simpa only [f,g,shiftedSobolevDensity,mul_assoc] using
          mul_le_mul_of_nonneg_right he (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify (q-p)) ξ‖)
      _ = w*(∫ ξ in highᶜ, g ξ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hg (ae_of_all _ (shiftedSobolevDensity_nonneg _ _ _))) hw
  have ht : (∫ ξ in high, f ξ) ≤ 2*(tail4 s K q + tail4 s K p) := by
    let u := shiftedSobolevDensity s 2 q
    let v := shiftedSobolevDensity s 2 p
    have hu : Integrable u := WeightConversion.integrable _ _
    have hv : Integrable v := WeightConversion.integrable _ _
    calc
      _ ≤ ∫ ξ in high, 2*(u ξ + v ξ) := by
        apply setIntegral_mono_on hf.integrableOn (((hu.add hv).const_mul 2).integrableOn) hm
        intro ξ _
        let a := angularFourierSchwartz (schwartzComplexify q) ξ
        let b := angularFourierSchwartz (schwartzComplexify p) ξ
        have hn := norm_sub_le a b
        have hsq : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
          nlinarith [sq_le_sq₀ (norm_nonneg (a-b)) (add_nonneg (norm_nonneg a) (norm_nonneg b)) |>.2 hn,
            sq_nonneg (‖a‖-‖b‖)]
        have ha := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg
          (show 0 ≤ ξ^2+(2:ℝ)^2 by positivity) s)
        simpa only [f,u,v,Pi.add_apply,shiftedSobolevDensity,map_sub,sub_apply,a,b,mul_add,mul_left_comm] using ha
      _ = _ := by rw [integral_const_mul, integral_add hu.integrableOn hv.integrableOn]; rfl
  simp only [norm4,Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
  change (∫ ξ, f ξ) ≤ _
  rw [← integral_add_compl hm hf]
  exact (add_le_add ht low).trans_eq (add_comm _ _)

end KdV
