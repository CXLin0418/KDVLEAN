import KdVLean.NegativeSobolevMultiplier
import KdVLean.AlphaQuadraticExpansion
import Mathlib.MeasureTheory.Integral.Prod

/-! Parameter–frequency interchange for the nonnegative resolvent moments. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- Fixed-profile integral interchange in the Stage 4 convention. -/
theorem stage4_I_multiplier_integral :
    ∀ (n : ℕ) (a K : ℝ), a < 0 → 0 < K → ∀ q : Profile,
      IntegrableOn (fun κ : ℝ => κ^(1+2*a) * I n κ q) (Ioi K) ∧
      Integrable (fun ξ : ℝ => negativeSobolevMultiplier a K ξ *
        (ξ^(2*n)*‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2)) ∧
      (∫ κ : ℝ in Ioi K, κ^(1+2*a) * I n κ q) =
        ∫ ξ : ℝ, negativeSobolevMultiplier a K ξ *
          (ξ^(2*n)*‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2) := by
  intro n a K ha hK q
  let w (ξ : ℝ) := ξ^(2*n)*‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  let f (p : ℝ × ℝ) := negativeSobolevKernel a p.2 p.1 * w p.2
  have h0 (ξ : ℝ) : 0 ≤ w ξ := mul_nonneg ((even_two_mul n).pow_nonneg ξ) (sq_nonneg _)
  have hmeas : Measurable f := by unfold f w negativeSobolevKernel; fun_prop
  have hi : Integrable f ((volume.restrict (Ioi K)).prod volume) :=
    (((integrableOn_Ioi_rpow_of_lt (show 2*a-1 < -1 by linarith) hK).div_const 4).mul_prod
      (stage4_moment_plancherel n q).1).mono_nonneg hmeas.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).mono
        fun p hp => mul_nonneg (negativeSobolevKernel_nonneg a p.2 p.1 (hK.trans hp).le) (h0 _))
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).mono
        fun p hp => mul_le_mul_of_nonneg_right (negativeSobolevKernel_le_power a p.2 p.1 (hK.trans hp)) (h0 _))
  have hfreq (κ : ℝ) : (∫ ξ : ℝ, f (κ,ξ)) = κ^(1+2*a) * I n κ q := by
    simp only [f, w, negativeSobolevKernel, I, div_mul_eq_mul_div, mul_div_assoc, integral_const_mul]
  have hparam (ξ : ℝ) : (∫ κ : ℝ in Ioi K, f (κ,ξ)) = negativeSobolevMultiplier a K ξ * w ξ := by
    simp only [f, integral_mul_const, negativeSobolevMultiplier]
  exact ⟨by simpa only [IntegrableOn, hfreq] using hi.integral_prod_left,
    by simpa only [hparam] using hi.integral_prod_right,
    by simpa only [hfreq,hparam] using integral_integral_swap (f := fun κ ξ : ℝ => f (κ,ξ)) hi⟩

end KdV
