import KdVLean.Stage4.MomentMultiplierIntegral
import KdVLean.HigherSobolevSpectralIntegral
import KdVLean.Stage4.WeightConversion

/-! Fixed-profile integrated fractional detectors and the initial-frequency split. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- Fractional detection and the initial split hold for each fixed real Schwartz profile.
The initial splitting frequency R is independent of the integration cutoff K. -/
theorem stage4_integrated_detectors :
  ∀ (n : ℕ), 1 ≤ n → ∀ s : ℝ, (n : ℝ) - 1 < s → s < n →
    ∀ K : ℝ, 1 ≤ K → ∀ q : Profile,
      let a := s - n
      let c := ((2:ℝ)^(2+2*a) - 1)/(17*(2+2*a))
      let C := negativeSobolevUpper a
      let E := ∫ κ : ℝ in Ioi K, κ^(1+2*a) * I n κ q
      c/(5:ℝ)^s * tail4 s K q ≤ E ∧
      E ≤ C * norm4 s q ^ 2 ∧
      ∀ R : ℝ, 0 ≤ R → E ≤
        R^(2*n)/(8*(n-s)) * K^(-2*(n-s)) * (∫ x : ℝ, q x ^ 2) + C * tail4 s R q := by
  intro n hn s hlow hhigh K hK q
  let a : ℝ := s-n
  let c : ℝ := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let C := negativeSobolevUpper a
  let v (ξ : ℝ) := ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  let d (ξ : ℝ) := negativeSobolevMultiplier a K ξ * (ξ^(2*n)*v ξ)
  let h := shiftedSobolevDensity s 2 q
  let high (R : ℝ) := {ξ : ℝ | R < |ξ|}
  have hm (R : ℝ) : MeasurableSet (high R) := by dsimp [high]; measurability
  have hk : 0 < K := zero_lt_one.trans_le hK
  have ha : a < 0 := sub_neg.mpr hhigh
  obtain ⟨_, hC, hb⟩ := stage4_fractional_detect n hn s hlow hhigh
  obtain ⟨_, hd, hE⟩ := stage4_I_multiplier_integral n a K ha hk q
  have h0 (ξ : ℝ) : 0 ≤ d ξ :=
    mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun κ hκ =>
      negativeSobolevKernel_nonneg a ξ κ (hk.trans hκ).le)
      (mul_nonneg ((even_two_mul n).pow_nonneg ξ) (sq_nonneg _))
  have hh : Integrable h := WeightConversion.integrable s q
  have hv : Integrable v := integrable_sq_fourier_real q
  have hexp (ξ : ℝ) : h ξ = (ξ^2+4)^s * v ξ := by
    simp only [h,shiftedSobolevDensity,show (2:ℝ)^2 = 4 by norm_num,v]
  have hglobal (ξ : ℝ) : d ξ ≤ C * h ξ := by
    have hup := (hb K hK ξ).2.2.2.2.1
    rw [hexp]
    simpa only [d, ← mul_assoc, mul_comm (negativeSobolevMultiplier a K ξ)] using
      mul_le_mul_of_nonneg_right hup (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)
  have htop (ξ : ℝ) (hx : ξ ∈ high K) : (c/(5:ℝ)^s) * h ξ ≤ d ξ := by
    have hlo := (hb K hK ξ).2.2.2.1 (le_of_lt hx)
    rw [hexp]
    simpa only [d, ← mul_assoc, mul_comm (negativeSobolevMultiplier a K ξ)] using
      mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)
  change c/(5:ℝ)^s * tail4 s K q ≤ _ ∧ _ ≤ C * norm4 s q ^ 2 ∧ _
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∫ ξ in high K, c/(5:ℝ)^s * h ξ := (integral_const_mul _ _).symm
      _ ≤ ∫ ξ in high K, d ξ :=
        setIntegral_mono_on (hh.const_mul _).integrableOn hd.integrableOn (hm K) htop
      _ ≤ ∫ ξ, d ξ := setIntegral_le_integral hd (ae_of_all _ h0)
  · calc
      (∫ ξ, d ξ) ≤ ∫ ξ, C * h ξ := integral_mono hd (hh.const_mul _) hglobal
      _ = C * norm4 s q ^ 2 := by
        rw [integral_const_mul]
        change C * shiftedSobolevIntegral s 2 q = C * (Real.sqrt (shiftedSobolevIntegral s 2 q))^2
        rw [Real.sq_sqrt (shiftedSobolevIntegral_nonneg s 2 q)]
  · intro R hR
    let L := R^(2*n)/(8*(n-s)) * K^(-2*(n-s))
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hlo (ξ : ℝ) (hx : ξ ∈ (high R)ᶜ) : d ξ ≤ L * v ξ := by
      have hl := (hb K hK ξ).2.2.2.2.2 R hR (le_of_not_gt hx)
      simpa only [d, ← mul_assoc, mul_comm (negativeSobolevMultiplier a K ξ)] using
        mul_le_mul_of_nonneg_right hl (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)
    have ht := setIntegral_mono_on hd.integrableOn (hh.const_mul C).integrableOn (hm R)
      (fun ξ _ => hglobal ξ)
    have hl := setIntegral_mono_on hd.integrableOn (hv.const_mul L).integrableOn (hm R).compl hlo
    have hl' := hl.trans (setIntegral_le_integral (hv.const_mul L)
      (ae_of_all _ fun ξ => mul_nonneg hL (sq_nonneg _)))
    calc
      (∫ ξ, d ξ) = (∫ ξ in high R, d ξ) + ∫ ξ in (high R)ᶜ, d ξ :=
        (integral_add_compl (hm R) hd).symm
      _ ≤ (∫ ξ in high R, C * h ξ) + ∫ ξ, L * v ξ := add_le_add ht hl'
      _ = _ := by
        rw [integral_const_mul, integral_const_mul, show (∫ ξ, v ξ) = _ from integral_sq_fourier_real q]
        exact add_comm _ _

end KdV
