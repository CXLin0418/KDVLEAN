import KdVLean.NegativeSobolevMultiplier

/-! Fractional detectors in the source angular-frequency convention. -/
noncomputable section
open MeasureTheory Set

namespace KdV

/-- Evaluate the lower power integral after scaling the interval [1,2] by t. -/
private theorem detector_band_integral (a t : ℝ) (ha : -1 < a) (ht : 0 < t) :
    (∫ κ in t..(2*t), κ^(1+2*a)/(17*t^2)) =
      ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a)) * t^(2*a) := by
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < 1+2*a)),
    show 1+2*a+1 = 2+2*a by ring, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ht.le,
    Real.rpow_add ht 2 (2*a), Real.rpow_two]
  have h : 2+2*a ≠ 0 := by linarith
  field_simp

private theorem detector_band_lower (a K ξ : ℝ) (ha : -1 < a) (ha0 : a < 0)
    (hK : 0 < K) (hξ : K ≤ |ξ|) :
    ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a)) * |ξ|^(2*a) ≤ negativeSobolevMultiplier a K ξ := by
  let t := |ξ|
  have ht : 0 < t := hK.trans_le hξ
  have hband : t ≤ 2*t := by linarith
  have hsubset : Ioc t (2*t) ⊆ Ioi K := fun _ hx => hξ.trans_lt hx.1
  have hi := integrableOn_negativeSobolevKernel a K ξ ha0 hK
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hband).mpr (hi.mono_set hsubset)
  have hp := (intervalIntegral.intervalIntegrable_rpow'
    (a := t) (b := 2*t) (by linarith : -1 < 1+2*a)).div_const (17*t^2)
  have hpoint (κ : ℝ) (hκ : κ ∈ Icc t (2*t)) :
      κ^(1+2*a)/(17*t^2) ≤ negativeSobolevKernel a ξ κ := by
    have hk : 0 < κ := ht.trans_le hκ.1
    have hs := (sq_le_sq₀ hk.le (by positivity : 0 ≤ 2*t)).mpr hκ.2
    have ht2 : t^2 = ξ^2 := sq_abs ξ
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hk.le _) (by positivity)
      (by nlinarith)
  calc
    _ = ∫ κ in t..(2*t), κ^(1+2*a)/(17*t^2) := (detector_band_integral a t ha ht).symm
    _ ≤ ∫ κ in t..(2*t), negativeSobolevKernel a ξ κ :=
      intervalIntegral.integral_mono_on hband hp hi' hpoint
    _ ≤ negativeSobolevMultiplier a K ξ := by
      rw [intervalIntegral.integral_of_le hband]
      exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono
        (fun κ hκ => negativeSobolevKernel_nonneg a ξ κ (hK.trans hκ).le)) (ae_of_all _ fun _ hx => hsubset hx)

private theorem detector_combine (ξ s : ℝ) (n : ℕ) (hξ : ξ ≠ 0) :
    ξ^(2*n) * |ξ|^(2*(s-n)) = (ξ^2)^s := by
  have ht := abs_pos.mpr hξ
  rw [← pow_abs_two_mul ξ, ← Real.rpow_natCast, ← Real.rpow_add ht]
  push_cast
  rw [show 2*(n:ℝ) + 2*(s-n) = 2*s by ring, Real.rpow_mul ht.le, Real.rpow_two, sq_abs]

private theorem detector_scale_comparison (a K ξ : ℝ) (ha : -1 < a) (ha0 : a < 0)
    (hK : 0 < K) :
    negativeSobolevLower a * (ξ^2+4*K^2)^a ≤ negativeSobolevMultiplier a K ξ ∧
    negativeSobolevMultiplier a K ξ ≤ (5:ℝ)^(-a)*negativeSobolevUpper a*(ξ^2+4*K^2)^a := by
  have h4 : 0 < ξ^2+4*K^2 := by positivity
  have h1 : 0 < ξ^2+K^2 := by positivity
  have hlow := Real.rpow_le_rpow_of_nonpos h1 (show ξ^2+K^2 ≤ ξ^2+4*K^2 by nlinarith [sq_nonneg K]) ha0.le
  have hhigh := Real.rpow_le_rpow_of_nonpos (div_pos h4 (by norm_num : (0:ℝ)<5))
    (show (ξ^2+4*K^2)/5 ≤ ξ^2+K^2 by nlinarith [sq_nonneg ξ,sq_nonneg K]) ha0.le
  rw [Real.div_rpow h4.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : 0 ≤ (5:ℝ))] at hhigh
  refine ⟨(mul_le_mul_of_nonneg_left hlow (negativeSobolevLower_pos a ha0).le).trans
    (negativeSobolevMultiplier_lower a K ξ ha0 hK), ?_⟩
  calc
    _ ≤ _ := negativeSobolevMultiplier_upper a K ξ ha ha0 hK
    _ ≤ _ := (mul_le_mul_of_nonneg_left hhigh (negativeSobolevUpper_pos a ha ha0).le).trans_eq (by ring)


/-- Fractional spectral detector, including exact constants, integrability and the low cutoff. -/
theorem stage4_fractional_detect :
  ∀ (n : ℕ), 1 ≤ n → ∀ s : ℝ, (n : ℝ) - 1 < s → s < n →
    let a := s - n
    let c := ((2:ℝ)^(2+2*a) - 1)/(17*(2+2*a))
    let C := negativeSobolevUpper a
    0 < c ∧ 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ ξ : ℝ,
      IntegrableOn (negativeSobolevKernel a ξ) (Ioi K) ∧
      negativeSobolevLower a * (ξ^2 + 4*K^2)^a ≤ negativeSobolevMultiplier a K ξ ∧
      negativeSobolevMultiplier a K ξ ≤ (5:ℝ)^(-a) * C * (ξ^2 + 4*K^2)^a ∧
      (K ≤ |ξ| → c / (5:ℝ)^s * (ξ^2 + 4)^s ≤ ξ^(2*n) * negativeSobolevMultiplier a K ξ) ∧
      ξ^(2*n) * negativeSobolevMultiplier a K ξ ≤ C * (ξ^2 + 4)^s ∧
      ∀ R : ℝ, 0 ≤ R → |ξ| ≤ R →
        ξ^(2*n) * negativeSobolevMultiplier a K ξ ≤ R^(2*n) / (8*(n-s)) * K^(-2*(n-s)) := by
  intro n hn s hsn hns
  let a : ℝ := s - n
  let c : ℝ := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let C := negativeSobolevUpper a
  have ha1 : -1 < a := by dsimp [a]; linarith
  have ha0 : a < 0 := sub_neg.mpr hns
  have hs : 0 ≤ s := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : 0 < c := div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith)))
    (by dsimp [a] at *; nlinarith)
  have hC := negativeSobolevUpper_pos a ha1 ha0
  refine ⟨hc, hC, ?_⟩
  intro K hK ξ
  have hKpos : 0 < K := by linarith
  have hξpow : 0 ≤ ξ^(2*n) := (even_two_mul n).pow_nonneg ξ
  have hi := integrableOn_negativeSobolevKernel a K ξ ha0 hKpos
  have hnon : 0 ≤ negativeSobolevMultiplier a K ξ :=
    setIntegral_nonneg measurableSet_Ioi (fun κ hκ => negativeSobolevKernel_nonneg a ξ κ (hKpos.trans hκ).le)
  obtain ⟨hl,hu⟩ := detector_scale_comparison a K ξ ha1 ha0 hKpos
  refine ⟨hi, hl, hu, ?_, ?_, ?_⟩
  · intro hx
    have hpos : 0 < |ξ| := hKpos.trans_le hx
    have hξ : ξ ≠ 0 := abs_pos.mp hpos
    have h1 : (1:ℝ) ≤ ξ^2 := by
      simpa only [one_pow, sq_abs] using (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg ξ)).mpr (hK.trans hx)
    have hw := Real.rpow_le_rpow (by positivity : 0 ≤ ξ^2+4)
      (show ξ^2+4 ≤ 5*ξ^2 by linarith) hs
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (sq_nonneg ξ)] at hw
    have hfive : 0 < (5:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
    calc
      _ ≤ c / (5:ℝ)^s * ((5:ℝ)^s * (ξ^2)^s) :=
        mul_le_mul_of_nonneg_left hw (div_nonneg hc.le hfive.le)
      _ = ξ^(2*n) * (c * |ξ|^(2*a)) := by
        rw [← detector_combine ξ s n hξ]
        dsimp [a]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (detector_band_lower a K ξ ha1 ha0 hKpos hx) hξpow
  · by_cases hξ : ξ = 0
    · subst ξ
      have h2n : 2*n ≠ 0 := by omega
      simp only [zero_pow h2n, zero_mul]
      exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
    have h0 : 0 < ξ^2 := sq_pos_of_ne_zero hξ
    have hscaled := Real.rpow_le_rpow_of_nonpos h0
      (show ξ^2 ≤ ξ^2+K^2 by nlinarith [sq_nonneg K]) ha0.le
    have hp : (ξ^2)^a = |ξ|^(2*a) := by rw [Real.rpow_mul (abs_nonneg ξ), Real.rpow_two, sq_abs]
    have hj := (negativeSobolevMultiplier_upper a K ξ ha1 ha0 hKpos).trans
      (mul_le_mul_of_nonneg_left hscaled hC.le)
    rw [hp] at hj
    calc
      _ ≤ ξ^(2*n) * (C*|ξ|^(2*a)) := mul_le_mul_of_nonneg_left hj hξpow
      _ = C * (ξ^2)^s := by rw [mul_left_comm, detector_combine ξ s n hξ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le (by linarith) hs) hC.le
  · intro R hR hξ
    have hpow : ξ^(2*n) ≤ R^(2*n) := by
      simpa only [pow_abs_two_mul] using pow_le_pow_left₀ (abs_nonneg ξ) hξ (2*n)
    calc
      _ ≤ R^(2*n)*(K^(2*a)/(-8*a)) := mul_le_mul hpow
        (negativeSobolevMultiplier_le_power a K ξ ha0 hKpos) hnon (pow_nonneg hR _)
      _ = _ := by
        rw [show -8*a = 8*((n:ℝ)-s) by dsimp [a]; ring,
          show 2*a = -2*((n:ℝ)-s) by dsimp [a]; ring]
        ring

end KdV
