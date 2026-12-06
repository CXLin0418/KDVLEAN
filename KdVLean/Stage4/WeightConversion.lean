import KdVLean.Stage4.SourceNotation

/-! Comparison of the two Sobolev weights for every real exponent and cutoff. -/
noncomputable section
open KdV MeasureTheory Set

namespace KdV.Stage4.WeightConversion

theorem weight (s ξ : ℝ) :
    min 1 ((4:ℝ)^s) * (1 + ξ^2)^s ≤ (ξ^2 + 4)^s ∧
    (ξ^2 + 4)^s ≤ max 1 ((4:ℝ)^s) * (1 + ξ^2)^s := by
  have hpos : 0 < 1 + ξ^2 := by positivity
  have hbase : 1 + ξ^2 ≤ ξ^2 + 4 := by linarith
  have hfour : ξ^2 + 4 ≤ 4 * (1 + ξ^2) := by nlinarith [sq_nonneg ξ]
  have hprod := Real.mul_rpow (z := s) (by norm_num : (0:ℝ) ≤ 4) hpos.le
  have hnon := Real.rpow_nonneg hpos.le s
  by_cases hs : 0 ≤ s
  · constructor
    · calc
        _ ≤ 1 * (1 + ξ^2)^s := mul_le_mul_of_nonneg_right (min_le_left _ _) hnon
        _ ≤ _ := by simpa using Real.rpow_le_rpow hpos.le hbase hs
    · calc
        _ ≤ (4 * (1 + ξ^2))^s := Real.rpow_le_rpow (by positivity) hfour hs
        _ = _ := hprod
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnon
  · have hs' : s ≤ 0 := le_of_lt (lt_of_not_ge hs)
    constructor
    · calc
        _ ≤ (4:ℝ)^s * (1 + ξ^2)^s := mul_le_mul_of_nonneg_right (min_le_right _ _) hnon
        _ = _ := hprod.symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hfour hs'
    · calc
        _ ≤ (1 + ξ^2)^s := Real.rpow_le_rpow_of_nonpos hpos hbase hs'
        _ = 1 * (1 + ξ^2)^s := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hnon

theorem density (s : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    min 1 ((4:ℝ)^s) * sobolevDensity s q ξ ≤ shiftedSobolevDensity s 2 q ξ ∧
    shiftedSobolevDensity s 2 q ξ ≤ max 1 ((4:ℝ)^s) * sobolevDensity s q ξ := by
  have ha := sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖
  simpa only [shiftedSobolevDensity, sobolevDensity, show (2:ℝ)^2 = 4 by norm_num,
    mul_assoc] using And.intro
    (mul_le_mul_of_nonneg_right (weight s ξ).1 ha)
    (mul_le_mul_of_nonneg_right (weight s ξ).2 ha)

theorem integrable (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    Integrable (shiftedSobolevDensity s 2 q) :=
  ((integrable_sobolevDensity s q).const_mul (max 1 ((4:ℝ)^s))).mono_nonneg
    (continuous_shiftedSobolevDensity s 2 (by norm_num) q).aestronglyMeasurable
    (ae_of_all _ (shiftedSobolevDensity_nonneg s 2 q))
    (ae_of_all _ (fun ξ => (density s q ξ).2))

theorem restricted (s : ℝ) (q : SchwartzMap ℝ ℝ) (S : Set ℝ) :
    min 1 ((4:ℝ)^s) * (∫ ξ in S, sobolevDensity s q ξ) ≤
        (∫ ξ in S, shiftedSobolevDensity s 2 q ξ) ∧
    (∫ ξ in S, shiftedSobolevDensity s 2 q ξ) ≤
        max 1 ((4:ℝ)^s) * (∫ ξ in S, sobolevDensity s q ξ) := by
  have h := (integrable s q).integrableOn (s := S)
  have h₁ := (integrable_sobolevDensity s q).integrableOn (s := S)
  simpa only [integral_const_mul] using And.intro
    (integral_mono (h₁.const_mul (min 1 ((4:ℝ)^s))) h (fun ξ => (density s q ξ).1))
    (integral_mono h (h₁.const_mul (max 1 ((4:ℝ)^s))) (fun ξ => (density s q ξ).2))

theorem whole (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    min 1 ((4:ℝ)^s) * ‖schwartzToSobolevReal s q‖^2 ≤ shiftedSobolevIntegral s 2 q ∧
    shiftedSobolevIntegral s 2 q ≤ max 1 ((4:ℝ)^s) * ‖schwartzToSobolevReal s q‖^2 := by
  simpa only [norm_sobolev_sq_eq_integral, shiftedSobolevIntegral, setIntegral_univ] using
    restricted s q univ

theorem tail (s R : ℝ) (q : SchwartzMap ℝ ℝ) :
    min 1 ((4:ℝ)^s) * sobolevTail s R q ≤
      (∫ ξ : ℝ in {ξ | R < |ξ|}, shiftedSobolevDensity s 2 q ξ) ∧
    (∫ ξ : ℝ in {ξ | R < |ξ|}, shiftedSobolevDensity s 2 q ξ) ≤
      max 1 ((4:ℝ)^s) * sobolevTail s R q :=
  restricted s q {ξ | R < |ξ|}

end KdV.Stage4.WeightConversion
