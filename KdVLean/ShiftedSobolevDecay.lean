import KdVLean.SobolevEquicontinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! S3-08: uniform shifted-norm decay. The frequency cutoff is chosen first,
then held fixed while the spectral cutoff grows. No evolution law is used. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

def UniformShiftedSobolevDecay (s : ℝ) (F : Set (SchwartzMap ℝ ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ q ∈ F,
    shiftedSobolevIntegral s K q < η

theorem shifted_weight_le_constant (s K ξ : ℝ) (hs : s ≤ 0) (hK : 0 < K) :
    (ξ ^ 2 + K ^ 2) ^ s ≤ K ^ (2 * s) :=
  calc
    (ξ ^ 2 + K ^ 2) ^ s ≤ (K ^ 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hK)
        (le_add_of_nonneg_left (sq_nonneg ξ)) hs
    _ = K ^ (2 * s) := by rw [Real.rpow_mul hK.le, Real.rpow_two]

theorem fourier_norm_sq_eq_inverse_sobolev_weight (s ξ : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 =
      (1 + ξ ^ 2) ^ (-s) * sobolevDensity s q ξ := by
  simp only [sobolevDensity, Real.rpow_neg (show 0 ≤ 1 + ξ ^ 2 by positivity),
    ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (show 0 < 1 + ξ ^ 2 by positivity) s).ne',
    one_mul]

theorem fourier_norm_sq_le_low_sobolevDensity (s N ξ : ℝ) (hs : s ≤ 0) (hN : 0 ≤ N)
    (q : SchwartzMap ℝ ℝ) (hξ : |ξ| ≤ N) :
    ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 ≤
      (1 + N ^ 2) ^ (-s) * sobolevDensity s q ξ :=
  (fourier_norm_sq_eq_inverse_sobolev_weight s ξ q).trans_le
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (x := 1 + ξ ^ 2) (y := 1 + N ^ 2) (z := -s) (by positivity)
        (add_le_add (le_refl (1 : ℝ)) (show ξ ^ 2 ≤ N ^ 2 by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ξ) hN).mpr hξ))
        (neg_nonneg.mpr hs)) (sobolevDensity_nonneg s q ξ))

theorem shiftedSobolevDensity_le_low (s K N ξ : ℝ) (hs : s ≤ 0) (hK : 0 < K)
    (hN : 0 ≤ N) (q : SchwartzMap ℝ ℝ) (hξ : |ξ| ≤ N) :
    shiftedSobolevDensity s K q ξ ≤
      (K ^ (2 * s) * (1 + N ^ 2) ^ (-s)) * sobolevDensity s q ξ :=
  calc
    shiftedSobolevDensity s K q ξ ≤
        K ^ (2 * s) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (shifted_weight_le_constant s K ξ hs hK) (sq_nonneg _)
    _ ≤ K ^ (2 * s) * ((1 + N ^ 2) ^ (-s) * sobolevDensity s q ξ) :=
      mul_le_mul_of_nonneg_left (fourier_norm_sq_le_low_sobolevDensity s N ξ hs hN q hξ)
        (Real.rpow_nonneg hK.le _)
    _ = (K ^ (2 * s) * (1 + N ^ 2) ^ (-s)) * sobolevDensity s q ξ := (mul_assoc _ _ _).symm

theorem shiftedSobolevIntegral_le_split (s K N : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (hN : 0 ≤ N) (q : SchwartzMap ℝ ℝ) :
    shiftedSobolevIntegral s K q ≤
      K ^ (2 * s) * (1 + N ^ 2) ^ (-s) * ‖schwartzToSobolevReal s q‖ ^ 2 + sobolevTail s N q := by
  simpa only [one_mul, shiftedSobolevIntegral] using
    integral_le_sobolev_split s q (shiftedSobolevDensity s K q) N
      (K ^ (2 * s) * (1 + N ^ 2) ^ (-s)) 1
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK) _) (Real.rpow_nonneg (by positivity) _))
      (integrable_shiftedSobolevDensity s K hs hK q)
      (fun ξ hξ => shiftedSobolevDensity_le_low s K N ξ hs (zero_lt_one.trans_le hK) hN q hξ)
      (fun ξ _ => (shiftedSobolevDensity_le s K hs hK q ξ).trans_eq (one_mul _).symm)

theorem shiftedSobolevIntegral_le_split_bound (s K N B : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (hN : 0 ≤ N) (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToSobolevReal s q‖ ≤ B) :
    shiftedSobolevIntegral s K q ≤
      K ^ (2 * s) * (1 + N ^ 2) ^ (-s) * B ^ 2 + sobolevTail s N q :=
  (shiftedSobolevIntegral_le_split s K N hs hK hN q).trans
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK) _) (Real.rpow_nonneg (by positivity) _)))
      le_rfl)

/-- Uniformity is obtained by fixing a family tail cutoff before the scalar limit. -/
theorem uniformShiftedSobolevDecay_of_uniformSobolevTailDecay (s : ℝ) (hs : s < 0)
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToSobolevReal s q‖ ≤ B)
    (htail : UniformSobolevTailDecay s F) : UniformShiftedSobolevDecay s F := by
  intro η hη
  obtain ⟨N, hN, htailN⟩ := htail (η / 2) (half_pos hη)
  have hlim : Tendsto (fun K : ℝ => K ^ (2 * s) * (1 + N ^ 2) ^ (-s) * B ^ 2)
      atTop (𝓝 0) := by
    simpa only [neg_neg, zero_mul] using
      ((tendsto_rpow_neg_atTop (show 0 < -(2 * s) by linarith)).mul_const
        ((1 + N ^ 2) ^ (-s))).mul_const (B ^ 2)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 L, le_max_left _ _, fun K hK q hq => ?_⟩
  have hestimate := shiftedSobolevIntegral_le_split_bound s K N B hs.le
    ((le_max_left _ _).trans hK) (zero_le_one.trans hN) q (hbound q hq)
  linarith [htailN N le_rfl q hq, hL K ((le_max_right _ _).trans hK)]

/-- S3-08: bounded spatially equicontinuous families have uniformly vanishing shifted norms. -/
theorem uniformShiftedSobolevDecay_of_sobolevSpatialEquicontinuous (s : ℝ) (hs : s < 0)
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToSobolevReal s q‖ ≤ B)
    (heq : SobolevSpatialEquicontinuous s F) : UniformShiftedSobolevDecay s F :=
  uniformShiftedSobolevDecay_of_uniformSobolevTailDecay s hs F B hbound
    (uniformSobolevTailDecay_of_sobolevSpatialEquicontinuous s F B hbound heq)

end KdV
