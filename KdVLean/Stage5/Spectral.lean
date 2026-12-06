import KdVLean.Stage5.Moments
import KdVLean.HigherSobolevSpectralIntegral
import KdVLean.HigherSobolevIntegerEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar detectors and integration of the periodic spectral sums. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- The source's fractional detector, with continuous spectral parameter and real angular frequency. -/
def fractionalDetector (n : ℕ) (s R ξ : ℝ) : ℝ :=
  ξ ^ (2 * n) * ∫ κ : ℝ in Ioi R, κ ^ (1 - 2 * (n : ℝ) + 2 * s) / (ξ ^ 2 + 4 * κ ^ 2)

/-- The scalar spectral integral has uniform positive comparison constants at the source scale 4R². -/
theorem scalar_integral_compare (a : ℝ) : -1 < a → a < 0 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ ξ : ℝ,
      IntegrableOn (negativeSobolevKernel a ξ) (Ioi R) ∧
      c * (ξ ^ 2 + 4 * R ^ 2) ^ a ≤ negativeSobolevMultiplier a R ξ ∧
      negativeSobolevMultiplier a R ξ ≤ C * (ξ ^ 2 + 4 * R ^ 2) ^ a := by
  intro ha ha₀
  refine ⟨negativeSobolevLower a, (5 : ℝ) ^ (-a) * negativeSobolevUpper a,
    negativeSobolevLower_pos a ha₀, mul_pos (by positivity) (negativeSobolevUpper_pos a ha ha₀), ?_⟩
  intro R hR ξ
  have h := (stage4_fractional_detect 1 le_rfl (a + 1) (by push_cast; linarith) (by push_cast; linarith)).2.2 R hR ξ
  simpa only [Nat.cast_one, add_sub_cancel_right] using And.intro h.1 (And.intro h.2.1 h.2.2.1)

private theorem detector_eq (n : ℕ) (s R ξ : ℝ) :
    fractionalDetector n s R ξ = ξ ^ (2 * n) * negativeSobolevMultiplier (s - n) R ξ := by
  simp only [fractionalDetector, negativeSobolevMultiplier, negativeSobolevKernel,
    show 1 - 2 * (n : ℝ) + 2 * s = 1 + 2 * (s - n) by ring]

/-- High-frequency detection, global majorant and the shrinking low-frequency bound. -/
theorem fractional_detector_bounds (n : ℕ) : 1 ≤ n → ∀ s : ℝ, (n : ℝ) - 1 < s → s < n →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ ξ : ℝ,
      c * (if R < |ξ| then (4 + ξ ^ 2) ^ s else 0) ≤ fractionalDetector n s R ξ ∧
      fractionalDetector n s R ξ ≤ C * (4 + ξ ^ 2) ^ s ∧
      ∀ L : ℝ, 0 ≤ L → |ξ| ≤ L →
        fractionalDetector n s R ξ ≤ L ^ (2 * n) / (8 * ((n : ℝ) - s)) * R ^ (-2 * ((n : ℝ) - s)) := by
  intro hn s hs hn'
  obtain ⟨hc, hC, h⟩ := stage4_fractional_detect n hn s hs hn'
  refine ⟨_ / (5 : ℝ) ^ s, _, div_pos hc (by positivity), hC, ?_⟩
  intro R hR ξ
  obtain ⟨_, _, _, hh, hu, hl⟩ := h R hR ξ
  simp only [detector_eq, add_comm (4 : ℝ) (ξ ^ 2)]
  refine ⟨?_, hu, hl⟩
  by_cases hξ : R < |ξ|
  · simpa [hξ] using hh hξ.le
  · have hm : 0 ≤ negativeSobolevMultiplier (s - n) R ξ := setIntegral_nonneg measurableSet_Ioi
      (fun κ hκ => negativeSobolevKernel_nonneg _ _ _ (by have := hκ.out; linarith))
    simpa [hξ] using mul_nonneg ((even_two_mul n).pow_nonneg ξ) hm

/-- The integer-endpoint detector keeps the zero mode and the strict frequency cutoff. -/
theorem integer_detector_bounds (n : ℕ) : 1 ≤ n → ∀ R : ℝ, 1 ≤ R → ∀ ξ : ℝ,
    (if R < |ξ| then (4 + ξ ^ 2) ^ (n - 1) else 0) ≤
      5 ^ n * (ξ ^ (2 * n) / (ξ ^ 2 + 4 * R ^ 2)) ∧
    ξ ^ (2 * n) / (ξ ^ 2 + 4 * R ^ 2) ≤ (4 + ξ ^ 2) ^ (n - 1) := by
  intro hn R hR ξ
  obtain ⟨hh, hu⟩ := (stage4_integer_detect n hn R hR).1 ξ
  rw [add_comm (4 : ℝ) (ξ ^ 2)]
  refine ⟨?_, hu⟩
  by_cases hξ : R < |ξ|
  · simpa [hξ] using hh hξ.le
  · simpa [hξ] using mul_nonneg (by positivity : 0 ≤ (5 : ℝ) ^ n)
      (div_nonneg ((even_two_mul n).pow_nonneg ξ) (by positivity))

/-- Integrating the periodic spectral moment commutes with the sum over all integer modes. -/
theorem spectralI_integral_hasSum : ∀ (n : ℕ) (a R : ℝ) (q : Profile), a < 0 → 0 < R →
    IntegrableOn (fun κ : ℝ => κ ^ (1 + 2 * a) * spectralI n κ q) (Ioi R) ∧
    HasSum (fun j : ℤ => frequency j ^ (2 * n) * ‖q.coeff j‖ ^ 2 *
      negativeSobolevMultiplier a R (frequency j))
      (∫ κ : ℝ in Ioi R, κ ^ (1 + 2 * a) * spectralI n κ q) := by
  intro n a R q ha hR
  let b (j : ℤ) := frequency j ^ (2 * n) * ‖q.coeff j‖ ^ 2
  let f (j : ℤ) (κ : ℝ) := b j * negativeSobolevKernel a (frequency j) κ
  have hb : Summable b := (momentQ_hasSum n q).summable
  have hbn (j : ℤ) : 0 ≤ b j := mul_nonneg ((even_two_mul n).pow_nonneg _) (sq_nonneg _)
  have hsum (κ : ℝ) : (∑' j, f j κ) = κ ^ (1 + 2 * a) * spectralI n κ q := by
    rw [spectralI, ← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [b, f, negativeSobolevKernel]
    ring
  have hint (j : ℤ) : IntegrableOn (f j) (Ioi R) :=
    (integrableOn_negativeSobolevKernel a R (frequency j) ha hR).const_mul (b j)
  have hfn (j : ℤ) (κ : ℝ) (hκ : R < κ) : 0 ≤ f j κ :=
    mul_nonneg (hbn j) (negativeSobolevKernel_nonneg _ _ _ (hR.trans hκ).le)
  have hfi (j : ℤ) : (∫ κ : ℝ in Ioi R, f j κ) = b j * negativeSobolevMultiplier a R (frequency j) :=
    integral_const_mul _ _
  have hnorm (j : ℤ) : (∫ κ : ℝ in Ioi R, ‖f j κ‖) = b j * negativeSobolevMultiplier a R (frequency j) :=
    (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun κ hk => Real.norm_of_nonneg (hfn j κ hk))).trans (hfi j)
  have hm : Summable (fun j => b j * negativeSobolevMultiplier a R (frequency j)) :=
    (hb.mul_right (R ^ (2 * a) / (-8 * a))).of_nonneg_of_le
      (fun j => mul_nonneg (hbn j) (setIntegral_nonneg measurableSet_Ioi (fun κ hk =>
        negativeSobolevKernel_nonneg _ _ _ (hR.trans hk).le)))
      (fun j => mul_le_mul_of_nonneg_left (negativeSobolevMultiplier_le_power a R (frequency j) ha hR) (hbn j))
  have hsumInt := hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using hm)
  have hmeas : Measurable (fun κ => ∑' j, f j κ) := Measurable.tsum
    (fun j => measurable_const.mul (measurable_negativeSobolevKernel a (frequency j)))
  constructor
  · simp_rw [← hsum]
    refine (((integrableOn_Ioi_rpow_of_lt (show 2 * a - 1 < -1 by linarith) hR).div_const 4).const_mul (momentQ n q)).mono_nonneg
      hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono (fun κ hk => tsum_nonneg (fun j => hfn j κ hk))) ?_
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro κ hk
    have hbound (j : ℤ) : f j κ ≤ b j * (κ ^ (2 * a - 1) / 4) :=
      mul_le_mul_of_nonneg_left (negativeSobolevKernel_le_power a (frequency j) κ (hR.trans hk)) (hbn j)
    have major := hb.mul_right (κ ^ (2 * a - 1) / 4)
    have hsmall := major.of_nonneg_of_le (fun j => hfn j κ hk) hbound
    simpa only [tsum_mul_right, momentQ, b] using hsmall.tsum_le_tsum hbound major
  · simpa only [hfi, hsum, b] using hsumInt

end KdV.Stage5
