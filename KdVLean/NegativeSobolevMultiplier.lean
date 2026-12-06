import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# S3-03: the scalar negative Sobolev multiplier

The positive spectral half-line is written as `Ioi K`; changing its endpoint
to `Ici K` does not change Lebesgue integrals. Constants depend only on `s`.

The guide's power estimates are split at `R = sqrt (ξ² + K²)`. Below `R`,
the denominator is at least `R²`; above `R` it lies between `4κ²` and `5κ²`.
This combines the two frequency regimes and gives explicit allowable constants.
-/

noncomputable section

open MeasureTheory Set

namespace KdV

/-- Scalar integrand for direct spectral integration. -/
def negativeSobolevKernel (s ξ κ : ℝ) : ℝ := κ ^ (1 + 2 * s) / (ξ ^ 2 + 4 * κ ^ 2)

/-- The scalar multiplier; finiteness is established below for `s < 0`, `K > 0`. -/
def negativeSobolevMultiplier (s K ξ : ℝ) : ℝ :=
  ∫ κ : ℝ in Ioi K, negativeSobolevKernel s ξ κ

theorem negativeSobolevKernel_nonneg (s ξ κ : ℝ) (hκ : 0 ≤ κ) :
    0 ≤ negativeSobolevKernel s ξ κ :=
  div_nonneg (Real.rpow_nonneg hκ _) (by positivity)

theorem measurable_negativeSobolevKernel (s ξ : ℝ) :
    Measurable (negativeSobolevKernel s ξ) := by
  unfold negativeSobolevKernel
  fun_prop

theorem negativeSobolev_power_quotient (s κ : ℝ) (hκ : 0 < κ) :
    κ ^ (1 + 2 * s) / κ ^ 2 = κ ^ (2 * s - 1) := by
  simpa only [Real.rpow_two, show 1 + 2 * s - 2 = 2 * s - 1 by ring] using
    (Real.rpow_sub hκ (1 + 2 * s) 2).symm

theorem negativeSobolev_scaled_power (s κ c : ℝ) (hκ : 0 < κ) :
    κ ^ (1 + 2 * s) / (c * κ ^ 2) = κ ^ (2 * s - 1) / c := by
  rw [mul_comm c, ← div_div, negativeSobolev_power_quotient s κ hκ]

theorem negativeSobolevKernel_le_power (s ξ κ : ℝ) (hκ : 0 < κ) :
    negativeSobolevKernel s ξ κ ≤ κ ^ (2 * s - 1) / 4 :=
  (div_le_div_of_nonneg_left (Real.rpow_nonneg hκ.le _) (by positivity)
    (show 4 * κ ^ 2 ≤ ξ ^ 2 + 4 * κ ^ 2 by nlinarith [sq_nonneg ξ])).trans_eq
    (negativeSobolev_scaled_power s κ 4 hκ)

theorem power_le_negativeSobolevKernel (s ξ κ : ℝ) (hκ : 0 < κ) (hξ : ξ ^ 2 ≤ κ ^ 2) :
    κ ^ (2 * s - 1) / 5 ≤ negativeSobolevKernel s ξ κ :=
  (negativeSobolev_scaled_power s κ 5 hκ).symm.trans_le
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hκ.le _) (by positivity)
      (show ξ ^ 2 + 4 * κ ^ 2 ≤ 5 * κ ^ 2 by linarith))

/-- Integrability is established before any real integral comparison. -/
theorem integrableOn_negativeSobolevKernel (s K ξ : ℝ) (hs : s < 0) (hK : 0 < K) :
    IntegrableOn (negativeSobolevKernel s ξ) (Ioi K) :=
  ((integrableOn_Ioi_rpow_of_lt (show 2 * s - 1 < -1 by linarith) hK).div_const 4).mono_nonneg
    (measurable_negativeSobolevKernel s ξ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono
      (fun κ hκ => negativeSobolevKernel_nonneg s ξ κ (hK.trans hκ).le))
    ((ae_restrict_mem measurableSet_Ioi).mono
      (fun κ hκ => negativeSobolevKernel_le_power s ξ κ (hK.trans hκ)))

theorem integral_negativeSobolev_power (s K : ℝ) (hs : s < 0) (hK : 0 < K) :
    (∫ κ : ℝ in Ioi K, κ ^ (2 * s - 1)) = K ^ (2 * s) / (-2 * s) := by
  simpa [show 2 * s - 1 + 1 = 2 * s by ring, neg_mul, div_neg, neg_div] using
    integral_Ioi_rpow_of_lt (show 2 * s - 1 < -1 by linarith) hK

theorem integral_negativeSobolev_power_div (s K c : ℝ) (hs : s < 0) (hK : 0 < K) :
    (∫ κ : ℝ in Ioi K, κ ^ (2 * s - 1) / c) = K ^ (2 * s) / (-2 * s * c) := by
  rw [integral_div, integral_negativeSobolev_power s K hs hK, div_div]

theorem negativeSobolevMultiplier_le_power (s K ξ : ℝ) (hs : s < 0) (hK : 0 < K) :
    negativeSobolevMultiplier s K ξ ≤ K ^ (2 * s) / (-8 * s) :=
  (setIntegral_mono_on (integrableOn_negativeSobolevKernel s K ξ hs hK)
    ((integrableOn_Ioi_rpow_of_lt (show 2 * s - 1 < -1 by linarith) hK).div_const 4)
    measurableSet_Ioi (fun κ hκ => negativeSobolevKernel_le_power s ξ κ (hK.trans hκ))).trans_eq
    ((integral_negativeSobolev_power_div s K 4 hs hK).trans
      (congrArg (fun d : ℝ => K ^ (2 * s) / d) (by ring)))

theorem power_le_negativeSobolevMultiplier (s K ξ : ℝ) (hs : s < 0) (hK : 0 < K)
    (hξ : ξ ^ 2 ≤ K ^ 2) :
    K ^ (2 * s) / (-10 * s) ≤ negativeSobolevMultiplier s K ξ := by
  have hi := setIntegral_mono_on
    ((integrableOn_Ioi_rpow_of_lt (show 2 * s - 1 < -1 by linarith) hK).div_const 5)
    (integrableOn_negativeSobolevKernel s K ξ hs hK) measurableSet_Ioi
    (fun κ hκ => power_le_negativeSobolevKernel s ξ κ (hK.trans hκ)
      (hξ.trans ((sq_le_sq₀ hK.le (hK.trans hκ).le).mpr hκ.le)))
  simpa only [integral_negativeSobolev_power_div s K 5 hs hK,
    show -2 * s * 5 = -10 * s by ring, negativeSobolevMultiplier] using hi

theorem negativeSobolevMultiplier_antitone (s K R ξ : ℝ) (hs : s < 0)
    (hK : 0 < K) (hKR : K ≤ R) :
    negativeSobolevMultiplier s R ξ ≤ negativeSobolevMultiplier s K ξ :=
  setIntegral_mono_set (integrableOn_negativeSobolevKernel s K ξ hs hK)
    ((ae_restrict_mem measurableSet_Ioi).mono
      (fun κ hκ => negativeSobolevKernel_nonneg s ξ κ (hK.trans hκ).le))
    (ae_of_all _ (fun _ hκ => hKR.trans_lt hκ))

theorem negativeSobolev_scale_power (s K ξ : ℝ) :
    (Real.sqrt (ξ ^ 2 + K ^ 2)) ^ (2 * s) = (ξ ^ 2 + K ^ 2) ^ s := by
  rw [Real.rpow_mul (Real.sqrt_nonneg _) 2 s, Real.rpow_two,
    Real.sq_sqrt (show 0 ≤ ξ ^ 2 + K ^ 2 by positivity)]

theorem negativeSobolev_low_power_integral (s K R : ℝ) (hs : -1 < s)
    (hK : 0 < K) (hR : 0 < R) :
    ((∫ κ : ℝ in K..R, κ ^ (1 + 2 * s)) / R ^ 2) ≤
      R ^ (2 * s) / (2 + 2 * s) := by
  rw [integral_rpow (Or.inl (show -1 < 1 + 2 * s by linarith))]
  rw [show 1 + 2 * s + 1 = 2 + 2 * s by ring, Real.rpow_add hR 2 (2 * s),
    Real.rpow_two]
  rw [div_le_iff₀ (sq_pos_of_pos hR), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (show 0 < 2 + 2 * s by linarith)]
  nlinarith only [Real.rpow_nonneg hK.le (2 + 2 * s)]

theorem negativeSobolev_low_integral (s K R ξ : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (hK : 0 < K) (hR : 0 < R) (hKR : K ≤ R) (hR2 : R ^ 2 = ξ ^ 2 + K ^ 2) :
    (∫ κ : ℝ in K..R, negativeSobolevKernel s ξ κ) ≤ R ^ (2 * s) / (2 + 2 * s) := by
  have hi : IntervalIntegrable (negativeSobolevKernel s ξ) volume K R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hKR).mpr
      ((integrableOn_negativeSobolevKernel s K ξ hs0 hK).mono_set Ioc_subset_Ioi_self)
  have hp : IntervalIntegrable (fun κ : ℝ => κ ^ (1 + 2 * s) / R ^ 2) volume K R :=
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < 1 + 2 * s by linarith)).div_const _
  have hcmp := intervalIntegral.integral_mono_on hKR hi hp
    (fun κ hκ => div_le_div_of_nonneg_left (Real.rpow_nonneg (hK.le.trans hκ.1) _)
      (sq_pos_of_pos hR) (show R ^ 2 ≤ ξ ^ 2 + 4 * κ ^ 2 by
        nlinarith [hκ.1, sq_nonneg κ]))
  exact (hcmp.trans_eq (intervalIntegral.integral_div _ _)).trans
    (negativeSobolev_low_power_integral s K R hs hK hR)

/-- A uniform positive lower multiplier constant. -/
def negativeSobolevLower (s : ℝ) : ℝ := 1 / (-10 * s)

/-- A uniform finite upper multiplier constant. -/
def negativeSobolevUpper (s : ℝ) : ℝ := 1 / (2 + 2 * s) + 1 / (-8 * s)

theorem negativeSobolevLower_pos (s : ℝ) (hs : s < 0) : 0 < negativeSobolevLower s :=
  div_pos zero_lt_one (by linarith)

theorem negativeSobolevUpper_pos (s : ℝ) (hs : -1 < s) (hs0 : s < 0) :
    0 < negativeSobolevUpper s :=
  add_pos (div_pos zero_lt_one (by linarith)) (div_pos zero_lt_one (by linarith))

theorem negativeSobolevLower_le_upper (s : ℝ) (hs : -1 < s) (hs0 : s < 0) :
    negativeSobolevLower s ≤ negativeSobolevUpper s :=
  (one_div_le_one_div_of_le (show 0 < -8 * s by linarith)
    (show -8 * s ≤ -10 * s by linarith)).trans
    (le_add_of_nonneg_left (div_nonneg zero_le_one (by linarith)))

theorem negativeSobolevMultiplier_lower (s K ξ : ℝ) (hs : s < 0) (hK : 0 < K) :
    negativeSobolevLower s * (ξ ^ 2 + K ^ 2) ^ s ≤ negativeSobolevMultiplier s K ξ := by
  have hKR : K ≤ Real.sqrt (ξ ^ 2 + K ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ])
  have hξ : ξ ^ 2 ≤ (Real.sqrt (ξ ^ 2 + K ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ ξ ^ 2 + K ^ 2 by positivity), sq_nonneg K]
  simpa only [negativeSobolev_scale_power, negativeSobolevLower, one_div_mul_eq_div] using
    (power_le_negativeSobolevMultiplier s (Real.sqrt (ξ ^ 2 + K ^ 2)) ξ hs
      (hK.trans_le hKR) hξ).trans (negativeSobolevMultiplier_antitone s K _ ξ hs hK hKR)

theorem negativeSobolevMultiplier_upper (s K ξ : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (hK : 0 < K) :
    negativeSobolevMultiplier s K ξ ≤ negativeSobolevUpper s * (ξ ^ 2 + K ^ 2) ^ s := by
  have hKR : K ≤ Real.sqrt (ξ ^ 2 + K ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ])
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (integrableOn_negativeSobolevKernel s K ξ hs0 hK)
    (integrableOn_negativeSobolevKernel s (Real.sqrt (ξ ^ 2 + K ^ 2)) ξ hs0 (hK.trans_le hKR))
  have hcmp := add_le_add
    (negativeSobolev_low_integral s K (Real.sqrt (ξ ^ 2 + K ^ 2)) ξ hs hs0 hK
      (hK.trans_le hKR) hKR (Real.sq_sqrt (by positivity)))
    (negativeSobolevMultiplier_le_power s (Real.sqrt (ξ ^ 2 + K ^ 2)) ξ hs0 (hK.trans_le hKR))
  simpa only [negativeSobolevMultiplier, hsplit, negativeSobolev_scale_power,
    negativeSobolevUpper, add_mul, one_div_mul_eq_div] using hcmp

/-- The closed half-line in the guide gives the same Lebesgue integral. -/
theorem negativeSobolevMultiplier_eq_Ici (s K ξ : ℝ) :
    negativeSobolevMultiplier s K ξ = ∫ κ : ℝ in Ici K, negativeSobolevKernel s ξ κ :=
  integral_Ici_eq_integral_Ioi.symm

/-- S3-03: finite scalar multiplier comparison, with constants uniform in cutoff and frequency. -/
theorem negativeSobolevMultiplier_comparison (s : ℝ) (hs : -1 < s) (hs0 : s < 0) :
    0 < negativeSobolevLower s ∧ negativeSobolevLower s ≤ negativeSobolevUpper s ∧
      ∀ K : ℝ, 0 < K → ∀ ξ : ℝ,
        IntegrableOn (negativeSobolevKernel s ξ) (Ioi K) ∧
        negativeSobolevLower s * (ξ ^ 2 + K ^ 2) ^ s ≤ negativeSobolevMultiplier s K ξ ∧
        negativeSobolevMultiplier s K ξ ≤ negativeSobolevUpper s * (ξ ^ 2 + K ^ 2) ^ s :=
  ⟨negativeSobolevLower_pos s hs0, negativeSobolevLower_le_upper s hs hs0,
    fun K hK ξ => ⟨integrableOn_negativeSobolevKernel s K ξ hs0 hK,
      negativeSobolevMultiplier_lower s K ξ hs0 hK,
      negativeSobolevMultiplier_upper s K ξ hs hs0 hK⟩⟩

end KdV
