import KdVLean.HMinusOneFourierTails

/-!
# Stage 3 S3-01: general Sobolev Fourier interfaces

Real Schwartz profiles use the existing source-normalized Fourier transform
and the real Sobolev completion. All integrals are Lebesgue integrals.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

/-- The Fourier density of the squared `H^s` norm. -/
def sobolevDensity (s : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) : ℝ :=
  (1 + ξ ^ 2) ^ s * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2

/-- Fourier mass above a frequency cutoff in the source Sobolev norm. -/
def sobolevTail (s N : ℝ) (q : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ ξ : ℝ in {ξ | N < |ξ|}, sobolevDensity s q ξ

/-- The shifted Sobolev density, with spectral cutoff `K`. -/
def shiftedSobolevDensity (s K : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) : ℝ :=
  (ξ ^ 2 + K ^ 2) ^ s * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2

/-- The finite shifted squared norm, once its integrability has been established. -/
def shiftedSobolevIntegral (s K : ℝ) (q : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ ξ : ℝ, shiftedSobolevDensity s K q ξ

theorem sobolevDensity_nonneg (s : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    0 ≤ sobolevDensity s q ξ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

theorem integrable_sobolevDensity (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    Integrable (sobolevDensity s q) :=
  integrable_sobolev_norm_integrand s (schwartzComplexify q)

theorem norm_sobolev_sq_eq_integral (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s q‖ ^ 2 = ∫ ξ : ℝ, sobolevDensity s q ξ :=
  norm_schwartzToSobolevReal_sq s q

theorem continuous_sobolevDensity (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    Continuous (sobolevDensity s q) :=
  ((continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun ξ => Or.inl (show (1 : ℝ) + ξ ^ 2 ≠ 0 from ne_of_gt (by positivity)))).mul
    ((angularFourierSchwartz (schwartzComplexify q)).continuous.norm.pow 2)

theorem sobolevTail_nonneg (s N : ℝ) (q : SchwartzMap ℝ ℝ) :
    0 ≤ sobolevTail s N q := integral_nonneg (sobolevDensity_nonneg s q)

theorem sobolevTail_le_norm_sq (s N : ℝ) (q : SchwartzMap ℝ ℝ) :
    sobolevTail s N q ≤ ‖schwartzToSobolevReal s q‖ ^ 2 :=
  (setIntegral_le_integral (integrable_sobolevDensity s q)
    (ae_of_all _ (sobolevDensity_nonneg s q))).trans_eq
    (norm_sobolev_sq_eq_integral s q).symm

theorem sobolevTail_antitone (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    Antitone (fun N => sobolevTail s N q) :=
  fun _ _ hNM => setIntegral_mono_set (integrable_sobolevDensity s q).integrableOn
    (ae_of_all _ (sobolevDensity_nonneg s q))
    (ae_of_all _ (fun _ hξ => hNM.trans_lt hξ))

/-- Monotonicity holds for Schwartz profiles for all ordered real exponents. -/
theorem norm_sobolev_mono (s t : ℝ) (hst : s ≤ t) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s q‖ ≤ ‖schwartzToSobolevReal t q‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_sobolev_sq_eq_integral s q).trans_le
      ((integral_mono (integrable_sobolevDensity s q) (integrable_sobolevDensity t q)
        (fun ξ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ξ]) hst)
          (sq_nonneg _))).trans_eq (norm_sobolev_sq_eq_integral t q).symm))

/-- S3-01: the initial `H^s` bound supplies exactly the Stage 2 norm hypothesis. -/
theorem norm_hminusOne_le_sobolev (s : ℝ) (hs : -1 ≤ s) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToHMinusOne q‖ ≤ ‖schwartzToSobolevReal s q‖ :=
  norm_sobolev_mono (-1) s hs q

theorem shifted_weight_le (s K ξ : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K) :
    (ξ ^ 2 + K ^ 2) ^ s ≤ (1 + ξ ^ 2) ^ s :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs

theorem le_shifted_weight (s K ξ : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K) :
    (K ^ 2) ^ s * (1 + ξ ^ 2) ^ s ≤ (ξ ^ 2 + K ^ 2) ^ s :=
  (Real.mul_rpow (sq_nonneg K) (show 0 ≤ 1 + ξ ^ 2 by positivity)).symm.trans_le
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [mul_nonneg (show 0 ≤ K ^ 2 - 1 by nlinarith) (sq_nonneg ξ)]) hs)

theorem shiftedSobolevDensity_nonneg (s K : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    0 ≤ shiftedSobolevDensity s K q ξ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

theorem continuous_shiftedSobolevDensity (s K : ℝ) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) : Continuous (shiftedSobolevDensity s K q) :=
  (((continuous_id.pow 2).add continuous_const).rpow_const
    (fun ξ => Or.inl (show ξ ^ 2 + K ^ 2 ≠ 0 from ne_of_gt (by positivity)))).mul
    ((angularFourierSchwartz (schwartzComplexify q)).continuous.norm.pow 2)

theorem shiftedSobolevDensity_le (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    shiftedSobolevDensity s K q ξ ≤ sobolevDensity s q ξ :=
  mul_le_mul_of_nonneg_right (shifted_weight_le s K ξ hs hK) (sq_nonneg _)

theorem integrable_shiftedSobolevDensity (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) : Integrable (shiftedSobolevDensity s K q) :=
  (integrable_sobolevDensity s q).mono_nonneg
    (continuous_shiftedSobolevDensity s K (lt_of_lt_of_le zero_lt_one hK) q).aestronglyMeasurable
    (ae_of_all _ (shiftedSobolevDensity_nonneg s K q))
    (ae_of_all _ (shiftedSobolevDensity_le s K hs hK q))

theorem unshifted_weight_le (s K ξ : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K) :
    (1 + ξ ^ 2) ^ s ≤ K ^ (-2 * s) * (ξ ^ 2 + K ^ 2) ^ s := by
  rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg (show 0 ≤ K by linarith),
    Real.rpow_mul (show 0 ≤ K by linarith), Real.rpow_two]
  simpa [div_eq_mul_inv, mul_comm] using
    (le_div_iff₀' (Real.rpow_pos_of_pos (show 0 < K ^ 2 by positivity) s)).mpr
      (le_shifted_weight s K ξ hs hK)

theorem shiftedSobolevIntegral_nonneg (s K : ℝ) (q : SchwartzMap ℝ ℝ) :
    0 ≤ shiftedSobolevIntegral s K q := integral_nonneg (shiftedSobolevDensity_nonneg s K q)

theorem shiftedSobolevIntegral_le_norm_sq (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) : shiftedSobolevIntegral s K q ≤ ‖schwartzToSobolevReal s q‖ ^ 2 :=
  (integral_mono (integrable_shiftedSobolevDensity s K hs hK q)
    (integrable_sobolevDensity s q) (shiftedSobolevDensity_le s K hs hK q)).trans_eq
    (norm_sobolev_sq_eq_integral s q).symm

theorem sobolevDensity_le_shifted (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    sobolevDensity s q ξ ≤ K ^ (-2 * s) * shiftedSobolevDensity s K q ξ := by
  simpa [sobolevDensity, shiftedSobolevDensity, mul_assoc] using
    mul_le_mul_of_nonneg_right (unshifted_weight_le s K ξ hs hK)
      (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)

/-- The reverse shifted comparison has the exact factor from the guide. -/
theorem norm_sobolev_sq_le_shifted (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s q‖ ^ 2 ≤ K ^ (-2 * s) * shiftedSobolevIntegral s K q :=
  (norm_sobolev_sq_eq_integral s q).trans_le
    ((integral_mono (integrable_sobolevDensity s q)
      ((integrable_shiftedSobolevDensity s K hs hK q).const_mul (K ^ (-2 * s)))
      (sobolevDensity_le_shifted s K hs hK q)).trans_eq (integral_const_mul _ _))

/-- The translation phase disappears from the squared Fourier density. -/
theorem sobolevDensity_translate (s h : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    sobolevDensity s (schwartzTranslate h q) ξ = sobolevDensity s q ξ := by
  simp [sobolevDensity, fourier_translate, Complex.norm_exp_ofReal_mul_I,
    -Complex.ofReal_mul]

/-- Spatial translation is an isometry in every embedded real Sobolev norm. -/
theorem norm_sobolev_translate (s h : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q)‖ = ‖schwartzToSobolevReal s q‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_sobolev_sq_eq_integral s (schwartzTranslate h q)).trans
      ((integral_congr_ae (ae_of_all _ (sobolevDensity_translate s h q))).trans
        (norm_sobolev_sq_eq_integral s q).symm))

theorem sobolevDensity_translate_sub (s h : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    sobolevDensity s (schwartzTranslate h q - q) ξ =
      translationPhaseSq h ξ * sobolevDensity s q ξ := by
  rw [sobolevDensity, fourier_translate_sub]
  simp [sobolevDensity, translationPhaseSq, mul_pow, mul_left_comm]

theorem integrable_phase_sobolevDensity (s h : ℝ) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => translationPhaseSq h ξ * sobolevDensity s q ξ) :=
  (integrable_sobolevDensity s (schwartzTranslate h q - q)).congr
    (ae_of_all _ (sobolevDensity_translate_sub s h q))

/-- Exact general-exponent translation-difference formula. -/
theorem norm_sobolev_translate_sub_sq (s h : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 =
      ∫ ξ : ℝ, translationPhaseSq h ξ * sobolevDensity s q ξ :=
  (norm_sobolev_sq_eq_integral s (schwartzTranslate h q - q)).trans
    (integral_congr_ae (ae_of_all _ (sobolevDensity_translate_sub s h q)))

theorem norm_sobolev_translate_sub_le (s h : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ≤
      2 * ‖schwartzToSobolevReal s q‖ := by
  simpa only [map_sub, norm_sobolev_translate, two_mul] using
    norm_sub_le (schwartzToSobolevReal s (schwartzTranslate h q)) (schwartzToSobolevReal s q)

end KdV
