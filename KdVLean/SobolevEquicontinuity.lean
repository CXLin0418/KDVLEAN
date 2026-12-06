import KdVLean.NegativeSobolevFundamentals

/-! S3-07: general Sobolev Fourier tails and uniform spatial translations.
The scalar phase and exponential weight are reused from Stage 2; all density,
integrability and norm statements here use the actual exponent `s`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

def SobolevSpatialEquicontinuous (s : ℝ) (F : Set (SchwartzMap ℝ ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ F, ∀ h : ℝ, |h| < δ →
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ < ε

def UniformSobolevTailDecay (s : ℝ) (F : Set (SchwartzMap ℝ ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ q ∈ F,
    sobolevTail s N q < η

/-- A finite low/high-frequency estimate, also used for shifted densities. -/
theorem integral_le_sobolev_split (s : ℝ) (q : SchwartzMap ℝ ℝ) (f : ℝ → ℝ)
    (N a b : ℝ) (ha : 0 ≤ a) (hf : Integrable f)
    (hlow : ∀ ξ : ℝ, |ξ| ≤ N → f ξ ≤ a * sobolevDensity s q ξ)
    (hhigh : ∀ ξ : ℝ, N < |ξ| → f ξ ≤ b * sobolevDensity s q ξ) :
    (∫ ξ : ℝ, f ξ) ≤ a * ‖schwartzToSobolevReal s q‖ ^ 2 + b * sobolevTail s N q := by
  have hi := (integrable_sobolevDensity s q).indicator (measurableSet_fourierTail N)
  have hb : ∀ ξ : ℝ, f ξ ≤ a * sobolevDensity s q ξ +
      b * {ξ : ℝ | N < |ξ|}.indicator (sobolevDensity s q) ξ := fun ξ => by
    by_cases hξ : N < |ξ|
    · simpa only [indicator_of_mem (show ξ ∈ {ξ : ℝ | N < |ξ|} from hξ)] using
        (hhigh ξ hξ).trans (le_add_of_nonneg_left (mul_nonneg ha (sobolevDensity_nonneg s q ξ)))
    · simpa only [indicator_of_notMem (show ξ ∉ {ξ : ℝ | N < |ξ|} from hξ),
        mul_zero, add_zero] using hlow ξ (not_lt.mp hξ)
  simpa only [Pi.add_apply,
    integral_add ((integrable_sobolevDensity s q).const_mul a) (hi.const_mul b),
    integral_const_mul, integral_indicator (measurableSet_fourierTail N),
    ← norm_sobolev_sq_eq_integral, sobolevTail] using
    integral_mono hf (((integrable_sobolevDensity s q).const_mul a).add (hi.const_mul b)) hb

theorem sobolev_norm_translate_sub_sq_le (s h N : ℝ) (hN : 0 ≤ N)
    (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤
      h ^ 2 * N ^ 2 * ‖schwartzToSobolevReal s q‖ ^ 2 + 4 * sobolevTail s N q :=
  (norm_sobolev_translate_sub_sq s h q).trans_le
    (integral_le_sobolev_split s q (fun ξ => translationPhaseSq h ξ * sobolevDensity s q ξ)
      N (h ^ 2 * N ^ 2) 4 (by positivity) (integrable_phase_sobolevDensity s h q)
      (fun ξ hξ => mul_le_mul_of_nonneg_right
        ((translationPhaseSq_le_mul_sq h ξ).trans (mul_le_mul_of_nonneg_left
          (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ξ) hN).mpr hξ) (sq_nonneg h)))
        (sobolevDensity_nonneg s q ξ))
      (fun ξ _ => mul_le_mul_of_nonneg_right (translationPhaseSq_le_four h ξ)
        (sobolevDensity_nonneg s q ξ)))

theorem sobolev_norm_translate_sub_sq_le_bound (s h N B : ℝ) (hN : 0 ≤ N)
    (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToSobolevReal s q‖ ≤ B) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤
      h ^ 2 * N ^ 2 * B ^ 2 + 4 * sobolevTail s N q :=
  (sobolev_norm_translate_sub_sq_le s h N hN q).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      (show 0 ≤ h ^ 2 * N ^ 2 by positivity)) le_rfl)

def sobolevTranslationAverageIntegrand (s N : ℝ) (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) : ℝ :=
  translationWeight N p.1 * translationPhaseSq p.1 p.2 * sobolevDensity s q p.2

theorem continuous_sobolevTranslationAverageIntegrand (s N : ℝ) (q : SchwartzMap ℝ ℝ) :
    Continuous (sobolevTranslationAverageIntegrand s N q) :=
  (((continuous_translationWeight N).comp continuous_fst).mul continuous_translationPhaseSq).mul
    ((continuous_sobolevDensity s q).comp continuous_snd)

theorem sobolevTranslationAverageIntegrand_nonneg (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) : 0 ≤ sobolevTranslationAverageIntegrand s N q p :=
  mul_nonneg (mul_nonneg (translationWeight_nonneg N hN p.1)
    (translationPhaseSq_nonneg p.1 p.2)) (sobolevDensity_nonneg s q p.2)

theorem sobolevTranslationAverageIntegrand_le (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) :
    sobolevTranslationAverageIntegrand s N q p ≤
      4 * translationWeight N p.1 * sobolevDensity s q p.2 := by
  simpa only [sobolevTranslationAverageIntegrand, mul_comm (translationWeight N p.1) 4] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (translationPhaseSq_le_four p.1 p.2)
        (translationWeight_nonneg N hN p.1)) (sobolevDensity_nonneg s q p.2)

/-- The product majorant proves absolute integrability before Fubini. -/
theorem integrable_sobolevTranslationAverageIntegrand (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (sobolevTranslationAverageIntegrand s N q) (volume.prod volume) :=
  (((integrable_translationWeight N hN).const_mul 4).mul_prod
    (integrable_sobolevDensity s q)).mono_nonneg
    (continuous_sobolevTranslationAverageIntegrand s N q).aestronglyMeasurable
    (ae_of_all _ (sobolevTranslationAverageIntegrand_nonneg s N hN q))
    (ae_of_all _ (sobolevTranslationAverageIntegrand_le s N hN q))

theorem integral_sobolevTranslationAverageIntegrand_frequency (s N : ℝ)
    (q : SchwartzMap ℝ ℝ) (h : ℝ) :
    (∫ ξ : ℝ, sobolevTranslationAverageIntegrand s N q (h, ξ)) =
      translationWeight N h * ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 := by
  simp only [sobolevTranslationAverageIntegrand, mul_assoc, integral_const_mul,
    ← norm_sobolev_translate_sub_sq]

theorem integral_sobolevTranslationAverageIntegrand_translation (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    (∫ h : ℝ, sobolevTranslationAverageIntegrand s N q (h, ξ)) =
      (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * sobolevDensity s q ξ := by
  simp only [sobolevTranslationAverageIntegrand, integral_mul_const,
    integral_translationWeight_phaseSq N hN ξ]

theorem integrable_sobolev_translationWeight_norm_sq (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (fun h : ℝ => translationWeight N h *
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2) := by
  simpa only [integral_sobolevTranslationAverageIntegrand_frequency] using
    (integrable_sobolevTranslationAverageIntegrand s N hN q).integral_prod_left

theorem integrable_phaseAverage_sobolevDensity (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * sobolevDensity s q ξ) := by
  simpa only [integral_sobolevTranslationAverageIntegrand_translation s N hN q] using
    (integrable_sobolevTranslationAverageIntegrand s N hN q).integral_prod_right

/-- Fubini identifies the translation average with the frequency detector. -/
theorem integral_sobolev_translationWeight_norm_sq (s N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) :
    (∫ h : ℝ, translationWeight N h *
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2) =
      ∫ ξ : ℝ, (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * sobolevDensity s q ξ := by
  simpa only [integral_sobolevTranslationAverageIntegrand_frequency,
    integral_sobolevTranslationAverageIntegrand_translation s N hN q] using
    integral_integral_swap (f := fun h ξ : ℝ => sobolevTranslationAverageIntegrand s N q (h, ξ))
      (integrable_sobolevTranslationAverageIntegrand s N hN q)

theorem sobolevTail_le_translationAverage (s N : ℝ) (hN : 0 < N) (q : SchwartzMap ℝ ℝ) :
    sobolevTail s N q ≤ ∫ h : ℝ, translationWeight N h *
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 :=
  ((setIntegral_mono_on (integrable_sobolevDensity s q).integrableOn
    (integrable_phaseAverage_sobolevDensity s N hN q).integrableOn (measurableSet_fourierTail N)
    (fun ξ hξ => le_mul_of_one_le_left (sobolevDensity_nonneg s q ξ)
      (one_le_phaseAverage N hN ξ hξ))).trans
    (setIntegral_le_integral (integrable_phaseAverage_sobolevDensity s N hN q)
      (ae_of_all _ (fun ξ => mul_nonneg (by positivity) (sobolevDensity_nonneg s q ξ))))).trans_eq
    (integral_sobolev_translationWeight_norm_sq s N hN q).symm

theorem sobolev_norm_translate_sub_sq_le_four_bound (s h B : ℝ) (q : SchwartzMap ℝ ℝ)
    (hq : ‖schwartzToSobolevReal s q‖ ≤ B) :
    ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤ 4 * B ^ 2 := by
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sobolev_translate_sub_le s h q).trans
      (mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 by norm_num))) 2

theorem sobolevTail_le_of_translate_bound (s N : ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ)
    (B a : ℝ) (ha : 0 ≤ a) (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToSobolevReal s q‖ ≤ B)
    (hsmall : ∀ h : ℝ, |h| < δ →
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤ a) :
    sobolevTail s N q ≤ a + 4 * B ^ 2 * Real.exp (-N * δ) := by
  have hm : MeasurableSet {h : ℝ | δ ≤ |h|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hi := (integrable_translationWeight N hN).indicator hm
  have hb : ∀ h : ℝ, translationWeight N h *
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤
      a * translationWeight N h +
        (4 * B ^ 2) * {h : ℝ | δ ≤ |h|}.indicator (translationWeight N) h := fun h => by
    by_cases hfar : δ ≤ |h|
    · simpa only [indicator_of_mem (show h ∈ {h : ℝ | δ ≤ |h|} from hfar), mul_comm] using
        (mul_le_mul_of_nonneg_right (sobolev_norm_translate_sub_sq_le_four_bound s h B q hq)
          (translationWeight_nonneg N hN h)).trans
          (le_add_of_nonneg_left (mul_nonneg ha (translationWeight_nonneg N hN h)))
    · simpa only [indicator_of_notMem (show h ∉ {h : ℝ | δ ≤ |h|} from hfar),
        mul_zero, zero_mul, add_zero, mul_comm] using
        mul_le_mul_of_nonneg_left (hsmall h (not_le.mp hfar)) (translationWeight_nonneg N hN h)
  have hineq := integral_mono (integrable_sobolev_translationWeight_norm_sq s N hN q)
    (((integrable_translationWeight N hN).const_mul a).add (hi.const_mul (4 * B ^ 2))) hb
  simp only [Pi.add_apply, integral_add ((integrable_translationWeight N hN).const_mul a)
    (hi.const_mul (4 * B ^ 2)), integral_const_mul, integral_indicator hm,
    integral_translationWeight N hN, integral_translationWeight_abs_ge N hN δ hδ, mul_one] at hineq
  exact (sobolevTail_le_translationAverage s N hN q).trans hineq

theorem sobolevSpatialEquicontinuous_of_uniformSobolevTailDecay (s : ℝ)
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToSobolevReal s q‖ ≤ B)
    (htail : UniformSobolevTailDecay s F) : SobolevSpatialEquicontinuous s F := by
  intro ε hε
  obtain ⟨N, hN, htailN⟩ := htail (ε ^ 2 / 8) (by positivity)
  have hc : Continuous (fun h : ℝ => h ^ 2 * N ^ 2 * B ^ 2) := by fun_prop
  have he : ∀ᶠ h : ℝ in 𝓝 0, h ^ 2 * N ^ 2 * B ^ 2 < ε ^ 2 / 2 :=
    hc.continuousAt.eventually_lt_const (by simpa using (show (0 : ℝ) < ε ^ 2 / 2 by positivity))
  obtain ⟨δ, hδ, hlow⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun q hq h hh => ?_⟩
  have hlowh := hlow (show dist h 0 < δ by simpa only [Real.dist_eq, sub_zero] using hh)
  have hn := sobolev_norm_translate_sub_sq_le_bound s h N B (le_trans zero_le_one hN) q (hbound q hq)
  nlinarith [htailN N le_rfl q hq,
    norm_nonneg (schwartzToSobolevReal s (schwartzTranslate h q - q))]

theorem uniformSobolevTailDecay_of_sobolevSpatialEquicontinuous (s : ℝ)
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToSobolevReal s q‖ ≤ B)
    (heq : SobolevSpatialEquicontinuous s F) : UniformSobolevTailDecay s F := by
  intro η hη
  obtain ⟨δ, hδ, hsmall⟩ := heq (Real.sqrt (η / 2)) (Real.sqrt_pos.mpr (half_pos hη))
  have hlim : Tendsto (fun N : ℝ => 4 * B ^ 2 * Real.exp (-N * δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hδ)).const_mul (4 * B ^ 2)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 L, le_max_left _ _, fun N hN q hq => ?_⟩
  have hlocal : ∀ h : ℝ, |h| < δ →
      ‖schwartzToSobolevReal s (schwartzTranslate h q - q)‖ ^ 2 ≤ η / 2 := fun h hh => by
    nlinarith [hsmall q hq h hh, Real.sq_sqrt (half_pos hη).le,
      norm_nonneg (schwartzToSobolevReal s (schwartzTranslate h q - q))]
  have hestimate := sobolevTail_le_of_translate_bound s N
    (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN)) δ hδ B (η / 2)
    (half_pos hη).le q (hbound q hq) hlocal
  linarith [hL N ((le_max_right _ _).trans hN)]

/-- S3-07: the Fourier-tail criterion in every real Sobolev exponent. -/
theorem sobolevSpatialEquicontinuous_iff_uniformSobolevTailDecay (s : ℝ)
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToSobolevReal s q‖ ≤ B) :
    SobolevSpatialEquicontinuous s F ↔ UniformSobolevTailDecay s F :=
  ⟨uniformSobolevTailDecay_of_sobolevSpatialEquicontinuous s F B hbound,
    sobolevSpatialEquicontinuous_of_uniformSobolevTailDecay s F B hbound⟩

end KdV
