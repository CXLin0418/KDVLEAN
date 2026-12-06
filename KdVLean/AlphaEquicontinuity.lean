import KdVLean.AlphaComparison
import KdVLean.SandwichNormComparison
import KdVLean.HMinusOneEquicontinuity

/-! S2-06: the large-parameter alpha criterion, independent of evolution estimates. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

/-- The resolvent-weighted spectral energy in the project's angular Fourier normalization. -/
def spectralEnergy (κ : ℝ) (q : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ ξ : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2)

/-- The spectral density is integrable at every positive parameter. -/
theorem integrable_spectralEnergy_density (κ : ℝ) (hκ : 0 < κ) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) :=
  integrable_schwartz_resolvent_norm κ hκ (schwartzComplexify q)

/-- Formula (6.1): the actual spectral integral equals kappa times the squared HS norm. -/
theorem spectralEnergy_eq_mul_hsNorm_sq (κ : ℝ) (hκ : 0 < κ) (q : SchwartzMap ℝ ℝ) :
    spectralEnergy κ q = κ * ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 := by
  rw [spectralEnergy, A_schwartz, sandwich_schwartz_hsNorm_sq, ← mul_assoc,
    mul_inv_cancel₀ hκ.ne', one_mul]

/-- The spectral energy is nonnegative. -/
theorem spectralEnergy_nonneg (κ : ℝ) (q : SchwartzMap ℝ ℝ) : 0 ≤ spectralEnergy κ q :=
  integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (by positivity)

/-- Formula (6.2): the spectral energy is bounded by the actual Sobolev norm. -/
theorem spectralEnergy_le_norm_sq (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (q : SchwartzMap ℝ ℝ) : spectralEnergy κ q ≤ ‖schwartzToHMinusOne q‖ ^ 2 := by
  have hi := mul_le_mul_of_nonneg_left
    (A_hsNorm_sq_le κ hκ hκ1 (schwartzToHMinusOne q)) hκ.le
  simpa only [← spectralEnergy_eq_mul_hsNorm_sq κ hκ q, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hκ.ne'] using hi

/-- Formula (6.3): bounded profiles are uniformly inside the comparison domain. -/
theorem A_hsNorm_lt_third_of_norm_le (B κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa B ≤ κ) (q : HMinusOne) (hq : ‖q‖ ≤ B) :
    ‖A κ hκ q‖ < 1 / 3 := by
  nlinarith [A_hsNorm_sq_lt_of_norm_le B κ hκ hlarge q hq, norm_nonneg (A κ hκ q)]

/-- The common threshold gives actual membership in the trace-series domain. -/
theorem mem_alphaDomain_of_norm_le (B κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa B ≤ κ) (q : HMinusOne) (hq : ‖q‖ ≤ B) :
    q ∈ alphaDomain κ hκ :=
  (mem_alphaDomain κ hκ q).mpr
    ((A_hsNorm_lt_third_of_norm_le B κ hκ hlarge q hq).trans (by norm_num))

/-- The original complex trace series is absolutely summable above the common threshold. -/
theorem alphaTraceTerm_norm_summable_of_norm_le (B κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa B ≤ κ) (q : HMinusOne) (hq : ‖q‖ ≤ B) :
    Summable (fun n => ‖alphaTraceTerm κ hκ n q‖) :=
  alphaTraceTerm_norm_summable κ hκ q (mem_alphaDomain_of_norm_le B κ hκ hlarge q hq)

/-- The pointwise spectral comparison needs only the proved HS smallness. -/
theorem mul_alpha_comparison_of_hsNorm_le_third (κ : ℝ) (hκ : 0 < κ)
    (q : SchwartzMap ℝ ℝ) (hsmall : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1 / 3) :
    spectralEnergy κ q / 3 ≤ κ * alpha κ hκ (schwartzToHMinusOne q) ∧
      κ * alpha κ hκ (schwartzToHMinusOne q) ≤ 2 * spectralEnergy κ q / 3 := by
  have hc := alpha_quadratic_comparison κ hκ (schwartzToHMinusOne q) hsmall
  rw [spectralEnergy_eq_mul_hsNorm_sq κ hκ q]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hc.1 hκ.le],
    by nlinarith only [mul_le_mul_of_nonneg_left hc.2 hκ.le]⟩

/-- Formula (6.4): the common bound gives the uniform spectral/alpha comparison. -/
theorem mul_alpha_comparison_of_norm_le (B κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa B ≤ κ) (q : SchwartzMap ℝ ℝ)
    (hq : ‖schwartzToHMinusOne q‖ ≤ B) :
    spectralEnergy κ q / 3 ≤ κ * alpha κ hκ (schwartzToHMinusOne q) ∧
      κ * alpha κ hκ (schwartzToHMinusOne q) ≤ 2 * spectralEnergy κ q / 3 :=
  mul_alpha_comparison_of_hsNorm_le_third κ hκ q
    (A_hsNorm_lt_third_of_norm_le B κ hκ hlarge _ hq).le

/-- Relate the two actual Fourier densities pointwise. -/
theorem spectralEnergy_density_eq_mul (κ : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) =
      ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) * schwartzFourierDensity q ξ := by
  dsimp [schwartzFourierDensity]
  field_simp [show 1 + ξ ^ 2 ≠ 0 by positivity]

/-- Integrability of the spectral multiplier times the Sobolev Fourier density. -/
theorem integrable_spectralMultiplier_density (κ : ℝ) (hκ : 0 < κ) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) *
      schwartzFourierDensity q ξ) := by
  simpa only [← spectralEnergy_density_eq_mul] using integrable_spectralEnergy_density κ hκ q

/-- The multiplier expression uses the same spectral integral. -/
theorem spectralEnergy_eq_integral_mul_density (κ : ℝ) (q : SchwartzMap ℝ ℝ) :
    spectralEnergy κ q = ∫ ξ : ℝ, ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) *
      schwartzFourierDensity q ξ :=
  integral_congr_ae (ae_of_all _ (spectralEnergy_density_eq_mul κ q))

/-- The spectral multiplier is bounded by one for kappa at least one. -/
theorem spectralMultiplier_le_one (κ : ℝ) (hκ1 : 1 ≤ κ) (ξ : ℝ) :
    (1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2) ≤ 1 := by
  apply (div_le_one (show 0 < ξ ^ 2 + 4 * κ ^ 2 by nlinarith [sq_nonneg ξ])).mpr
  nlinarith

/-- The low-frequency comparison retains the separate, fixed cutoff N. -/
theorem spectralMultiplier_le_low (κ : ℝ) (hκ : 0 < κ) (N ξ : ℝ) (hξ : |ξ| ≤ N) :
    (1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2) ≤ (1 + N ^ 2) / (4 * κ ^ 2) := by
  have hs : ξ ^ 2 ≤ N ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith [sq_nonneg ξ])

/-- The low/high-frequency estimate, before replacing the profile's norm by a family bound. -/
theorem spectralEnergy_le_split (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (N : ℝ) (q : SchwartzMap ℝ ℝ) :
    spectralEnergy κ q ≤ (1 + N ^ 2) / (4 * κ ^ 2) * ‖schwartzToHMinusOne q‖ ^ 2 +
      fourierTail N q := by
  rw [spectralEnergy_eq_integral_mul_density]
  simpa only [one_mul] using integral_mul_density_le_split q
    (fun ξ : ℝ => (1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) N ((1 + N ^ 2) / (4 * κ ^ 2))
    1 (by positivity) (integrable_spectralMultiplier_density κ hκ q)
    (fun ξ hξ => spectralMultiplier_le_low κ hκ N ξ hξ)
    (fun ξ _ => spectralMultiplier_le_one κ hκ1 ξ)

/-- Formula (6.5): the frequency split is uniform under a common norm bound. -/
theorem spectralEnergy_le_split_bound (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (N B : ℝ) (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToHMinusOne q‖ ≤ B) :
    spectralEnergy κ q ≤ (1 + N ^ 2) / (4 * κ ^ 2) * B ^ 2 + fourierTail N q :=
  (spectralEnergy_le_split κ hκ hκ1 N q).trans
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      (show 0 ≤ (1 + N ^ 2) / (4 * κ ^ 2) by positivity)) le_rfl)

/-- On the tail, five times the spectral multiplier dominates one. -/
theorem one_le_five_spectralMultiplier (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) (hξ : κ < |ξ|) :
    1 ≤ 5 * ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) := by
  have hs : κ ^ 2 ≤ ξ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hκ.le hξ.le 2
  rw [← mul_div_assoc, le_div_iff₀ (show 0 < ξ ^ 2 + 4 * κ ^ 2 by positivity)]
  linarith

/-- Formula (6.6): the spectral energy controls the actual strict-cutoff Fourier tail. -/
theorem fourierTail_le_five_spectralEnergy (κ : ℝ) (hκ : 0 < κ) (q : SchwartzMap ℝ ℝ) :
    fourierTail κ q ≤ 5 * spectralEnergy κ q := by
  rw [spectralEnergy_eq_integral_mul_density, ← integral_const_mul]
  have hi := (integrable_spectralMultiplier_density κ hκ q).const_mul (5 : ℝ)
  refine (setIntegral_mono_on (integrable_schwartzFourierDensity q).integrableOn
    hi.integrableOn (measurableSet_fourierTail κ) ?_).trans ?_
  · intro ξ hξ
    simpa only [mul_assoc] using le_mul_of_one_le_left (schwartzFourierDensity_nonneg q ξ)
      (one_le_five_spectralMultiplier κ hκ ξ hξ)
  · exact setIntegral_le_integral hi (ae_of_all _ fun ξ =>
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) (schwartzFourierDensity_nonneg q ξ)))

/-- Tail recovery combined with the pointwise alpha comparison, also usable on an evolved profile. -/
theorem fourierTail_le_fifteen_mul_alpha_of_hsNorm_le_third (κ : ℝ) (hκ : 0 < κ)
    (q : SchwartzMap ℝ ℝ) (hsmall : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1 / 3) :
    fourierTail κ q ≤ 15 * κ * alpha κ hκ (schwartzToHMinusOne q) := by
  nlinarith only [(mul_alpha_comparison_of_hsNorm_le_third κ hκ q hsmall).1,
    fourierTail_le_five_spectralEnergy κ hκ q]

/-- Formula (6.7): the same estimate holds uniformly above the norm-bound threshold. -/
theorem fourierTail_le_fifteen_mul_alpha_of_norm_le (B κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa B ≤ κ) (q : SchwartzMap ℝ ℝ)
    (hq : ‖schwartzToHMinusOne q‖ ≤ B) :
    fourierTail κ q ≤ 15 * κ * alpha κ hκ (schwartzToHMinusOne q) :=
  fourierTail_le_fifteen_mul_alpha_of_hsNorm_le_third κ hκ q
    (A_hsNorm_lt_third_of_norm_le B κ hκ hlarge _ hq).le

/-- Uniform spectral-energy decay with a threshold at least `initialKappa B`. -/
def UniformSpectralEnergyDecay (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Λ : ℝ, initialKappa B ≤ Λ ∧
    ∀ κ : ℝ, Λ ≤ κ → ∀ q ∈ F, spectralEnergy κ q < η

/-- Uniform decay of the absolute scaled alpha, above the same common threshold.
The positivity proof is explicit because the existing operator and alpha depend on it;
positivity already follows from `initialKappa B ≤ Λ ≤ κ`. -/
def UniformAlphaDecay (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, initialKappa B ≤ Λ ∧
    ∀ (κ : ℝ) (hκ : 0 < κ), Λ ≤ κ → ∀ q ∈ F,
      |κ * alpha κ hκ (schwartzToHMinusOne q)| < ε

/-- First choose a family Fourier cutoff, then increase the spectral parameter. -/
theorem uniformSpectralEnergyDecay_of_uniformFourierTailDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B)
    (htail : UniformFourierTailDecay F) : UniformSpectralEnergyDecay F B := by
  intro η hη
  obtain ⟨N, hN, htailN⟩ := htail (η / 2) (half_pos hη)
  refine ⟨max (initialKappa B) (1 + (1 + N ^ 2) * B ^ 2 / η), le_max_left _ _,
    fun κ hκΛ q hq => ?_⟩
  have hκ1 : 1 ≤ κ := (one_le_initialKappa B).trans ((le_max_left _ _).trans hκΛ)
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hC : (1 + N ^ 2) * B ^ 2 < κ * η :=
    (div_lt_iff₀ hη).mp (by linarith [(le_max_right _ _).trans hκΛ])
  have hlow : (1 + N ^ 2) / (4 * κ ^ 2) * B ^ 2 < η / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < 4 * κ ^ 2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show κ ≤ κ ^ 2 by nlinarith) hη.le,
      mul_nonneg (sq_nonneg κ) hη.le]
  linarith [spectralEnergy_le_split_bound κ hκ hκ1 N B q (hbound q hq),
    htailN N le_rfl q hq]

/-- Spectral-energy decay recovers uniform Fourier tails at the same real parameter. -/
theorem uniformFourierTailDecay_of_uniformSpectralEnergyDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ) (henergy : UniformSpectralEnergyDecay F B) :
    UniformFourierTailDecay F := by
  intro η hη
  obtain ⟨Λ, hΛ, hE⟩ := henergy (η / 5) (by positivity)
  refine ⟨Λ, (one_le_initialKappa B).trans hΛ, fun N hN q hq => ?_⟩
  linarith [fourierTail_le_five_spectralEnergy N
    ((initialKappa_pos B).trans_le (hΛ.trans hN)) q, hE N hN q hq]

/-- Formula (6.8): the two uniform spectral decay statements are equivalent. -/
theorem uniformFourierTailDecay_iff_uniformSpectralEnergyDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B) :
    UniformFourierTailDecay F ↔ UniformSpectralEnergyDecay F B :=
  ⟨uniformSpectralEnergyDecay_of_uniformFourierTailDecay F B hbound,
    uniformFourierTailDecay_of_uniformSpectralEnergyDecay F B⟩

/-- The upper comparison converts uniform spectral-energy decay to absolute scaled-alpha decay. -/
theorem uniformAlphaDecay_of_uniformSpectralEnergyDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B)
    (henergy : UniformSpectralEnergyDecay F B) : UniformAlphaDecay F B := by
  intro ε hε
  obtain ⟨Λ, hΛ, hE⟩ := henergy (3 * ε / 2) (by positivity)
  refine ⟨Λ, hΛ, fun κ hκ hκΛ q hq => ?_⟩
  have hc := mul_alpha_comparison_of_norm_le B κ hκ (hΛ.trans hκΛ) q (hbound q hq)
  rw [abs_of_nonneg ((div_nonneg (spectralEnergy_nonneg κ q)
    (show (0 : ℝ) ≤ 3 by norm_num)).trans hc.1)]
  linarith [hE κ hκΛ q hq]

/-- The lower comparison converts absolute scaled-alpha decay to spectral-energy decay. -/
theorem uniformSpectralEnergyDecay_of_uniformAlphaDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B)
    (halpha : UniformAlphaDecay F B) : UniformSpectralEnergyDecay F B := by
  intro η hη
  obtain ⟨Λ, hΛ, hα⟩ := halpha (η / 3) (by positivity)
  refine ⟨Λ, hΛ, fun κ hκΛ q hq => ?_⟩
  have hκ : 0 < κ := (initialKappa_pos B).trans_le (hΛ.trans hκΛ)
  linarith only [(mul_alpha_comparison_of_norm_le B κ hκ (hΛ.trans hκΛ) q (hbound q hq)).1,
    le_abs_self (κ * alpha κ hκ (schwartzToHMinusOne q)), hα κ hκ hκΛ q hq]

/-- Formula (6.9): the common comparison gives equivalence of the two uniform limits. -/
theorem uniformSpectralEnergyDecay_iff_uniformAlphaDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B) :
    UniformSpectralEnergyDecay F B ↔ UniformAlphaDecay F B :=
  ⟨uniformAlphaDecay_of_uniformSpectralEnergyDecay F B hbound,
    uniformSpectralEnergyDecay_of_uniformAlphaDecay F B hbound⟩

/-- S2-06: spatial equicontinuity is exactly uniform large-kappa decay of scaled alpha.
The only family hypothesis is a common H-minus-one norm bound. -/
theorem spatialEquicontinuous_iff_uniformAlphaDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B) :
    SpatialEquicontinuous F ↔ UniformAlphaDecay F B :=
  (spatialEquicontinuous_iff_uniformFourierTailDecay F B hbound).trans
    ((uniformFourierTailDecay_iff_uniformSpectralEnergyDecay F B hbound).trans
      (uniformSpectralEnergyDecay_iff_uniformAlphaDecay F B hbound))

end KdV
