import KdVLean.HMinusOneFourierTails

/-! S2-05: spatial equicontinuity and uniform Fourier tails for bounded Schwartz families. -/

noncomputable section

open Set Filter
open scoped Topology

namespace KdV

/-- Spatial translations tend to the identity uniformly over the indicated family. -/
def SpatialEquicontinuous (F : Set (SchwartzMap ℝ ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ F, ∀ h : ℝ, |h| < δ →
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ < ε

/-- The weighted Fourier tails tend to zero with one cutoff for the entire family. -/
def UniformFourierTailDecay (F : Set (SchwartzMap ℝ ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ q ∈ F,
    fourierTail N q < η

/-- Uniform Fourier tails imply spatial equicontinuity under a common norm bound. -/
theorem spatialEquicontinuous_of_uniformFourierTailDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B)
    (htail : UniformFourierTailDecay F) : SpatialEquicontinuous F := by
  intro ε hε
  obtain ⟨N, hN, htailN⟩ := htail (ε ^ 2 / 8) (by positivity)
  have hc : Continuous (fun h : ℝ => h ^ 2 * N ^ 2 * B ^ 2) := by fun_prop
  have he : ∀ᶠ h : ℝ in 𝓝 0, h ^ 2 * N ^ 2 * B ^ 2 < ε ^ 2 / 2 :=
    hc.continuousAt.eventually_lt_const (by simpa using (show (0 : ℝ) < ε ^ 2 / 2 by positivity))
  obtain ⟨δ, hδ, hlow⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun q hq h hh => ?_⟩
  have hlowh := hlow (show dist h 0 < δ by simpa only [Real.dist_eq, sub_zero] using hh)
  have hn := norm_translate_sub_sq_le_bound h N B (le_trans zero_le_one hN) q (hbound q hq)
  nlinarith [htailN N le_rfl q hq, norm_nonneg (schwartzToHMinusOne (schwartzTranslate h q - q))]

/-- Exponential averaging turns family equicontinuity into uniform Fourier tails. -/
theorem uniformFourierTailDecay_of_spatialEquicontinuous
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B)
    (heq : SpatialEquicontinuous F) : UniformFourierTailDecay F := by
  intro η hη
  obtain ⟨δ, hδ, hsmall⟩ := heq (Real.sqrt (η / 2)) (Real.sqrt_pos.mpr (half_pos hη))
  have hlim : Tendsto (fun N : ℝ => 4 * B ^ 2 * Real.exp (-N * δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hδ)).const_mul (4 * B ^ 2)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 L, le_max_left _ _, fun N hN q hq => ?_⟩
  have hlocal : ∀ h : ℝ, |h| < δ →
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤ η / 2 := fun h hh => by
    nlinarith [hsmall q hq h hh, Real.sq_sqrt (half_pos hη).le,
      norm_nonneg (schwartzToHMinusOne (schwartzTranslate h q - q))]
  have hestimate := fourierTail_le_of_translate_bound N
    (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN)) δ hδ B (η / 2)
    (half_pos hη).le q (hbound q hq) hlocal
  linarith [hL N ((le_max_right _ _).trans hN)]

/-- S2-05: on any norm-bounded Schwartz family, spatial equicontinuity is equivalent
 to uniform decay of the weighted Fourier tails. -/
theorem spatialEquicontinuous_iff_uniformFourierTailDecay
    (F : Set (SchwartzMap ℝ ℝ)) (B : ℝ)
    (hbound : ∀ q ∈ F, ‖schwartzToHMinusOne q‖ ≤ B) :
    SpatialEquicontinuous F ↔ UniformFourierTailDecay F :=
  ⟨uniformFourierTailDecay_of_spatialEquicontinuous F B hbound,
    spatialEquicontinuous_of_uniformFourierTailDecay F B hbound⟩

end KdV
