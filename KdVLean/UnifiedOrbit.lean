import KdVLean.Stage4.MainOrbit
import KdVLean.SobolevFourierTails

/-!
# A common Sobolev interface for Stages 1--4

All public conclusions below use the project norm with squared Fourier weight
`(1 + ξ^2)^s`.  Stage 4 retains its original shifted norm internally.  The
comparison constants are transferred explicitly, without changing any audited
stage statement.  The common orbit radius is chosen before the initial family,
the supplied solutions, and any equicontinuity hypothesis.

These theorems concern supplied global Schwartz solutions.  They do not assert
existence, uniqueness, or an extension of the flow to rough initial data.
-/

noncomputable section

open Set

namespace KdV

open Stage4

/-- Changing the fixed positive Sobolev shift preserves uniform spatial
equicontinuity, for every real exponent. No boundedness hypothesis is needed. -/
theorem sobolevSpatialEquicontinuous_iff_stage4_smallTranslations
    (s : ℝ) (S : Set Profile) :
    SobolevSpatialEquicontinuous s S ↔ smallTranslations s S := by
  let l : ℝ := min 1 ((4 : ℝ) ^ s)
  let u : ℝ := max 1 ((4 : ℝ) ^ s)
  have hl : 0 < l := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) s)
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl' : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hu' : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h (ε / Real.sqrt u) (div_pos hε hu')
    refine ⟨δ, hδ, fun p hp a ha => ?_⟩
    exact (stage4_norm_comparison s _).2.trans_lt
      ((mul_comm (Real.sqrt u) _).trans_lt
        ((lt_div_iff₀ hu').mp (hd p hp a ha)))
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h (Real.sqrt l * ε) (mul_pos hl' hε)
    exact ⟨δ, hδ, fun p hp a ha => lt_of_mul_lt_mul_left
      ((stage4_norm_comparison s _).1.trans_lt (hd p hp a ha)) hl'.le⟩

/-- The standard and Stage 4 uniform Fourier-tail conditions are equivalent
for every real exponent, with the same frequency cutoffs after rescaling the
tolerance. No boundedness hypothesis is needed. -/
theorem uniformSobolevTailDecay_iff_stage4_smallTails
    (s : ℝ) (S : Set Profile) :
    UniformSobolevTailDecay s S ↔ smallTails s S := by
  let l : ℝ := min 1 ((4 : ℝ) ^ s)
  let u : ℝ := max 1 ((4 : ℝ) ^ s)
  have hl : 0 < l := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) s)
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · intro h ε hε
    obtain ⟨N, hN, hn⟩ := h (ε / u) (div_pos hε hu)
    exact ⟨N, hN, fun K hK p hp => (WeightConversion.tail s K p).2.trans_lt
      ((mul_comm u _).trans_lt ((lt_div_iff₀ hu).mp (hn K hK p hp)))⟩
  · intro h ε hε
    obtain ⟨N, hN, hn⟩ := h (l * ε) (mul_pos hl hε)
    exact ⟨N, hN, fun K hK p hp => lt_of_mul_lt_mul_left
      ((WeightConversion.tail s K p).1.trans_lt (hn K hK p hp)) hl.le⟩

/-- At nonnegative order the standard norm is bounded by the Stage 4 norm. -/
theorem sobolev_norm_le_stage4_norm (s : ℝ) (hs : 0 ≤ s) (p : Profile) :
    ‖schwartzToSobolevReal s p‖ ≤ norm4 s p := by
  have hw : (1 : ℝ) ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
  simpa only [min_eq_left hw, Real.sqrt_one, one_mul] using
    (stage4_norm_comparison s p).1

/-- The supplied H¹ time derivative gives continuity in every lower Sobolev
norm. The comparison is applied to differences of Schwartz slices. -/
theorem continuous_schwartzSolution_sobolev_of_le_one
    (s : ℝ) (hs : s ≤ 1) (q : ℝ → Profile) (hq : IsSchwartzSolution univ q) :
    Continuous (fun t : ℝ => schwartzToSobolevReal s (q t)) := by
  have hc : Continuous (fun t : ℝ => schwartzToHOne (q t)) :=
    continuous_iff_continuousAt.mpr
      (fun t => (SchwartzSolution.hasDerivAt_hOne hq (mem_univ t)).continuousAt)
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hnorm := norm_sobolev_mono s 1 hs (q t - q t₀)
  have hdist : dist (schwartzToSobolevReal s (q t)) (schwartzToSobolevReal s (q t₀)) ≤
      dist (schwartzToHOne (q t)) (schwartzToHOne (q t₀)) := by
    simpa only [dist_eq_norm, map_sub] using hnorm
  exact hdist.trans_lt (hd ht)

/-- Stage 4 in the standard project norm. Its initial shifted radius is
`sqrt (max 1 (4^s)) * M`; the orbit radius is still independent of the family
and of initial equicontinuity. -/
theorem stage4_standard_bounded_spatialEquicontinuous_orbit :
    ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Set Profile) (q : Family),
        (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) →
        (∀ q₀ ∈ S, q q₀ 0 = q₀) →
        (∀ q₀ ∈ S, ‖schwartzToSobolevReal s q₀‖ ≤ M) →
        (∀ q₀ ∈ S, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ B) ∧
        (SobolevSpatialEquicontinuous s S →
          UniformSobolevTailDecay s (schwartzOrbit S q) ∧
          SobolevSpatialEquicontinuous s (schwartzOrbit S q)) ∧
        (∀ q₀ ∈ S, Continuous (fun t : ℝ => schwartzToSobolevReal s (q q₀ t))) := by
  intro s hs M hM
  let c : ℝ := Real.sqrt (max 1 ((4 : ℝ) ^ s))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨B, hB, hstage⟩ :=
    stage4_bounded_spatialEquicontinuous_orbit s hs (c * M) (mul_nonneg hc hM)
  refine ⟨B, hB, ?_⟩
  intro S q hsol hi hm
  have hm4 : ∀ q₀ ∈ S, norm4 s q₀ ≤ c * M := fun p hp =>
    (stage4_norm_comparison s p).2.trans (mul_le_mul_of_nonneg_left (hm p hp) hc)
  obtain ⟨hbound, heq, hcont⟩ := hstage S q hsol hi hm4
  refine ⟨fun p hp t => (sobolev_norm_le_stage4_norm s hs _).trans (hbound p hp t),
    ?_, hcont⟩
  intro he
  obtain ⟨ht, hx⟩ := heq ((sobolevSpatialEquicontinuous_iff_stage4_smallTranslations s S).mp he)
  exact ⟨(uniformSobolevTailDecay_iff_stage4_smallTails s _).mpr ht,
    (sobolevSpatialEquicontinuous_iff_stage4_smallTranslations s _).mpr hx⟩

/-- The negative-order common radius is chosen before the family or solution.
Initial spatial equicontinuity is not a hypothesis of this bound. -/
theorem negative_standard_orbit_bound
    (s : ℝ) (hs : -1 ≤ s) (hs0 : s < 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Set Profile) (q : Family),
      (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) →
      (∀ q₀ ∈ S, q q₀ 0 = q₀) →
      (∀ q₀ ∈ S, ‖schwartzToSobolevReal s q₀‖ ≤ M) →
      ∀ q₀ ∈ S, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ B := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · refine ⟨orbitBound M, orbitBound_nonneg M hM, ?_⟩
    intro S q hsol hi hm p hp t
    exact solution_norm_le M hM (hsol p hp)
      (by simpa only [hi p hp] using hm p hp) t
  · exact ⟨sobolevOrbitBound s M, sobolevOrbitBound_nonneg s M hM,
      fun S q hsol hi hm => sobolev_family_norm_le s hs' hs0 S M hM q hsol hi hm⟩

/-- The assembled Stages 1--4 theorem in one Sobolev normalization.

For each `s ≥ -1` and radius `M`, one radius `B` bounds every supplied global
Schwartz KdV family at every real time. Initial spatial equicontinuity additionally
implies a common Fourier-tail modulus and a common spatial-translation modulus
on the full orbit. Every individual trajectory is continuous in `H^s`.
-/
theorem unified_bounded_spatialEquicontinuous_orbit :
    ∀ s : ℝ, -1 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Set Profile) (q : Family),
        (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) →
        (∀ q₀ ∈ S, q q₀ 0 = q₀) →
        (∀ q₀ ∈ S, ‖schwartzToSobolevReal s q₀‖ ≤ M) →
        (∀ q₀ ∈ S, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ B) ∧
        (SobolevSpatialEquicontinuous s S →
          UniformSobolevTailDecay s (schwartzOrbit S q) ∧
          SobolevSpatialEquicontinuous s (schwartzOrbit S q)) ∧
        (∀ q₀ ∈ S, Continuous (fun t : ℝ => schwartzToSobolevReal s (q q₀ t))) := by
  intro s hs M hM
  by_cases hs0 : 0 ≤ s
  · exact stage4_standard_bounded_spatialEquicontinuous_orbit s hs0 M hM
  have hsneg : s < 0 := lt_of_not_ge hs0
  obtain ⟨B, hB, hbound⟩ := negative_standard_orbit_bound s hs hsneg M hM
  refine ⟨B, hB, ?_⟩
  intro S q hsol hi hm
  have hb := hbound S q hsol hi hm
  refine ⟨hb, ?_, fun p hp => continuous_schwartzSolution_sobolev_of_le_one s
    (hsneg.le.trans zero_le_one) (q p) (hsol p hp)⟩
  intro he
  obtain ⟨_, _, _, _, heOrbit⟩ :=
    stage3_bounded_spatialEquicontinuous_orbit s hs hsneg S M hM q hsol hi hm he
  have hbOrbit : ∀ p ∈ schwartzOrbit S q, ‖schwartzToSobolevReal s p‖ ≤ B := by
    rintro p ⟨p₀, hp₀, t, rfl⟩
    exact hb p₀ hp₀ t
  exact ⟨(sobolevSpatialEquicontinuous_iff_uniformSobolevTailDecay s _ B hbOrbit).mp heOrbit,
    heOrbit⟩

end KdV
