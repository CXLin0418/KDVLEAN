import KdVLean.HMinusOneOrbitBounds
import KdVLean.AlphaEquicontinuity

/-! S2-07: bounded and spatially equicontinuous orbits of supplied global Schwartz KdV solutions. -/

noncomputable section

open Set Filter
open scoped Topology

namespace KdV

/-- The tail at every real time is controlled by the initial alpha at the same parameter. -/
theorem solution_fourierTail_le_initial_alpha (Q : Set (SchwartzMap ℝ ℝ)) (M κ : ℝ)
    (hκ : 0 < κ) (hlarge : initialKappa M ≤ κ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (q₀ : SchwartzMap ℝ ℝ) (hq₀ : q₀ ∈ Q) (t : ℝ) :
    fourierTail κ (q q₀ t) ≤ 15 * κ * alpha κ hκ (schwartzToHMinusOne q₀) := by
  have hb := global_family_hsNorm_and_alpha Q M κ hκ hlarge q hsol hinit hbound q₀ hq₀ t
  rw [← hb.2.2]
  exact fourierTail_le_fifteen_mul_alpha_of_hsNorm_le_third κ hκ (q q₀ t)
    (by nlinarith [hb.1, hb.2.1])

/-- Conservation transfers the same uniform alpha decay to the entire orbit family. -/
theorem uniformAlphaDecay_schwartzOrbit (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (hdecay : UniformAlphaDecay Q M) : UniformAlphaDecay (schwartzOrbit Q q) M := by
  intro ε hε
  obtain ⟨Λ, hΛ, hα⟩ := hdecay ε hε
  refine ⟨Λ, hΛ, fun κ hκ hκΛ p hp => ?_⟩
  obtain ⟨q₀, hq₀, t, rfl⟩ := hp
  simpa only [(global_family_hsNorm_and_alpha Q M κ hκ (hΛ.trans hκΛ)
    q hsol hinit hbound q₀ hq₀ t).2.2] using hα κ hκ hκΛ q₀ hq₀

/-- One initial-data cutoff controls the Fourier tails of all supplied orbits at all real times. -/
theorem uniformFourierTailDecay_schwartzOrbit (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (hdecay : UniformAlphaDecay Q M) : UniformFourierTailDecay (schwartzOrbit Q q) := by
  intro η hη
  obtain ⟨Λ, hΛ, hα⟩ := hdecay (η / 15) (by positivity)
  refine ⟨Λ, (one_le_initialKappa M).trans hΛ, fun N hN p hp => ?_⟩
  obtain ⟨q₀, hq₀, t, rfl⟩ := hp
  have hNpos : 0 < N := (initialKappa_pos M).trans_le (hΛ.trans hN)
  nlinarith only [solution_fourierTail_le_initial_alpha Q M N hNpos (hΛ.trans hN)
    q hsol hinit hbound q₀ hq₀ t,
    le_abs_self (N * alpha N hNpos (schwartzToHMinusOne q₀)), hα N hNpos hN q₀ hq₀]

/-- The orbit bound and conserved Fourier-tail control give one spatial modulus for all times. -/
theorem spatialEquicontinuous_schwartzOrbit (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (hM : 0 ≤ M) (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (heq : SpatialEquicontinuous Q) : SpatialEquicontinuous (schwartzOrbit Q q) :=
  spatialEquicontinuous_of_uniformFourierTailDecay (schwartzOrbit Q q) (orbitBound M)
    (schwartzOrbit_norm_le Q M hM q hsol hinit hbound)
    (uniformFourierTailDecay_schwartzOrbit Q M q hsol hinit hbound
      ((spatialEquicontinuous_iff_uniformAlphaDecay Q M hbound).mp heq))

/-- Stage 2 endpoint: the full family of supplied global Schwartz KdV orbits is bounded
and spatially equicontinuous. All-time admissibility is a proved input, not a hypothesis. -/
theorem stage2_bounded_spatialEquicontinuous_orbit (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (hM : 0 ≤ M) (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (heq : SpatialEquicontinuous Q) :
    (∀ q₀ ∈ Q, ∀ t : ℝ, ‖schwartzToHMinusOne (q q₀ t)‖ ≤ orbitBound M) ∧
      Bornology.IsBounded (schwartzToHMinusOne '' schwartzOrbit Q q) ∧
      SpatialEquicontinuous (schwartzOrbit Q q) :=
  ⟨fun q₀ hq₀ t => schwartzOrbit_norm_le Q M hM q hsol hinit hbound
      (q q₀ t) ⟨q₀, hq₀, t, rfl⟩,
    isBounded_schwartzOrbit Q M hM q hsol hinit hbound,
    spatialEquicontinuous_schwartzOrbit Q M hM q hsol hinit hbound heq⟩

/-- The endpoint's translation conclusion with the uniform quantifier order fully explicit. -/
theorem solution_family_uniform_translation_bound (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (hM : 0 ≤ M) (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M)
    (heq : SpatialEquicontinuous Q) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q₀ ∈ Q, ∀ t h : ℝ, |h| < δ →
      ‖schwartzToHMinusOne (schwartzTranslate h (q q₀ t) - q q₀ t)‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := spatialEquicontinuous_schwartzOrbit Q M hM q hsol hinit hbound heq ε hε
  exact ⟨δ, hδ, fun q₀ hq₀ t h hh => ht (q q₀ t) ⟨q₀, hq₀, t, rfl⟩ h hh⟩

/-- A single Schwartz profile is spatially equicontinuous by the inherited translation derivative. -/
theorem spatialEquicontinuous_singleton (q : SchwartzMap ℝ ℝ) :
    SpatialEquicontinuous {q} := by
  intro ε hε
  have hc : ContinuousAt (fun h : ℝ => ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖) 0 := by
    simpa only [map_sub, Pi.sub_apply] using
      ((hasDerivAt_translate_hminusOne q).continuousAt.sub continuousAt_const).norm
  have he : ∀ᶠ h : ℝ in 𝓝 0, ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ < ε :=
    hc.eventually_lt_const (by simpa only [schwartzTranslate_zero, sub_self, map_zero,
      norm_zero] using hε)
  obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun p hp h hh => ?_⟩
  simpa only [mem_singleton_iff.mp hp] using
    ht (show dist h 0 < δ by simpa only [Real.dist_eq, sub_zero] using hh)

/-- For a singleton initial family with its supplied trajectory, the orbit set is exactly its range. -/
theorem schwartzOrbit_singleton_const (q₀ : SchwartzMap ℝ ℝ) (q : ℝ → SchwartzMap ℝ ℝ) :
    schwartzOrbit {q₀} (fun _ => q) = range q := by
  ext p
  simp [schwartzOrbit]

/-- Stage 2 single-orbit corollary for one supplied global solution and its initial-value identity. -/
theorem singleOrbit_bounded_spatialEquicontinuous (q₀ : SchwartzMap ℝ ℝ)
    (q : ℝ → SchwartzMap ℝ ℝ) (hsol : IsSchwartzSolution univ q) (hinit : q 0 = q₀) :
    (∀ t : ℝ, ‖schwartzToHMinusOne (q t)‖ ≤ orbitBound ‖schwartzToHMinusOne q₀‖) ∧
      Bornology.IsBounded (schwartzToHMinusOne '' range q) ∧
      SpatialEquicontinuous (range q) := by
  have hf := stage2_bounded_spatialEquicontinuous_orbit {q₀} ‖schwartzToHMinusOne q₀‖
    (norm_nonneg _) (fun _ => q) (fun _ _ => hsol)
    (fun p hp => hinit.trans (mem_singleton_iff.mp hp).symm)
    (fun p hp => (congrArg (fun r => ‖schwartzToHMinusOne r‖) (mem_singleton_iff.mp hp)).le)
    (spatialEquicontinuous_singleton q₀)
  simpa only [schwartzOrbit_singleton_const] using
    And.intro (hf.1 q₀ (mem_singleton q₀)) hf.2

end KdV
