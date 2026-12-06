import KdVLean.Stage5.TimeContinuity

/-! Orbital bounds, spatial equicontinuity and time continuity for smooth periodic KdV solutions. -/

noncomputable section
namespace KdV.Stage5

/-- For each real s ≥ −1 the radius is uniform over every supplied family and every time. -/
theorem periodic_bounded_spatialEquicontinuous_orbit :
  ∀ s : ℝ, -1 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) →
      (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) →
      (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) ∧
      (SpatialEquicontinuous s Q →
        UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q)) ∧
      (∀ u ∈ Q, Continuous (fun t : ℝ => toSobolev s (q u t))) := by
  intro s hs M hM
  obtain ⟨B,hB,hspatial⟩ := spatial_orbit_all_orders s hs M hM
  refine ⟨B,hB,?_⟩
  intro Q q hsol hi hm
  obtain ⟨bound,tails⟩ := hspatial Q q hsol hi hm
  exact ⟨bound,tails,fun u hu => continuous_periodic_solution s hs (q u) (hsol u hu)⟩

end KdV.Stage5
