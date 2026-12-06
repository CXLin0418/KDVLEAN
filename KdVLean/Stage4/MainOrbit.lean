import KdVLean.Stage4.OrbitEquicontinuity
import KdVLean.Stage4.TimeContinuity

/-! The direct trace-series Stage 4 family theorem. -/
noncomputable section
open Set
namespace KdV
open Stage4

/-- Nonnegative Sobolev bounds, spatial equicontinuity and time continuity from the direct trace series. -/
theorem stage4_bounded_spatialEquicontinuous_orbit :
  ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (S : Set Profile) (q : Family),
      (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
      (∀ q₀ ∈ S, norm4 s q₀ ≤ M) →
      (∀ q₀ ∈ S, ∀ t : ℝ, norm4 s (q q₀ t) ≤ B) ∧
      (smallTranslations s S → smallTails s (schwartzOrbit S q) ∧
        smallTranslations s (schwartzOrbit S q)) ∧
      (∀ q₀ ∈ S, Continuous (fun t : ℝ => schwartzToSobolevReal s (q q₀ t))) := by
  intro s hs M hM
  obtain ⟨B,hB,bound⟩ := stage4_orbit_bound s hs M hM
  refine ⟨B,hB,?_⟩
  intro S q hsol hi hm
  exact ⟨bound S q hsol hi hm,
    stage4_orbit_equicontinuity s hs M hM S q hsol hi hm,
    fun p hp => (stage4_continuous_solution s hs (q p) (hsol p hp)).1⟩

end KdV
