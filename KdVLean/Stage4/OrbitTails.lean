import KdVLean.Stage4.OrbitBound
import KdVLean.Stage4.IntegerOrbitTails
import KdVLean.Stage4.FractionalOrbitTails

/-! All-time uniform Fourier tails at every nonnegative Sobolev order. -/
noncomputable section
open Set
namespace KdV
open Stage4

/-- One common tail modulus on the full orbit for every nonnegative real exponent. -/
theorem stage4_orbit_tails :
  ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, 0 ≤ M → ∀ (S : Set Profile) (q : Family),
    (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
    (∀ q₀ ∈ S, norm4 s q₀ ≤ M) → smallTails s S → smallTails s (schwartzOrbit S q) := by
  intro s hs M hM S q hsol hi hm initial
  by_cases hb : s < 1
  · exact stage4_base_orbit_tails s hs hb M hM S q hsol hi hm initial
  obtain ⟨n,hn,heq | ⟨hl,hh⟩⟩ := stage4_upper_order_cases s (le_of_not_gt hb)
  · subst s
    obtain ⟨_,_,h⟩ := stage4_integer_orbit_tails n hn M hM
    exact (h S q hsol hi hm).2 initial
  · obtain ⟨_,_,h⟩ := stage4_fractional_orbit_tails n hn M hM
    exact (h s hl hh S q hsol hi hm).2 initial

end KdV
