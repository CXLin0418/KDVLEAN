import KdVLean.Stage4.SourceNotation

/-! Uniform cutoffs obtained from a two-parameter tail estimate. -/
noncomputable section
open Filter Set
open scoped Topology
namespace KdV
open Stage4

/-- An arbitrary initial cutoff precedes the large orbital cutoff and both precede the member. -/
theorem stage4_smallTails_of_split (s c C K₀ : ℝ) (hc : 0 < c) (hC : 0 < C) (hK₀ : 1 ≤ K₀)
    (S : Set Profile) (q : Family) (err : ℝ → ℝ → ℝ)
    (decay : ∀ R : ℝ, 1 ≤ R → Tendsto (err R) atTop (𝓝 0))
    (bound : ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, K₀ ≤ K → ∀ p ∈ S, ∀ t : ℝ,
      c * tail4 s K (q p t) ≤ err R K + C * tail4 s R p)
    (initial : smallTails s S) : smallTails s (schwartzOrbit S q) := by
  intro ε hε
  let η := c*ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R,hR,hinit⟩ := initial (η/C) (div_pos hη hC)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((decay R hR).eventually_lt_const hη)
  refine ⟨max K₀ L, hK₀.trans (le_max_left _ _), ?_⟩
  intro K hk z hz
  obtain ⟨p,hp,t,rfl⟩ := hz
  have h := bound R hR K ((le_max_left _ _).trans hk) p hp t
  have he := hL K ((le_max_right _ _).trans hk)
  have ht := (lt_div_iff₀ hC).mp (hinit R le_rfl p hp)
  rw [mul_comm (tail4 s R p) C] at ht
  apply lt_of_mul_lt_mul_left (a := c) _ hc.le
  dsimp [η] at he ht
  linarith only [h, he, ht]

end KdV
