import KdVLean.Stage4.FractionalOrbitBounds

/-! Uniform nonnegative orbital boundedness, independently of initial equicontinuity. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- For s≥1, use the lower integer endpoint or the open band immediately above it. -/
theorem stage4_upper_order_cases (s : ℝ) (hs : 1 ≤ s) :
    ∃ n : ℕ, 2 ≤ n ∧ (s = ((n-1:ℕ):ℝ) ∨ ((n:ℝ)-1 < s ∧ s < n)) := by
  have hm := (Nat.one_le_floor_iff s).2 hs
  refine ⟨⌊s⌋₊+1, by omega, ?_⟩
  have hle := Nat.floor_le (zero_le_one.trans hs)
  rcases hle.eq_or_lt with h | h
  · exact Or.inl (by simpa using h.symm)
  · exact Or.inr ⟨by simpa using h, by simpa using Nat.lt_floor_add_one s⟩

/-- One radius depending only on s and M controls every supplied trajectory at every time. -/
theorem stage4_orbit_bound :
  ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (S : Set Profile) (q : Family),
      (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
      (∀ q₀ ∈ S, norm4 s q₀ ≤ M) → ∀ q₀ ∈ S, ∀ t : ℝ, norm4 s (q q₀ t) ≤ B := by
  intro s hs M hM
  by_cases hb : s < 1
  · exact stage4_base_orbit_bound s hs hb M hM
  obtain ⟨n, hn, heq | ⟨hl,hh⟩⟩ := stage4_upper_order_cases s (le_of_not_gt hb)
  · subst s
    exact ⟨integerRadius M (n-1), stage4_integer_orbit_bound (n-1) M hM⟩
  · obtain ⟨D, _, hf⟩ := stage4_fractional_orbit_bound n hn M hM
    let K := kappaStar M
    let a : ℝ := s-n
    let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
    let L := (5:ℝ)^s/c * (negativeSobolevUpper a*M^2 +
      D*K^(-2*((n:ℝ)-s))/(2*((n:ℝ)-s)))
    refine ⟨Real.sqrt ((K^2+4)^s*((2:ℝ)^(-s)*M)^2+L), Real.sqrt_nonneg _, ?_⟩
    intro S q hsol hi hm p hp t
    exact (hf s hl hh S q hsol hi hm p hp t).2

end KdV
