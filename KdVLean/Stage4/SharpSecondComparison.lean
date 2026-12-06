import KdVLean.Stage4.SharpSecondProfile

noncomputable section
open MeasureTheory Set KdV.Stage4
namespace KdV

theorem stage4_I_two_sharp :
  (∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile),
    norm4 1 q ≤ B → ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3 →
      |mathcalN κ hκ 2 q| ≤ (5*B^3/128+3*B^4/512)/κ^7) ∧
  (∀ (S : Set Profile) (q : Family) (B₀ B : ℝ), 0 ≤ B₀ → 0 ≤ B →
    (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
    (∀ p ∈ S, norm4 0 p ≤ B₀) → (∀ p ∈ S, ∀ t : ℝ, norm4 1 (q p t) ≤ B) →
    ∀ κ : ℝ, kappaStar B₀ ≤ κ → ∀ p ∈ S, ∀ t : ℝ,
      |I 2 κ (q p t)-I 2 κ p| ≤ (5*B^3/2+3*B^4/8)/κ^2) := by
  refine ⟨fun _ hB _ hk q => stage4_second_profile hB hk q,?_⟩
  intro S q B₀ B hB₀ hB hs hinit hmass hball κ hk p hp t
  have hκ : 0<κ := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
  have hsmall := stage4_mass_admissibility B₀ hB₀ κ hκ hk S q hs hinit (fun a ha => by
    simpa only [stage4_norm4_zero] using hmass a ha) p hp
  have hrem (u : ℝ) := stage4_second_profile hB hκ (q p u) (hball p hp u) (hsmall u).2.1
  have h₀ := hrem 0
  rw [hinit p hp] at h₀
  have hk₀ : kappaStar (norm4 0 (q p 0)) ≤ κ := by
    rw [hinit p hp];exact (stage4_kappaStar_mono (Real.sqrt_nonneg _) (hmass p hp)).trans hk
  have ht := stage4_exact_I_difference 2 (by decide) (q p) (hs p hp) κ hκ hk₀ t
  rw [hinit p hp] at ht
  rw [ht,abs_mul,show |-2*κ*(-4*κ^2)^2| = 32*κ^5 by
    rw [show -2*κ*(-4*κ^2)^2 = -(32*κ^5) by ring,abs_neg,abs_of_pos (by positivity)]]
  calc
    _ ≤ 32*κ^5*((5*B^3/128+3*B^4/512)/κ^7 + (5*B^3/128+3*B^4/512)/κ^7) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hrem t) h₀)) (by positivity)
    _ = _ := by field_simp;ring

/-- S4-06a supplies a common H¹ radius directly from the initial ball. -/
theorem stage4_I_two_sharp_of_initial :
  ∀ (M : ℝ), 0≤M → ∀ (S : Set Profile) (q : Family),
    (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
    (∀ p ∈ S, norm4 1 p ≤ M) → ∀ κ : ℝ, kappaStar M ≤ κ →
    ∀ p ∈ S, ∀ t : ℝ, |I 2 κ (q p t)-I 2 κ p| ≤
      (5*(integerRadius M 1)^3/2+3*(integerRadius M 1)^4/8)/κ^2 := by
  intro M hM S q hs hi hm
  have hB := stage4_integer_orbit_bound 1 M hM
  apply stage4_I_two_sharp.2 S q M (integerRadius M 1) hM hB.1 hs hi
  · intro p hp
    rw [stage4_norm4_zero]
    exact (stage4_mass_le_norm4 (s:=1) zero_le_one p).trans (hm p hp)
  · simpa only [Nat.cast_one] using hB.2 S q hs hi (by simpa only [Nat.cast_one] using hm)

end KdV
