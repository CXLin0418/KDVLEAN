import KdVLean.Stage4.FractionalTransfer

/-! Quantitative orbital bounds at a single common fractional cutoff. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- Quantitative high and low contributions at a cutoff chosen from the initial radius. -/
theorem stage4_fractional_orbit_bound :
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : ℝ, (n:ℝ)-1 < s → s < n →
    let K := kappaStar M
    let a := s-n
    let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
    let L := (5:ℝ)^s/c * (negativeSobolevUpper a*M^2 +
      D*K^(-2*((n:ℝ)-s))/(2*((n:ℝ)-s)))
    ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 s p ≤ M) → ∀ p ∈ S, ∀ t : ℝ,
        norm4 s (q p t)^2 ≤ (K^2+4)^s * (norm4 0 p)^2 + L ∧
        norm4 s (q p t) ≤ Real.sqrt ((K^2+4)^s * ((2:ℝ)^(-s)*M)^2 + L) := by
  intro n hn M hM
  obtain ⟨D,hD,htransfer⟩ := stage4_fractional_transfer n hn M hM
  refine ⟨D,hD,?_⟩
  intro s hl hh
  dsimp only
  let K := kappaStar M
  let a : ℝ := s-n
  let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let err := D*K^(-2*((n:ℝ)-s))/(2*((n:ℝ)-s))
  let U := negativeSobolevUpper a*M^2+err
  let L := (5:ℝ)^s/c * U
  intro S q hsol hi hm p hp t
  change norm4 s (q p t)^2 ≤ (K^2+4)^s*(norm4 0 p)^2+L ∧
    norm4 s (q p t) ≤ Real.sqrt ((K^2+4)^s*((2:ℝ)^(-s)*M)^2+L)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos := zero_lt_one.trans_le hK
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ s := by linarith
  have mass (b : Profile) (hb : b ∈ S) : ‖b.toLp 2 (volume : Measure ℝ)‖ ≤ M :=
    (stage4_mass_le_norm4 hs b).trans (hm b hb)
  have conserved := (stage4_mass_admissibility M hM K hKpos le_rfl S q hsol hi mass p hp t).1
  have tr := htransfer s hl hh S q hsol hi hm M hM
    (fun b hb => by simpa only [stage4_norm4_zero] using mass b hb) K le_rfl p hp t
  have init := (stage4_integrated_detectors n (by omega) s hl hh K hK p).2.1
  obtain ⟨hc,hC,_⟩ := stage4_fractional_detect n (by omega) s hl hh
  change 0 < c at hc
  have h5 : 0 < (5:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
  have high : c/(5:ℝ)^s * tail4 s K (q p t) ≤ U :=
    tr.trans (add_le_add (init.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm p hp) 2) hC.le)) (le_refl err))
  have tail : tail4 s K (q p t) ≤ L := calc
    _ = (5:ℝ)^s/c * (c/(5:ℝ)^s * tail4 s K (q p t)) := by field_simp
    _ ≤ L := mul_le_mul_of_nonneg_left high (div_nonneg h5.le hc.le)
  have low := stage4_norm4_sq_le_mass_add_tail s K hs hKpos.le (q p t)
  rw [conserved, ← stage4_norm4_zero] at low
  have hsq := low.trans (add_le_add le_rfl tail)
  refine ⟨hsq, ?_⟩
  have hm0 : norm4 0 p ≤ (2:ℝ)^(-s)*M := by
    rw [stage4_norm4_zero]
    exact (stage4_mass_le_weighted_norm s hs p).trans
      (mul_le_mul_of_nonneg_left (hm p hp) (Real.rpow_nonneg (by norm_num) _))
  have hsq' := hsq.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm0 2) (Real.rpow_nonneg (by positivity) s)) (le_refl L))
  exact (Real.sqrt_sq (show 0 ≤ norm4 s (q p t) from Real.sqrt_nonneg _)).ge.trans
    (Real.sqrt_le_sqrt hsq')

end KdV
