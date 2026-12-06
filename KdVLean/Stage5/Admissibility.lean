import KdVLean.Stage5.Conservation
import KdVLean.Stage5.Alpha

/-! The mass radius and the common periodic trace-series domain. -/

noncomputable section
namespace KdV.Stage5

/-- Common spectral threshold from the ordinary periodic L² radius. -/
def kappaStar (B : ℝ) : ℝ := max 2 ((3 * Real.sqrt 5 * B / 2) ^ (2 / 3 : ℝ))

theorem mass_eq_norm_zero_sq (q : Profile) : momentQ 0 q = ‖toSobolev 0 q‖ ^ 2 := by
  rw [norm_toSobolev_sq]
  simp [momentQ]

theorem sandwich_hs_le_third : ∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B ≤ κ →
    ∀ q : Profile, ‖toSobolev 0 q‖ ≤ B → ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ≤ 1 / 3 := by
  intro B hB κ hκ hk q hq
  have hκ₂ : 2 ≤ κ := (le_max_left _ _).trans hk
  have h0 : 0 ≤ 3 * Real.sqrt 5 * B / 2 := by positivity
  have hδ : (3 * Real.sqrt 5 * B / 2) ^ (2 / 3 : ℝ) ≤ κ := (le_max_right _ _).trans hk
  have hc := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hδ 3
  rw [← Real.rpow_mul_natCast h0] at hc
  norm_num at hc
  have hm : (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) = ‖toSobolev 0 q‖ ^ 2 := by
    rw [← mass_eq_norm_zero_sq]
    simpa [momentQ] using (fourierCoeff_parseval q).tsum_eq.symm
  have hh := sandwich_hs_l2_bound κ (by linarith) q
  rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * κ ^ 3)] at hh
  have hb := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcube : 45 * B ^ 2 ≤ 4 * κ ^ 3 := by nlinarith only [hc, congrArg (· * B ^ 2) hs]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 / 3 : ℝ))).mp
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < 4 * κ ^ 3)).mp (by nlinarith only [hh, hb, hcube])

theorem orbit_hs_le_third : ∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B ≤ κ →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, ‖toSobolev 0 u‖ ≤ B) →
      ∀ p ∈ orbit Q q, ‖sandwichHS κ hκ (toSobolev (-1) p)‖ ≤ 1 / 3 := by
  intro B hB κ hκ hk Q q hsol hinit hmass p hp
  obtain ⟨u, hu, t, rfl⟩ := hp
  have hm := mass_conserved (q u) (hsol u hu) t
  rw [hinit u hu, mass_eq_norm_zero_sq, mass_eq_norm_zero_sq] at hm
  exact sandwich_hs_le_third B hB κ hκ hk _ (((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm).le.trans (hmass u hu))

theorem orbit_alpha_admissible : ∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B ≤ κ →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, ‖toSobolev 0 u‖ ≤ B) →
      ∀ p ∈ orbit Q q, toSobolev (-1) p ∈ alphaDomain κ hκ ∧
        Summable (fun n : ℕ => ‖alphaTerm κ hκ n (toSobolev (-1) p)‖) := by
  intro B hB κ hκ hk Q q hsol hinit hmass p hp
  have hd : toSobolev (-1) p ∈ alphaDomain κ hκ :=
    (orbit_hs_le_third B hB κ hκ hk Q q hsol hinit hmass p hp).trans_lt (by norm_num)
  exact ⟨hd, alphaTerm_norm_summable κ hκ _ hd⟩

end KdV.Stage5
