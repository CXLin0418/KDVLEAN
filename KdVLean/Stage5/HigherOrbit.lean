import KdVLean.Stage5.FractionalTransfer

/-! Orbital bounds and uniform shifted frequency tails above the base range. -/

noncomputable section
namespace KdV.Stage5

theorem fractional_orbit : ∀ (n : ℕ), 2 ≤ n → ∀ s : ℝ, (n : ℝ)-1 < s → s < n → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, norm4 s u ≤ M) →
      (∀ u ∈ Q, ∀ t : ℝ, norm4 s (q u t) ≤ B) ∧ (smallTails s Q → smallTails s (orbit Q q)) := by
  intro n hn s hl hh M hM
  obtain ⟨c,C,hc,hC,hest⟩ := fractional_orbit_estimates n hn s hl hh
  let K := kappaStar M
  let w := (n : ℝ)-s
  let L := (C*M^2 + orbitalConstant n M/(2*w)*K^(-2*w))/c
  refine ⟨Real.sqrt ((4+K^2)^s*M^2+L), Real.sqrt_nonneg _, ?_⟩
  intro Q q hsol hi hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ s := by linarith
  constructor
  · intro u hu t
    have h := (hest M hM Q q hsol hi hm K le_rfl u hu t).1
    have ht : tail4 s K (q u t) ≤ L := (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using h)
    have hmass := mass_conserved (q u) (hsol u hu) t
    rw [hi u hu, mass_eq_norm_zero_sq, mass_eq_norm_zero_sq] at hmass
    have hm0 : ‖toSobolev 0 u‖ ≤ M := by rw [← norm4_zero]; exact (norm4_mono hs u).trans (hm u hu)
    have hlow := norm4_low_tail s K hs (q u t)
    rw [hmass] at hlow
    have hb := hlow.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hm0 2) (Real.rpow_nonneg (by positivity) s)) ht)
    exact (Real.le_sqrt (Real.sqrt_nonneg _) ((sq_nonneg _).trans hb)).mpr hb
  · apply smallTails_of_split s K (2*w) c C (by dsimp [w]; linarith) hc hC
      (fun R => R^(2*n)*M^2/(8*w) + orbitalConstant n M/(2*w)) Q q
    intro R hR k hk u hu t
    simpa only [neg_mul] using (hest M hM Q q hsol hi hm k hk u hu t).2 R hR

theorem integer_tail_estimate : ∀ (n : ℕ), 2 ≤ n → ∀ M : ℝ, 0 ≤ M →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, norm4 ((n-1 : ℕ) : ℝ) u ≤ M) →
      ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, kappaStar M ≤ K → ∀ u ∈ Q, ∀ t : ℝ,
        tail4 ((n-1 : ℕ) : ℝ) K (q u t)/(5 : ℝ)^n ≤
          (R^(2*n)*M^2/4 + orbitalConstant n M)/K^2 + tail4 ((n-1 : ℕ) : ℝ) R u := by
  intro n hn M hM Q q hs hi hm R hR K hk p hp t
  let s : ℝ := ((n-1 : ℕ) : ℝ)
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hk)
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hd := integer_integrated_detector n (by omega) K hK
  have hmass : ‖toSobolev 0 p‖^2 ≤ M^2 := by
    rw [← norm4_zero]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((norm4_mono (Nat.cast_nonneg (n-1)) p).trans (hm p hp)) 2
  have hc := orbital_moment_bound n hn M hM Q q hs hi hm K hk p hp t
  have ht : spectralI n K (q p t) ≤ spectralI n K p + orbitalConstant n M/K^2 := by
    unfold orbitalConstant
    linarith only [hc,le_abs_self (spectralI n K (q p t)-spectralI n K p)]
  have htail : tail4 s K (q p t)/(5 : ℝ)^n ≤ spectralI n K (q p t) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (5^n : ℝ)] using (hd (q p t)).1)
  have hinit := ((hd p).2 R (zero_le_one.trans hR)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ R^(2*n)/(4*K^2))) _)
  apply (htail.trans (ht.trans (add_le_add_left hinit _))).trans_eq
  ring

theorem integer_orbit_tails : ∀ (n : ℕ), 2 ≤ n → ∀ M : ℝ, 0 ≤ M →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, norm4 ((n-1 : ℕ) : ℝ) u ≤ M) →
      smallTails ((n-1 : ℕ) : ℝ) Q → smallTails ((n-1 : ℕ) : ℝ) (orbit Q q) := by
  intro n hn M hM Q q hs hi hm
  apply smallTails_of_split _ (kappaStar M) 2 ((5 : ℝ)^n)⁻¹ 1 (by norm_num) (by positivity) (by norm_num)
    (fun R => R^(2*n)*M^2/4 + orbitalConstant n M) Q q
  intro R hR K hK p hp t
  have hK' : (0 : ℝ) ≤ K := (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hK)
  simpa only [one_mul, Real.rpow_neg hK', Real.rpow_two, div_eq_mul_inv, mul_comm ((5 : ℝ)^n)⁻¹] using
    integer_tail_estimate n hn M hM Q q hs hi hm R hR K hK p hp t

end KdV.Stage5
