import KdVLean.Stage5.IntegerNorms
import KdVLean.Stage5.CubicAbsorption
import KdVLean.Stage5.LowerPolynomial

/-! Uniform a priori integer Sobolev radii for the supplied periodic solutions. -/

noncomputable section
namespace KdV.Stage5

/-- The radius is fixed from the order and initial radius, before the family is chosen. -/
def integerRadius (M : ℝ) : ℕ → ℝ
  | 0 => M
  | 1 => Real.sqrt (7*M^2 + 4*cubicAllowance M)
  | k+2 =>
    let B := integerRadius M (k+1)
    Real.sqrt (M^2 + lowerPolynomial (k+2) M + lowerPolynomial (k+2) B + 4*((k+2 : ℕ) : ℝ)*B^2)

private theorem allowance_nonneg (M : ℝ) (h : 0 ≤ M) : 0 ≤ cubicAllowance M := by
  unfold cubicAllowance
  positivity

private theorem allowance_mono {Z M : ℝ} (hZ : 0 ≤ Z) (h : Z ≤ M) : cubicAllowance Z ≤ cubicAllowance M := by
  unfold cubicAllowance
  apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ h 3) (by norm_num))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ h (by norm_num)) (by positivity)

private theorem radius_ge (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : M ≤ integerRadius M m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · rfl
    rcases m with _ | k
    · have h := allowance_nonneg M hM
      change M ≤ Real.sqrt (7*M^2 + 4*cubicAllowance M)
      apply (Real.le_sqrt hM (by positivity)).mpr
      nlinarith [sq_nonneg M]
    · have hB := hM.trans (ih (k+1) (by omega))
      have hp := (polynomial_lower_bound (k+2) (by omega)).2.1
      have h1 := hp M hM
      have h2 := hp (integerRadius M (k+1)) hB
      change M ≤ Real.sqrt _
      apply (Real.le_sqrt hM (by positivity)).mpr
      linarith only [h1, h2, mul_nonneg (by positivity : 0 ≤ 4*((k+2 : ℕ) : ℝ)) (sq_nonneg (integerRadius M (k+1)))]

private theorem first_energy_bound (M : ℝ) (hM : 0 ≤ M) (p v : Profile) (hinit : norm4 1 p ≤ M)
    (hmass : ‖toSobolev 0 v‖ = ‖toSobolev 0 p‖) (hH : H 1 v = H 1 p) :
    norm4 1 v ≤ integerRadius M 1 := by
  have hZ : ‖toSobolev 0 p‖ ≤ M := by
    rw [← norm4_zero]
    exact (norm4_mono (by norm_num : (0 : ℝ) ≤ 1) p).trans hinit
  have hQ : momentQ 1 p ≤ M^2 := (by simpa only [Nat.cast_one] using momentQ_le_norm4_sq 1 p :
    momentQ 1 p ≤ norm4 1 p ^ 2).trans ((sq_le_sq₀ (Real.sqrt_nonneg _) hM).2 hinit)
  have hP := cubic_absorption p
  have hV := cubic_absorption v
  rw [hmass] at hV
  change momentQ 1 v + P 1 v = momentQ 1 p + P 1 p at hH
  have htop : momentQ 1 v ≤ 3*M^2 + 4*cubicAllowance M := by
    linarith only [hQ, hP, hV, hH, allowance_mono (norm_nonneg _) hZ, le_abs_self (P 1 p), neg_le_abs (P 1 v)]
  have hfull : norm4 1 v ^ 2 ≤ 7*M^2+4*cubicAllowance M := by
    rw [norm4_one_sq, mass_eq_norm_zero_sq, hmass]
    linarith only [htop, (sq_le_sq₀ (norm_nonneg _) hM).2 hZ]
  exact (Real.le_sqrt (Real.sqrt_nonneg _) ((sq_nonneg _).trans hfull)).2 hfull

private lemma higher_energy_bound (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (p v : Profile)
    (hinit : norm4 ((k+2:ℕ):ℝ) p ≤ M) (hlow : norm4 ((k+1:ℕ):ℝ) v ≤ integerRadius M (k+1))
    (hH : H (k+2) v = H (k+2) p) :
    norm4 ((k+2:ℕ):ℝ) v ≤ integerRadius M (k+2) := by
  let B := integerRadius M (k+1)
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hlow
  have hp : norm4 ((k+1:ℕ):ℝ) p ≤ M :=
    (norm4_mono (by exact_mod_cast (show k+1 ≤ k+2 by omega)) p).trans hinit
  have hh := (polynomial_lower_bound (k+2) (by omega)).2.2.2
  have hi := (hh M p (by simpa using hp)).2
  have ht := (hh B v (by simpa [B] using hlow)).2
  have hQ : momentQ (k+2) p ≤ M^2 := (momentQ_le_norm4_sq (k+2) p).trans
    ((sq_le_sq₀ (Real.sqrt_nonneg _) hM).2 hinit)
  change momentQ (k+2) v + P (k+2) v = momentQ (k+2) p + P (k+2) p at hH
  have htop : momentQ (k+2) v ≤ M^2 + lowerPolynomial (k+2) M + lowerPolynomial (k+2) B := by
    linarith only [hH, hQ, hi, ht, le_abs_self (P (k+2) p), neg_le_abs (P (k+2) v)]
  have hnorm := norm4_integer_successor (k+1) v
  have hfull : norm4 ((k+2:ℕ):ℝ) v ^ 2 ≤ M^2 + lowerPolynomial (k+2) M +
      lowerPolynomial (k+2) B + 4*((k+2:ℕ):ℝ)*B^2 := hnorm.trans
    (add_le_add htop (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hB).2 hlow) (by positivity)))
  exact (Real.le_sqrt (Real.sqrt_nonneg _) ((sq_nonneg _).trans hfull)).2 hfull

theorem integer_radius_bound : ∀ (m : ℕ) (M : ℝ), 0 ≤ M → M ≤ integerRadius M m ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, norm4 (m : ℝ) u ≤ M) →
      ∀ u ∈ Q, ∀ t : ℝ, norm4 (m : ℝ) (q u t) ≤ integerRadius M m := by
  intro m M hM
  refine ⟨radius_ge m M hM, ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S q hs hi hinit p hp t
    have hm := mass_conserved (q p) (hs p hp) t
    rw [hi p hp, mass_eq_norm_zero_sq, mass_eq_norm_zero_sq] at hm
    have hmass := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
    cases m with
    | zero =>
      simp only [Nat.cast_zero, norm4_zero, integerRadius] at hinit ⊢
      exact hmass.le.trans (hinit p hp)
    | succ n =>
      cases n with
      | zero =>
        simp only [Nat.cast_succ, Nat.cast_zero, zero_add] at hinit ⊢
        apply first_energy_bound M hM p (q p t) (hinit p hp) hmass
        simpa only [hi p hp] using H_conserved 1 (q p) (hs p hp) t
      | succ k =>
        have hprev := ih (k+1) (by omega) S q hs hi (fun z hz =>
          (norm4_mono (by exact_mod_cast (show k+1 ≤ k+2 by omega)) z).trans (hinit z hz)) p hp t
        apply higher_energy_bound k M hM p (q p t) (hinit p hp) hprev
        simpa only [hi p hp] using H_conserved (k+2) (q p) (hs p hp) t

theorem integer_orbit_bound : ∀ (m : ℕ) (M : ℝ), 0 ≤ M → ∃ B : ℝ, M ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
      (∀ u ∈ Q, norm4 (m : ℝ) u ≤ M) →
      ∀ u ∈ Q, ∀ t : ℝ, norm4 (m : ℝ) (q u t) ≤ B := by
  intro m M hM
  exact ⟨integerRadius M m, integer_radius_bound m M hM⟩

end KdV.Stage5
