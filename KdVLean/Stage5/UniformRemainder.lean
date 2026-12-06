import KdVLean.Stage5.RemainderParts

/-! Uniform corrected remainder on the lower Sobolev ball, with its orbital consequence. -/

noncomputable section
open Finset
namespace KdV.Stage5

/-- A single positive constant for all profiles, radii, and admissible parameters at level n. -/
def remainderConstant (n : ℕ) : ℝ :=
  1 + (5/4 : ℝ)*2^(2*n)*((2*n).factorial : ℝ) + (5/4 : ℝ)*periodicEmbeddingConstant^n +
    ∑ ℓ ∈ Icc 3 (n+1), |retainedConstant (n-1) (ℓ-2) (n+1-ℓ)|

/-- The uniform error polynomial in the radius of the lower shifted ball. -/
def remainderPolynomial (n : ℕ) (B : ℝ) : ℝ :=
  remainderConstant n * ∑ ℓ ∈ Icc 2 (n+2), B^ℓ

theorem remainder_constant_pos : ∀ n : ℕ, 0 < remainderConstant n := by
  intro n
  have he : 0 ≤ periodicEmbeddingConstant := Real.sqrt_nonneg _
  have hi : 0 ≤ ∑ ℓ ∈ Icc 3 (n+1), |retainedConstant (n-1) (ℓ-2) (n+1-ℓ)| :=
    sum_nonneg fun _ _ => abs_nonneg _
  unfold remainderConstant
  positivity

private theorem retained_bound (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : ℓ ∈ Icc 3 (n+1))
    (B κ : ℝ) (hκ : 0 < κ) (hk : 2 ≤ κ) (q : Profile) (hq : norm4 ((n-1 : ℕ) : ℝ) q ≤ B) :
    |(-1 : ℝ)^ℓ/(ℓ : ℝ)*degreeError n ℓ κ hκ q| ≤
      |retainedConstant (n-1) (ℓ-2) (n+1-ℓ)| * B^ℓ/κ^(2*n+3) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, ℓ=a+2 := ⟨ℓ-2, by omega⟩
  let J := n+1-(a+2)
  have hJ : 2*J+2 ≤ 2*(n-1) := by dsimp [J]; omega
  have ht := uniform_trace_taylor_error (n-1) a J (by omega) hJ B q hq κ hk
  have hr := (Complex.abs_re_le_norm (powerTrace κ hκ a (toSobolev (-1) q) - (cycleCoeffSum a J q κ : ℂ))).trans ht
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  have he : degreeError n (a+2) κ hκ q = (powerTrace κ hκ a (toSobolev (-1) q)).re - cycleCoeffSum a J q κ := by
    simp only [degreeError, cycleCoeffSum, Nat.add_sub_cancel, show n+2-(a+2)=J+1 by dsimp [J]; omega,
      show 2*(a+2)-1=2*a+3 by omega]
  have hb : 0 ≤ B := (Real.sqrt_nonneg _).trans hq
  have hw : |(-1 : ℝ)^(a+2)/((a+2 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_one_of_le₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]) (by positivity)
  rw [abs_mul, he]
  apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
  rw [show 2*n+3=2*a+2*J+5 by dsimp [J]; omega, Nat.add_sub_cancel]
  exact hr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hb _)) (by positivity))

private lemma exponential_bound (κ : ℝ) (hκ : 0 < κ) (p : ℕ) :
    Real.exp (-(κ / 2)) ≤ ((2 : ℝ) ^ p * (p.factorial : ℝ)) / κ ^ p := by
  have h := Real.pow_div_factorial_le_exp (κ / 2) (by positivity) p
  rw [Real.exp_neg]
  apply (le_div_iff₀ (pow_pos hκ p)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  linarith

private theorem quadratic_bound (n : ℕ) (B κ : ℝ) (hκ : 0 < κ) (hk : 2 ≤ κ)
    (q : Profile) (hq : norm4 ((n-1 : ℕ) : ℝ) q ≤ B) :
    |quadraticCorrection κ hκ q| ≤ ((5/4 : ℝ)*2^(2*n)*((2*n).factorial : ℝ))*B^2/κ^(2*n+3) := by
  have hM : ‖toSobolev 0 q‖ ≤ B := by
    rw [← norm4_zero]
    exact (norm4_mono (by positivity : (0 : ℝ) ≤ ((n-1 : ℕ) : ℝ)) q).trans hq
  have he := exponential_bound κ hκ (2*n)
  apply (quadratic_correction_bound κ hk q).trans
  apply (mul_le_mul
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hM 2) (by norm_num : (0 : ℝ) ≤ 5/4)) (by positivity : 0 ≤ κ^3))
    he (Real.exp_nonneg _) (by positivity)).trans_eq
  rw [pow_add]
  ring

theorem uniform_remainder : ∀ (n : ℕ), 2 ≤ n → ∀ (B κ : ℝ) (hκ : 0 < κ), 2 ≤ κ → ∀ q : Profile,
    norm4 ((n-1 : ℕ) : ℝ) q ≤ B → ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ≤ 1/3 →
    |correctedRemainder κ hκ n q| ≤ remainderPolynomial n B / κ^(2*n+3) := by
  intro n hn B κ hκ hk q hq hs
  let D := κ^(2*n+3)
  let S := ∑ ℓ ∈ Icc 2 (n+2), B^ℓ
  let U := (5/4 : ℝ)*2^(2*n)*((2*n).factorial : ℝ)
  let V := (5/4 : ℝ)*periodicEmbeddingConstant^n
  let W := fun ℓ => |retainedConstant (n-1) (ℓ-2) (n+1-ℓ)|
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hq
  have hD : 0 ≤ D := pow_nonneg hκ.le _
  have hV : 0 ≤ V := mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hS : 0 ≤ S := sum_nonneg fun j _ => pow_nonneg hB j
  have hpow (j : ℕ) (hj : j ∈ Icc 2 (n+2)) : B^j ≤ S := single_le_sum (fun i _ => pow_nonneg hB i) hj
  have poly (A : ℝ) (hA : 0 ≤ A) (j : ℕ) (hj : j ∈ Icc 2 (n+2)) :
      A*B^j/D ≤ A*S/D := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow j hj) hA) hD
  have hqua := (quadratic_bound n B κ hκ hk q hq).trans (poly U hU 2 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  let u := toSobolev (-1) q
  have htail := (uniform_degree_tail n hn B κ hκ hk q hq hs).trans (poly V hV (n+2) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hsum := (summable_nat_add_iff n).mpr (alphaTerm_norm_summable κ hκ u (hs.trans_lt (by norm_num)))
  have htail' : |∑' k : ℕ, alphaTerm κ hκ (k+n) u| ≤ V*S/D :=
    (norm_tsum_le_tsum_norm hsum).trans htail
  let t := fun ℓ : ℕ => (-1 : ℝ)^ℓ/(ℓ : ℝ)*degreeError n ℓ κ hκ q
  have hfinite : |∑ ℓ ∈ Icc 3 (n+1), t ℓ| ≤ (∑ ℓ ∈ Icc 3 (n+1), W ℓ)*S/D := by
    rw [sum_mul, sum_div]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro ℓ hℓ
    have hmem := mem_Icc.mp hℓ
    exact (retained_bound n ℓ hn hℓ B κ hκ hk q hq).trans
      (poly (W ℓ) (abs_nonneg _) ℓ (mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [corrected_remainder_split n hn κ hκ q (hs.trans_lt (by norm_num))]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hqua hfinite)) htail').trans
  change _ ≤ (1 + U + V + ∑ ℓ ∈ Icc 3 (n+1), W ℓ)*S/D
  calc
    _ = (U + V + ∑ ℓ ∈ Icc 3 (n+1), W ℓ)*S/D := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS) hD

theorem orbital_moment_bound : ∀ (n : ℕ), 2 ≤ n → ∀ M : ℝ, 0 ≤ M →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) →
    (∀ u ∈ Q, norm4 ((n-1 : ℕ) : ℝ) u ≤ M) →
    ∀ κ : ℝ, kappaStar M ≤ κ → ∀ u ∈ Q, ∀ t : ℝ,
      |spectralI n κ (q u t) - spectralI n κ u| ≤
        (2 : ℝ)^(2*n+2)*remainderPolynomial n (integerRadius M (n-1))/κ^2 := by
  intro n hn M hM Q q hs hi hm κ hk p hp t
  let B := integerRadius M (n-1)
  have hk₂ : 2 ≤ κ := (le_max_left _ _).trans hk
  have hκ : 0 < κ := by linarith
  have hmass (a : Profile) (ha : a ∈ Q) : ‖toSobolev 0 a‖ ≤ M := by
    rw [← norm4_zero]
    exact (norm4_mono (by positivity : (0 : ℝ) ≤ ((n-1 : ℕ) : ℝ)) a).trans (hm a ha)
  have ball := (integer_radius_bound (n-1) M hM).2 Q q hs hi hm p hp
  have small (u : ℝ) := orbit_hs_le_third M hM κ hκ hk Q q hs hi hmass (q p u) ⟨p,hp,u,rfl⟩
  have rem (u : ℝ) := uniform_remainder n hn B κ hκ hk₂ (q p u) (ball u) (small u)
  have hdiff := I_orbit_difference n (by omega) κ hκ Set.univ convex_univ (Set.mem_univ _) (q p)
    (hs p hp) (fun s _ => (small s).trans_lt (by norm_num)) t (Set.mem_univ t)
  rw [hi p hp] at hdiff
  rw [hdiff, abs_mul]
  have prefactor : |-2*κ*(-4*κ^2)^n| = 2*κ*(4*κ^2)^n := by simp [abs_mul, abs_of_pos hκ, abs_pow]
  rw [prefactor]
  calc
    _ ≤ 2*κ*(4*κ^2)^n*(remainderPolynomial n B/κ^(2*n+3) + remainderPolynomial n B/κ^(2*n+3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 := rem 0
      rw [hi p hp] at h0
      exact (abs_sub _ _).trans (add_le_add (rem t) h0)
    _ = _ := by
      change _ = 2^(2*n+2)*remainderPolynomial n B/κ^2
      rw [pow_add κ (2*n) 3, pow_mul κ 2 n, pow_add (2:ℝ) (2*n) 2, pow_mul (2:ℝ) 2 n, mul_pow]
      norm_num
      field_simp
      ring

end KdV.Stage5
