import KdVLean.Stage5.LocalPolynomials

/-! The high-degree tail of the actual periodic trace series at a fixed parameter. -/

noncomputable section
open KdV.OperatorIdeals MeasureTheory
namespace KdV.Stage5

private lemma term_bound (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℕ) :
    ‖alphaTerm κ hκ n u‖ ≤ ‖sandwichHS κ hκ u‖ ^ 2 *
      ‖toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ u)‖ ^ n / ((n : ℝ) + 2) := by
  have h := (RCLike.norm_re_le_norm (powerTrace κ hκ n u)).trans (norm_powerTrace_le κ hκ n u)
  simp only [alphaTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Nat.cast_add, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2),
    one_div, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ) + 2)

theorem absolute_degree_tail : ∀ (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (d : ℕ),
    ‖toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ u)‖ < 1 →
    Summable (fun k : ℕ => ‖alphaTerm κ hκ (k + d) u‖) ∧
    (∑' k : ℕ, ‖alphaTerm κ hκ (k + d) u‖) ≤
      ‖sandwichHS κ hκ u‖ ^ 2 * ‖toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ u)‖ ^ d /
        (((d : ℝ) + 2) * (1 - ‖toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ u)‖)) := by
  intro κ hκ u d h
  let a := ‖sandwichHS κ hκ u‖ ^ 2
  let r := ‖toOperator (fourierBasis (T := (1 : ℝ))) (sandwichHS κ hκ u)‖
  let c := a * r ^ d / ((d:ℝ)+2)
  have hm (k : ℕ) : ‖alphaTerm κ hκ (k+d) u‖ ≤ c * r ^ k := calc
    _ ≤ a * r ^ (k+d) / (((k+d:ℕ):ℝ)+2) := term_bound κ hκ u (k+d)
    _ ≤ a * r ^ (k+d) / ((d:ℝ)+2) := div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)) (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = c * r ^ k := by rw [pow_add]; dsimp [c]; ring
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) h).mul_left c
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hs
  refine ⟨ht,(ht.tsum_le_tsum hm hs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) h]
  dsimp [c, a, r]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem fixed_degree_tail : ∀ (q : Profile) (m : ℕ) (κ : ℝ) (hκ : 0 < κ), kappaStar ‖toSobolev 0 q‖ ≤ κ →
    (∑' k : ℕ, ‖alphaTerm κ hκ (k + (m + 1)) (toSobolev (-1) q)‖) ≤
      (5 / 4 : ℝ) * ‖toSobolev 0 q‖ ^ 2 * ‖q.toContinuousMap‖ ^ (m + 1) / κ ^ (2 * m + 5) := by
  intro q m κ hκ hk
  let u := toSobolev (-1) q
  let A := sandwichHS κ hκ u
  let b := ‖toOperator (fourierBasis (T := (1 : ℝ))) A‖
  have hs : ‖A‖ ≤ 1 / 3 := sandwich_hs_le_third _ (norm_nonneg _) κ hκ hk q le_rfl
  have hsmall : b ≤ 1 / 3 := (norm_toOperator_le _ _).trans hs
  have h0 : 0 ≤ b := norm_nonneg _
  have H := (absolute_degree_tail κ hκ u (m + 1) (by change b < 1; linarith)).2
  have hm : (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) = ‖toSobolev 0 q‖ ^ 2 := by
    rw [← mass_eq_norm_zero_sq]
    simpa [momentQ] using (fourierCoeff_parseval q).tsum_eq.symm
  have hk₂ : 2 ≤ κ := (le_max_left _ _).trans hk
  have hsq := sandwich_hs_l2_bound κ (by linarith) q
  rw [hm] at hsq
  have hop : b ≤ ‖q.toContinuousMap‖ / κ ^ 2 := by
    change ‖toOperator _ (sandwichHS κ hκ (toSobolev (-1) q))‖ ≤ _
    rw [sandwichHS_toOperator_smooth, div_eq_inv_mul]
    exact smoothSandwich_norm_le κ hκ q
  have hden : 1 ≤ (((m + 1 : ℕ) : ℝ) + 2) * (1 - b) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr (show b ≤ 1 by linarith))]
  calc
    _ ≤ _ := H
    _ ≤ ‖A‖ ^ 2 * b ^ (m + 1) := div_le_self (mul_nonneg (sq_nonneg _) (pow_nonneg h0 _)) hden
    _ ≤ (5 / (4 * κ ^ 3) * ‖toSobolev 0 q‖ ^ 2) * (‖q.toContinuousMap‖ / κ ^ 2) ^ (m + 1) :=
      mul_le_mul hsq (pow_le_pow_left₀ h0 hop _) (pow_nonneg h0 _) (by positivity)
    _ = _ := by
      rw [div_pow, ← pow_mul, show 2 * m + 5 = 3 + 2 * (m + 1) by omega, pow_add]
      ring

end KdV.Stage5
