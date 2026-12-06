import KdVLean.AlphaSummability

/-!
# Quadratic comparison for the direct alpha series

Stage 2, S2-01. The degree `n + 2` series is split only on its proved
summability domain. All norms of `A` below are Hilbert–Schmidt norms.
-/

noncomputable section

namespace KdV

/-- Splitting the convergent series removes its degree-two term. -/
theorem alpha_sub_quadratic_eq_tsum (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : ‖A κ hκ q‖ < 1) :
    alpha κ hκ q - ‖A κ hκ q‖ ^ 2 / 2 =
      ∑' n : ℕ, alphaTerm κ hκ (n + 1) q := by
  have hs := (alphaTerm_summable κ hκ q hq).tsum_eq_zero_add
  simp [alpha, hs, alphaTerm_zero, div_eq_mul_inv, mul_comm]

/-- The degree-at-least-three terms have a geometric majorant retaining `1 / 3`. -/
theorem norm_alphaTerm_succ_le (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) (n : ℕ) :
    ‖alphaTerm κ hκ (n + 1) q‖ ≤
      ‖A κ hκ q‖ ^ n * (‖A κ hκ q‖ ^ 3 / 3) := by
  refine (norm_alphaTerm_le κ hκ (n + 1) q).trans ?_
  simp only [Nat.add_assoc, Nat.reduceAdd, pow_add, ← mul_div_assoc]
  gcongr
  exact_mod_cast Nat.le_add_left 3 n

/-- S2-01: the full trace series differs from its quadratic term by this remainder. -/
theorem alpha_quadratic_remainder_le (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : ‖A κ hκ q‖ < 1) :
    |alpha κ hκ q - ‖A κ hκ q‖ ^ 2 / 2| ≤
      ‖A κ hκ q‖ ^ 3 / (3 * (1 - ‖A κ hκ q‖)) := by
  rw [alpha_sub_quadratic_eq_tsum κ hκ q hq, ← Real.norm_eq_abs]
  convert tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one (norm_nonneg (A κ hκ q)) hq).mul_right
        (‖A κ hκ q‖ ^ 3 / 3))
      (norm_alphaTerm_succ_le κ hκ q) using 1
  rw [div_mul_eq_div_div, div_eq_mul_inv, mul_comm]

/-- S2-01: alpha is uniformly comparable with the positive quadratic term. -/
theorem alpha_quadratic_comparison (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : ‖A κ hκ q‖ ≤ 1 / 3) :
    ‖A κ hκ q‖ ^ 2 / 3 ≤ alpha κ hκ q ∧
      alpha κ hκ q ≤ 2 * ‖A κ hκ q‖ ^ 2 / 3 := by
  have hr : ‖A κ hκ q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
  have hrem := alpha_quadratic_remainder_le κ hκ q hr
  have htail : ‖A κ hκ q‖ ^ 3 / (3 * (1 - ‖A κ hκ q‖)) ≤
      ‖A κ hκ q‖ ^ 2 / 6 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hr))).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖A κ hκ q‖) (sub_nonneg.mpr hq)]
  constructor <;> linarith [(abs_le.mp (hrem.trans htail)).1,
    (abs_le.mp (hrem.trans htail)).2]

end KdV
