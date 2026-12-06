import KdVLean.Stage4.Admissibility

/-! Truncation of the actual trace series by degree, in the source normalization. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV
open Stage4 OperatorIdeals

/-- The two HS factors and all remaining bounded factors are kept separately. -/
theorem stage4_trace_term_op_bound (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    ‖alphaTraceTerm κ hκ n (schwartzToHMinusOne q)‖ ≤
      ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 * ‖sandwichSchwartz κ hκ q‖ ^ n / ((n:ℝ)+2) := by
  have hc := stage4_trace_power_bound κ hκ q n
  simp only [alphaTraceTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul, Nat.cast_add, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- The absolute trace tail starting at degree d+2, including degree two and a zero operator. -/
theorem stage4_value_degree_tail :
  ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile) (d : ℕ),
    ‖sandwichSchwartz κ hκ q‖ < 1 →
    Summable (fun k : ℕ => ‖alphaTraceTerm κ hκ (k+d) (schwartzToHMinusOne q)‖) ∧
    (∑' k : ℕ, ‖alphaTraceTerm κ hκ (k+d) (schwartzToHMinusOne q)‖) ≤
      ‖A κ hκ (schwartzToHMinusOne q)‖^2 * ‖sandwichSchwartz κ hκ q‖^d /
        (((d:ℝ)+2) * (1-‖sandwichSchwartz κ hκ q‖)) := by
  intro κ hκ q d h
  let a := ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2
  let r := ‖sandwichSchwartz κ hκ q‖
  let c := a * r ^ d / ((d:ℝ)+2)
  have hm (k : ℕ) : ‖alphaTraceTerm κ hκ (k+d) (schwartzToHMinusOne q)‖ ≤ c * r ^ k := calc
    _ ≤ a * r ^ (k+d) / (((k+d:ℕ):ℝ)+2) := stage4_trace_term_op_bound κ hκ q (k+d)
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

/-- The source's quantitative fixed-profile remainder after degree m+2. -/
theorem stage4_value_degree_tail_fixed (q : Profile) (m : ℕ) :
    ∀ᶠ κ : ℝ in atTop, ∀ hκ : 0 < κ,
      (∑' k : ℕ, ‖alphaTraceTerm κ hκ (k+(m+1)) (schwartzToHMinusOne q)‖) ≤
        ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 * ‖q.toBoundedContinuousFunction‖ ^ (m+1) /
        (2 * ((m:ℝ)+3) * κ ^ (2*m+5)) := by
  filter_upwards [eventually_ge_atTop (kappaStar ‖q.toLp 2 (volume : Measure ℝ)‖)] with κ hk
  intro hκ
  have hsmall := stage4_hs_le_third _ (norm_nonneg _) κ hκ hk q le_rfl
  have hinc : ‖sandwichSchwartz κ hκ q‖ ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ := by
    rw [← A_eq_sandwich_schwartz]
    exact norm_toOperator_le _ _
  have hop : ‖sandwichSchwartz κ hκ q‖ ≤ 1/2 := hinc.trans (hsmall.trans (by norm_num))
  have ht := (stage4_value_degree_tail κ hκ q (m+1) (hop.trans_lt (by norm_num))).2
  push_cast at ht
  refine ht.trans ?_
  have hden : 0 < ((m:ℝ)+1+2) * (1-‖sandwichSchwartz κ hκ q‖) := mul_pos (by positivity) (by linarith)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (stage4_op_le_sup κ hκ q) (m+1)
  have hnum := mul_le_mul (stage4_hs_sq_le_mass κ hκ q) hpow (pow_nonneg (norm_nonneg _) _) (by positivity)
  calc
    _ ≤ (‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 / (4 * κ ^ 3) *
        (‖q.toBoundedContinuousFunction‖ / κ ^ 2) ^ (m+1)) / (((m:ℝ)+3)/2) := by
      apply div_le_div₀ (by positivity) hnum (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+3 by positivity) (sub_nonneg.mpr hop)]
    _ = _ := by
      rw [div_pow, ← pow_mul, show 2*m+5 = 3 + 2*(m+1) by omega, pow_add]
      field_simp <;> ring

/-- On the admissible domain the summed shifted terms are the tail of the actual α. -/
theorem stage4_alpha_degree_split (κ : ℝ) (hκ : 0 < κ) (q : Profile) (d : ℕ)
    (h : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    alpha κ hκ (schwartzToHMinusOne q) =
      (∑ j ∈ Finset.range d, alphaTerm κ hκ j (schwartzToHMinusOne q)) +
      ∑' k : ℕ, alphaTerm κ hκ (k+d) (schwartzToHMinusOne q) := by
  exact ((alphaTerm_summable κ hκ _ h).sum_add_tsum_nat_add d).symm

end KdV
