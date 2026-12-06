import KdVLean.Stage4.TracePolynomials
import KdVLean.Stage4.DegreeTail
import KdVLean.AlphaQuadraticExpansion

/-! The fixed-profile value expansion of the direct trace series in Stage 4. -/
noncomputable section
open MeasureTheory Filter Finset
namespace KdV
open Stage4

private lemma quadratic_error (m : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ) :
    |alphaTerm κ hκ 0 (schwartzToHMinusOne q) -
      ∑ j ∈ range (m+1), (-1:ℝ)^j * Q j q / (2*κ)^(2*j+3)| ≤
        |Q (m+1) q| / κ^(2*m+5) := by
  have hi (n : ℕ) : 0 ≤ I n κ q := integral_nonneg (stage4_I_density_nonneg n κ q)
  have hrec := stage4_I_rec (m+1) κ hκ q
  have hm : I (m+1) κ q ≤ |Q (m+1) q| / κ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hκ)).2
    nlinarith only [hrec, hi (m+1+1), mul_nonneg (hi (m+1)) (sq_nonneg κ), le_abs_self (Q (m+1) q)]
  rw [(stage4_quadratic_finite (m+1) κ hκ q).1, add_sub_cancel_left,
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hi _),
    abs_of_pos (by positivity : 0 < (2*κ)^(2*(m+1)+1))]
  rw [show 2*(m+1)+1=2*m+3 by omega]
  calc
    _ ≤ I (m+1) κ q / κ^(2*m+3) := div_le_div_of_nonneg_left (hi _) (by positivity)
      (pow_le_pow_left₀ hκ.le (by linarith : κ ≤ 2*κ) _)
    _ ≤ (|Q (m+1) q| / κ^2) / κ^(2*m+3) := div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by rw [div_div, ← pow_add]; congr 2; omega

private def retainedValue (m ℓ : ℕ) (q : Profile) (κ : ℝ) : ℝ :=
  ∑ r ∈ range (m+3-ℓ), (-1:ℝ)^ℓ*C ℓ r q / ((ℓ:ℝ)*κ^(2*ℓ-1+2*r))

private def valueErrorConstant (m ℓ : ℕ) (q : Profile) : ℝ :=
  let k := 2*(m+2-ℓ)+2
  |(-1:ℝ)^ℓ/(ℓ:ℝ)| * |(∫ x, |q x|) * (cycleDerivativeBound q k)^(ℓ-1) * moment ℓ k /
    ((2:ℝ)^ℓ * (k.factorial:ℝ))|

private lemma retained_error (m ℓ : ℕ) (hℓ : ℓ ∈ Icc 3 (m+2)) (q : Profile) (κ : ℝ)
    (hκ : 0 < κ) :
    |(-1:ℝ)^ℓ/(ℓ:ℝ)*T κ hκ q ℓ q - retainedValue m ℓ q κ| ≤
      valueErrorConstant m ℓ q / κ^(2*m+5) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, ℓ = n+2 := ⟨ℓ-2, by omega⟩
  let J := m+2-(n+2)
  let w := (-1:ℝ)^(n+2)/((n+2:ℕ):ℝ)
  have hlen : m+3-(n+2)=J+1 := by dsimp [J]; omega
  have hret : retainedValue m (n+2) q κ =
      w * ∑ r ∈ range (J+1), C (n+2) r q / κ^(2*n+3+2*r) := by
    rw [retainedValue, hlen, mul_sum]
    apply sum_congr rfl
    intro r _
    rw [show 2*(n+2)-1+2*r=2*n+3+2*r by omega]
    dsimp [w]; ring
  have ht := (stage4_cycle_value_taylor.2.2.1 n J q κ hκ).2.2.2.2
  rw [show 2*n+2*J+5=2*m+5 by dsimp [J]; omega, ← div_div] at ht
  rw [hret, ← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_left ht (abs_nonneg w)).trans
  dsimp only [valueErrorConstant]
  rw [show n+2-1=n+1 by omega, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg w)

private lemma shifted_degree_sum (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, f (j+3)) = ∑ ℓ ∈ Icc 3 (m+2), f ℓ := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show m+2+1-3=m by omega]
  simp only [Nat.add_comm 3]

private lemma coefficient_sum_range (m : ℕ) (κ : ℝ) (q : Profile) :
    (∑ j ∈ Icc 1 m, (-1:ℝ)^j*P j q / (2*κ)^(2*j+3)) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j*P j q / (2*κ)^(2*j+3) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ']
  simp [stage4_P_zero, Nat.add_comm 1]


/-- The first omitted series index is `m+1`, i.e. trace degree `m+3`. -/
private lemma retained_split (m : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ)
    (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    alpha κ hκ (schwartzToHMinusOne q) =
      alphaTerm κ hκ 0 (schwartzToHMinusOne q) +
        (∑ ℓ ∈ Icc 3 (m+2), (-1:ℝ)^ℓ/(ℓ:ℝ)*T κ hκ q ℓ q) +
          ∑' k : ℕ, alphaTerm κ hκ (k+(m+1)) (schwartzToHMinusOne q) := by
  rw [stage4_alpha_degree_split κ hκ q (m+1) ha, sum_range_succ', ← shifted_degree_sum]
  rw [add_comm (∑ _ ∈ _, _)]
  rfl

/-- The finite Taylor errors have a common decay power for this fixed Schwartz profile. -/
private lemma finite_error (m : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ) :
    |(∑ ℓ ∈ Icc 3 (m+2), (-1:ℝ)^ℓ/(ℓ:ℝ)*T κ hκ q ℓ q) -
      ∑ j ∈ range (m+1), (-1:ℝ)^j * P j q / (2*κ)^(2*j+3)| ≤
      (∑ ℓ ∈ Icc 3 (m+2), valueErrorConstant m ℓ q) / κ^(2*m+5) := by
  rw [← coefficient_sum_range, ← stage4_regroup_nonlinear_values m q κ hκ, ← sum_sub_distrib, sum_div]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ℓ hℓ => retained_error m ℓ hℓ q κ hκ)

set_option maxHeartbeats 900000 in
/-- Direct trace-series value expansion. The cutoff and constant are fixed after m and q. -/
theorem stage4_alpha_value_expansion :
  ∀ (m : ℕ) (q : Profile), ∃ K C₀ : ℝ, 1 ≤ K ∧ 0 ≤ C₀ ∧
    ∀ (κ : ℝ) (hκ : 0 < κ), K ≤ κ →
      schwartzToHMinusOne q ∈ alphaDomain κ hκ ∧
      |alpha κ hκ (schwartzToHMinusOne q) -
        ∑ j ∈ Finset.range (m+1), (-1:ℝ)^j * H j q / (2*κ)^(2*j+3)| ≤ C₀/κ^(2*m+5) := by
  intro m q
  let D := ‖q.toLp 2 (volume : Measure ℝ)‖^2 * ‖q.toBoundedContinuousFunction‖^(m+1) /
      (2*((m:ℝ)+3))
  let E₀ := ∑ ℓ ∈ Icc 3 (m+2), valueErrorConstant m ℓ q
  have hE : 0 ≤ E₀ := by
    apply sum_nonneg
    intro ℓ _
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((stage4_eventual_admissibility q).and (stage4_value_degree_tail_fixed q m))
  refine ⟨max 1 K, |Q (m+1) q|+E₀+D, le_max_left _ _, by positivity, ?_⟩
  intro κ hκ hk
  obtain ⟨ha,ht⟩ := hK κ ((le_max_right _ _).trans hk)
  refine ⟨ha hκ, ?_⟩
  let tail := ∑' k : ℕ, alphaTerm κ hκ (k+(m+1)) (schwartzToHMinusOne q)
  have hs : Summable (fun k : ℕ => ‖alphaTerm κ hκ (k+(m+1)) (schwartzToHMinusOne q)‖) :=
    (summable_nat_add_iff (m+1)).mpr (alphaTerm_norm_summable κ hκ _ (ha hκ))
  have htail : |tail| ≤ D/κ^(2*m+5) := by
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm hs).trans
    simpa only [alphaTraceTerm_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, D, div_div] using ht hκ
  let qerr := alphaTerm κ hκ 0 (schwartzToHMinusOne q) -
    ∑ j ∈ range (m+1), (-1:ℝ)^j * Q j q / (2*κ)^(2*j+3)
  let perr := (∑ ℓ ∈ Icc 3 (m+2), (-1:ℝ)^ℓ/(ℓ:ℝ)*T κ hκ q ℓ q) -
    ∑ j ∈ range (m+1), (-1:ℝ)^j * P j q / (2*κ)^(2*j+3)
  have hsplit : (∑ j ∈ range (m+1), (-1:ℝ)^j * H j q / (2*κ)^(2*j+3)) =
      (∑ j ∈ range (m+1), (-1:ℝ)^j * Q j q / (2*κ)^(2*j+3)) +
       ∑ j ∈ range (m+1), (-1:ℝ)^j * P j q / (2*κ)^(2*j+3) := by
    simp only [H, mul_add, add_div, sum_add_distrib]
  calc
    _ = |qerr + perr + tail| := by
      rw [retained_split m q κ hκ (ha hκ), hsplit]
      congr 1
      dsimp only [qerr, perr, tail]
      ring
    _ ≤ |qerr|+|perr|+|tail| := (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [add_div, add_div]
      exact add_le_add (add_le_add (quadratic_error m q κ hκ) (finite_error m q κ hκ)) htail

end KdV
