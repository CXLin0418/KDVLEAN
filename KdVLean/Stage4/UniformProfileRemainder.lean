import KdVLean.Stage4.AlphaValueExpansion
import KdVLean.Stage4.UniformCycleDerivative
import KdVLean.Stage4.LowerPolynomial
import KdVLean.HigherSobolevBaseBounds

/-! Uniform lower-Sobolev-ball control of the direct nonlinear trace remainder. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped ContDiff
namespace KdV
open Stage4 OperatorIdeals

/-- The omitted infinite sum uses two Hilbert–Schmidt factors and n operator factors. -/
theorem stage4_uniform_degree_remainder (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (κ : ℝ) (hκ : 0 < κ) (q : Profile) (hq : norm4 ((n-1:ℕ):ℝ) q ≤ B)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    |∑' k : ℕ, alphaTerm κ hκ (k+n) (schwartzToHMinusOne q)| ≤
      (3*B^(n+2) / ((2:ℝ)^(n+3)*((n:ℝ)+2)))/κ^(2*n+3) := by
  let r := ‖sandwichSchwartz κ hκ q‖
  have hr : 0 ≤ r := norm_nonneg _
  have hop : r ≤ 1/3 := (show r ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ by
    dsimp [r]; rw [← A_eq_sandwich_schwartz]; exact norm_toOperator_le _ _).trans hsmall
  have hmass : ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ B := by
    rw [← stage4_norm4_zero]
    exact (stage4_norm4_mono (Nat.cast_nonneg _) q).trans hq
  have hhs : ‖A κ hκ (schwartzToHMinusOne q)‖^2 ≤ B^2/(4*κ^3) :=
    (stage4_hs_sq_le_mass κ hκ q).trans (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hB).2 hmass) (by positivity))
  have hsup : ‖q.toBoundedContinuousFunction‖ ≤ B/2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change |q x| ≤ B/2
    have hx := stage4_derivative_pointwise_le 0 (n-1) (by omega) q x
    simpa only [iteratedDeriv_zero] using hx.trans (by linarith)
  have hop' : r ≤ B/(2*κ^2) := (stage4_op_le_sup κ hκ q).trans
    ((div_le_div_of_nonneg_right hsup (by positivity : 0 ≤ κ^2)).trans_eq (by ring))
  have ht := stage4_value_degree_tail κ hκ q n (hop.trans_lt (by norm_num))
  have hs : Summable (fun k : ℕ => ‖alphaTerm κ hκ (k+n) (schwartzToHMinusOne q)‖) := by
    simpa only [alphaTraceTerm_eq_ofReal, Complex.norm_real] using ht.1
  have htail : |∑' k : ℕ, alphaTerm κ hκ (k+n) (schwartzToHMinusOne q)| ≤
      ‖A κ hκ (schwartzToHMinusOne q)‖^2 * r^n / (((n:ℝ)+2)*(1-r)) := by
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm hs).trans
    simpa only [alphaTraceTerm_eq_ofReal, Complex.norm_real] using ht.2
  apply htail.trans
  calc
    _ ≤ (B^2/(4*κ^3) * (B/(2*κ^2))^n) / (((n:ℝ)+2)*(1-1/3)) := by
      apply div_le_div₀
      · positivity
      · exact mul_le_mul hhs (pow_le_pow_left₀ hr hop' n) (pow_nonneg hr _) (by positivity)
      · positivity
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, ← pow_mul, pow_add B, pow_add (2:ℝ), pow_add κ]
      field_simp
      ring

/-- Bound the explicit integral in θ uniformly in every shift using the lower Sobolev ball. -/
theorem stage4_uniform_cycle_taylor_error (d s J : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (hk : 2*J+2 ≤ 2*d) (B : ℝ) (q : Profile) (hq : norm4 (d:ℝ) q ≤ B)
    (y : Fin s → ℝ) (κ : ℝ) (hκ : 0 < κ) :
    |cycleTaylorR y q κ J| ≤
      shiftConstant d (s+1)*B^(s+1)*(∑ i, |y i|)^(2*J+2) /
        (((2*J+2).factorial:ℝ)*κ^(2*J+2)) := by
  let m := 2*J+1
  let D := shiftConstant d (s+1)*B^(s+1)*(∑ i, |y i|)^(m+1)
  let g := fun θ : ℝ => (1-θ)^m * iteratedDeriv (m+1) (F y q) (θ/κ)
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
    (((contDiff_infty.mp (stage4_cycle_smooth y q) (m+1)).continuous_iteratedDeriv' (m+1)).comp
      (continuous_id.div_const κ))
  have hw : Continuous (fun θ : ℝ => (1-θ)^m*D) := by fun_prop
  have hab : |∫ θ in (0:ℝ)..1, g θ| ≤ (m+1:ℝ)⁻¹ * D := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..1, |g θ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, (1-θ)^m*D := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable ..) (hw.intervalIntegrable ..)
        intro θ hθ
        rw [show |g θ| = (1-θ)^m * |iteratedDeriv (m+1) (F y q) (θ/κ)| by
          dsimp only [g]; rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ.2) _)]]
        exact mul_le_mul_of_nonneg_left (stage4_uniform_shifted_derivative d s hd hs (m+1) hk B q hq (θ/κ) y)
          (pow_nonneg (sub_nonneg.mpr hθ.2) _)
      _ = _ := by rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m) 1]; simp [integral_pow, one_div]
  change |κ⁻¹^(m+1)/(m.factorial:ℝ)*(∫ θ in (0:ℝ)..1,g θ)| ≤ D / _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))).trans_eq
  change _ = D/(((m+1).factorial:ℝ)*κ^(m+1))
  have factorial_scale (j : ℕ) (X : ℝ) : κ⁻¹^(j+1)/(j.factorial:ℝ)*(((j:ℝ)+1)⁻¹*X) =
      X / (((j+1).factorial:ℝ)*κ^(j+1)) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  exact factorial_scale m D

/-- Integrate the signed finite remainder against its genuine positive cycle moment. -/
theorem stage4_uniform_trace_cycle_error (d a J : ℕ) (hd : 1 ≤ d) (hk : 2*J+2 ≤ 2*d)
    (B : ℝ) (q : Profile) (hq : norm4 (d:ℝ) q ≤ B) (κ : ℝ) (hκ : 0 < κ) :
    |T κ hκ q (a+2) q - ∑ r ∈ range (J+1), C (a+2) r q / κ^(2*a+3+2*r)| ≤
      shiftConstant d (a+2)*moment (a+2) (2*J+2)*B^(a+2) /
        ((2:ℝ)^(a+2) * ((2*J+2).factorial:ℝ) * κ^(2*a+3+(2*J+2))) := by
  let k := 2*J+2
  let V := shiftConstant d (a+2)*B^(a+2)/((k.factorial:ℝ)*κ^k)
  have hT := stage4_cycle_value_taylor.2.2.1 a J q κ hκ
  have hM := (stage4_cycle_moments (a+1) k (by omega)).2.2.1
  have hR : |∫ y : Fin (a+1) → ℝ, Real.exp (-L y)*cycleTaylorR y q κ J| ≤ V*moment (a+2) k := calc
    _ ≤ ∫ y : Fin (a+1) → ℝ, |Real.exp (-L y)*cycleTaylorR y q κ J| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y : Fin (a+1) → ℝ => Real.exp (-L y)*cycleTaylorR y q κ J)
    _ ≤ ∫ y : Fin (a+1) → ℝ, V*(Real.exp (-L y)*(∑ i, |y i|)^k) := by
      apply integral_mono hT.2.2.1.abs (hM.const_mul V)
      intro y
      change |Real.exp (-L y)*cycleTaylorR y q κ J| ≤ V*(Real.exp (-L y)*(∑ i, |y i|)^k)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h := stage4_uniform_cycle_taylor_error d (a+1) J hd (by omega) hk B q hq y κ hκ
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by dsimp [V,k]; ring)
    _ = _ := by rw [integral_const_mul]; rfl
  rw [hT.2.2.2.1, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(a+2)*κ^(2*a+3))]
  refine (div_le_div_of_nonneg_right hR (by positivity)).trans_eq ?_
  dsimp only [V,k]
  rw [pow_add κ (2*a+3) (2*J+2)]
  ring

private def degreeError (n ℓ : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile) : ℝ :=
  T κ hκ q ℓ q - ∑ r ∈ range (n+2-ℓ), C ℓ r q / κ^(2*ℓ-1+2*r)

private def degreeErrorBound (n ℓ : ℕ) (B : ℝ) : ℝ :=
  let k := 2*(n+2-ℓ)
  shiftConstant (n-1) ℓ * moment ℓ k * B^ℓ /
    ((ℓ:ℝ) * (2:ℝ)^ℓ * (k.factorial:ℝ))

/-- Separate the finite integrated remainders and the infinite trace tail at degree n+2. -/
theorem stage4_nonlinear_remainder_split (n : ℕ) (hn : 2 ≤ n) (κ : ℝ) (hκ : 0 < κ)
    (q : Profile) (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    mathcalN κ hκ n q =
      (∑ ℓ ∈ Icc 3 (n+1), (-1:ℝ)^ℓ/(ℓ:ℝ) *
        (T κ hκ q ℓ q - ∑ r ∈ range (n+2-ℓ), C ℓ r q / κ^(2*ℓ-1+2*r))) +
      ∑' k : ℕ, alphaTerm κ hκ (k+n) (schwartzToHMinusOne q) := by
  let w := fun ℓ : ℕ => (-1:ℝ)^ℓ / (ℓ:ℝ)
  let t := fun ℓ : ℕ => w ℓ * T κ hκ q ℓ q
  let c := fun ℓ : ℕ => ∑ r ∈ range (n+2-ℓ), C ℓ r q / κ^(2*ℓ-1+2*r)
  let tail := ∑' k : ℕ, alphaTerm κ hκ (k+n) (schwartzToHMinusOne q)
  have hs : Summable (fun k : ℕ => alphaTerm κ hκ (k+1) (schwartzToHMinusOne q)) :=
    (summable_nat_add_iff 1).mpr (alphaTerm_summable κ hκ _ ha)
  have hN : N κ hκ q = (∑ ℓ ∈ Icc 3 (n+1), t ℓ) + tail := by
    rw [N, ← hs.sum_add_tsum_nat_add (n-1)]
    congr 1
    · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show n+1+1-3=n-1 by omega]
      apply sum_congr rfl
      intro j _
      rw [Nat.add_comm 3 j]
      rfl
    · dsimp only [tail]
      apply tsum_congr
      intro k
      rw [show k+(n-1)+1=k+n by omega]
  have hcoef := stage4_regroup_trace_values (n-1) κ hκ q
  rw [show n-1+2=n+1 by omega, show n-1+3=n+2 by omega] at hcoef
  have hset : Finset.Ico 1 n = Icc 1 (n-1) := by ext j; simp; omega
  rw [mathcalN, hN, hset, ← hcoef]
  have hC (ℓ : ℕ) : w ℓ * c ℓ = ∑ r ∈ range (n+2-ℓ),
      (-1:ℝ)^ℓ/(ℓ:ℝ)*C ℓ r q/κ^(2*ℓ-1+2*r) := by
    dsimp only [c,w]
    rw [mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  change ((∑ ℓ ∈ Icc 3 (n+1), t ℓ)+tail) - _ =
      (∑ ℓ ∈ Icc 3 (n+1), w ℓ*(T κ hκ q ℓ q - c ℓ)) + tail
  simp_rw [mul_sub, hC]
  rw [sum_sub_distrib]
  dsimp only [t]
  ring

private lemma retained_degree_bound (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : ℓ ∈ Icc 3 (n+1))
    (B : ℝ) (q : Profile) (hq : norm4 ((n-1:ℕ):ℝ) q ≤ B) (κ : ℝ) (hκ : 0 < κ) :
    |(-1:ℝ)^ℓ/(ℓ:ℝ) * degreeError n ℓ κ hκ q| ≤ degreeErrorBound n ℓ B / κ^(2*n+3) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, ℓ=a+2 := ⟨ℓ-2, by omega⟩
  let J := n+1-(a+2)
  have hk : 2*J+2 ≤ 2*(n-1) := by dsimp [J]; omega
  have h := stage4_uniform_trace_cycle_error (n-1) a J (by omega) hk B q hq κ hκ
  have hlen : n+2-(a+2)=J+1 := by dsimp [J]; omega
  rw [degreeError, hlen, show 2*(a+2)-1=2*a+3 by omega, abs_mul, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [degreeErrorBound, show 2*(n+2-(a+2))=2*J+2 by dsimp [J]; omega,
    show 2*a+3+(2*J+2)=2*n+3 by dsimp [J]; omega]
  ring

/-- The explicit E(n,B) is uniform on the whole H^{n−1} ball under HS-smallness. -/
theorem stage4_profile_remainder :
  ∀ (n : ℕ), 2 ≤ n → ∀ B : ℝ, 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), 1 ≤ κ →
    ∀ q : Profile, norm4 ((n-1:ℕ):ℝ) q ≤ B →
      ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3 →
        |mathcalN κ hκ n q| ≤ E n B / κ^(2*n+3) := by
  intro n hn B hB κ hκ _hk q hq hsmall
  have ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ := hsmall.trans_lt (by norm_num)
  have ht := stage4_uniform_degree_remainder n hn B hB κ hκ q hq hsmall
  rw [stage4_nonlinear_remainder_split n hn κ hκ q ha, E, add_div, sum_div]
  apply (abs_add_le _ _).trans
  apply add_le_add _ ht
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ℓ hℓ => retained_degree_bound n ℓ hn hℓ B q hq κ hκ)

end KdV
