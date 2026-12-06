import KdVLean.Stage5.PointwiseTaylor

/-! The integrated even Taylor expansion for the true periodic sandwich trace. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

/-- Scaled local contribution for a degree-(n+2) cycle. -/
def scaledCycle (n : ℕ) (q : Profile) (κ : ℝ) : ℝ :=
  (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * periodicF q.toContinuousMap y κ⁻¹) /
    ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3))

/-- The even coefficients through order 2J for a degree-(n+2) trace. -/
def cycleCoeffSum (n J : ℕ) (q : Profile) (κ : ℝ) : ℝ :=
  ∑ r ∈ range (J + 1), localC (n + 2) r q / κ ^ (2 * n + 3 + 2 * r)

private theorem sum_even_cycle_orders (v : ℕ → ℝ) (hv : ∀ i, v (2*i+1) = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), v j) = ∑ r ∈ Finset.range m, v (2*r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,sum_range_succ,sum_range_succ,hv,ih,sum_range_succ,add_zero]

theorem cycle_taylor : ∀ (n J : ℕ) (q : Profile) (κ : ℝ), 0 < κ →
    Integrable (fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * cycleTaylorR y q κ J) ∧
    scaledCycle n q κ = cycleCoeffSum n J q κ +
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * cycleTaylorR y q κ J) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) := by
  intro n J q κ hκ
  let d := n+1
  let m := J+1
  let a := fun (j : ℕ) (y : Fin d → ℝ) => (Real.exp (-Stage4.L y) * iteratedDeriv j (periodicF q.toContinuousMap y) 0) /
    ((j.factorial:ℝ)*κ^j)
  let r := fun y : Fin d → ℝ => Real.exp (-Stage4.L y)*cycleTaylorR y q κ J
  let v := fun j => ∫ y : Fin d → ℝ, a j y
  let f := fun y : Fin d → ℝ => Real.exp (-Stage4.L y)*periodicF q.toContinuousMap y κ⁻¹
  let den := (2:ℝ)^(n+2)*κ^(2*n+3)
  have ha (j : ℕ) : Integrable (a j) := (cycle_jet_integrable _ (Nat.succ_pos n) q j).div_const _
  have hs := integrable_finsetSum (Finset.range (2*m)) (fun j _ => ha j)
  have res := zeroWinding_cycle_integral κ hκ q.toContinuousMap n
  have hf : Integrable f := res.1
  have hj (y : Fin d → ℝ) : f y = (∑ j ∈ Finset.range (2*m), a j y) + r y := by
    unfold f
    rw [cycle_taylor_pointwise _ y q κ J,mul_add,mul_sum]
    congr 1
    rw [show 2*m=2*J+2 by dsimp [m]; omega]
    apply sum_congr rfl
    intro j _
    dsimp [a]; ring
  have hr : Integrable r := (hf.sub hs).congr (ae_of_all _ fun y => by
    change f y - _ = r y; rw [hj]; ring)
  refine ⟨hr,?_⟩
  have hval : (∫ y, f y) = (∑ j ∈ Finset.range (2*m), v j) + ∫ y, r y := by
    simp_rw [hj]
    rw [integral_add hs hr,integral_finsetSum _ (fun j _ => ha j)]
  have hodd (i : ℕ) : v (2*i+1) = 0 := by
    dsimp only [v,a]
    rw [integral_div,cycle_odd_integral _ (Nat.succ_pos n) q _ ⟨i,by omega⟩,zero_div]
  have hev (i : ℕ) : v (2*i)/den = localC (n+2) i q / κ^(2*n+3+2*i) := by
    dsimp only [v,a,den,localC]
    rw [integral_div]
    let V := ∫ y : Fin d → ℝ, Real.exp (-Stage4.L y)*iteratedDeriv (2*i) (periodicF q.toContinuousMap y) 0
    change V/(((2*i).factorial:ℝ)*κ^(2*i))/((2:ℝ)^(n+2)*κ^(2*n+3)) =
      V/((2:ℝ)^(n+2)*((2*i).factorial:ℝ))/κ^(2*n+3+2*i)
    rw [pow_add κ (2*n+3)]
    ring
  change (∫ y, f y)/den = (∑ r ∈ range (J+1), localC (n+2) r q / κ^(2*n+3+2*r)) + (∫ y, r y)/den
  rw [hval, sum_even_cycle_orders v hodd m,add_div,sum_div]
  simp_rw [hev]
  ring

theorem integrated_taylor_error : ∀ (n J : ℕ) (q : Profile) (κ : ℝ), 0 < κ →
    (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J|) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) ≤
      ‖q.toContinuousMap‖ * (cycleDerivativeBound q (2 * J + 2)) ^ (n + 1) *
        Stage4.moment (n + 2) (2 * J + 2) /
          ((2 : ℝ) ^ (n + 2) * ((2 * J + 2).factorial : ℝ) * κ ^ (2 * n + 2 * J + 5)) := by
  intro n J q κ hκ
  let k := 2 * J + 2
  let D := ‖q.toContinuousMap‖ * (cycleDerivativeBound q k) ^ (n + 1)
  let E := D / ((k.factorial : ℝ) * κ ^ k)
  let g := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * (∑ i, |y i|) ^ k
  let r := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * cycleTaylorR y q κ J
  have hg : Integrable g := (stage4_cycle_moments (n + 1) k (by omega)).2.2.1
  have hr : Integrable r := (cycle_taylor n J q κ hκ).1
  have he (y : Fin (n + 1) → ℝ) : ‖r y‖ = Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J| := by
    simp only [r, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb (y : Fin (n + 1) → ℝ) : ‖r y‖ ≤ E * g y := by
    rw [he]
    apply (mul_le_mul_of_nonneg_left (cycle_pointwise_error _ y q κ hκ J) (Real.exp_nonneg _)).trans_eq
    dsimp only [g, E, D, k]
    ring
  have h := integral_mono hr.norm (hg.const_mul E) hb
  simp only [he, integral_const_mul] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3))).trans_eq
  change (D / ((k.factorial : ℝ) * κ ^ k) * Stage4.moment (n + 2) k) / _ = D * Stage4.moment (n + 2) k / _
  rw [show 2 * n + 2 * J + 5 = (2 * n + 3) + k by dsimp [k]; omega, pow_add]
  ring

theorem trace_taylor_error : ∀ (n J : ℕ) (q : Profile) (κ : ℝ) (hκ : 2 ≤ κ),
    ‖powerTrace κ (by linarith) n (toSobolev (-1) q) - (cycleCoeffSum n J q κ : ℂ)‖ ≤
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J|) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) +
      Real.exp (-(κ / 2)) * (Real.sqrt 10 * ‖toSobolev 0 q‖ / (2 * κ ^ (3 / 2 : ℝ))) ^ (n + 2) := by
  intro n J q κ hκ
  have hk : 0 < κ := by linarith
  let r := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * cycleTaylorR y q κ J
  let den := (2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)
  have hd : 0 < den := by dsimp [den]; positivity
  have ht := (cycle_taylor n J q κ hk).2
  have hlocal : ‖(scaledCycle n q κ : ℂ) - (cycleCoeffSum n J q κ : ℂ)‖ ≤
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J|) / den := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ht, add_sub_cancel_left, abs_div, abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [r, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using norm_integral_le_integral_norm r
  calc
    _ ≤ ‖powerTrace κ hk n (toSobolev (-1) q) - (scaledCycle n q κ : ℂ)‖ +
        ‖(scaledCycle n q κ : ℂ) - (cycleCoeffSum n J q κ : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := (add_le_add (trace_cycle_comparison κ hκ q n) hlocal).trans_eq (add_comm _ _)

private lemma exponential_bound (κ : ℝ) (hκ : 0 < κ) (p : ℕ) :
    Real.exp (-(κ / 2)) ≤ ((2 : ℝ) ^ p * (p.factorial : ℝ)) / κ ^ p := by
  have h := Real.pow_div_factorial_le_exp (κ / 2) (by positivity) p
  rw [Real.exp_neg]
  apply (le_div_iff₀ (pow_pos hκ p)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  linarith

theorem trace_taylor_asymptotic : ∀ (n J : ℕ) (q : Profile), ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ) (hκ : 2 ≤ κ),
    ‖powerTrace κ (by linarith) n (toSobolev (-1) q) - (cycleCoeffSum n J q κ : ℂ)‖ ≤
      C / κ ^ (2 * n + 2 * J + 5) := by
  intro n J q
  let p := 2 * n + 2 * J + 5
  let k := 2 * J + 2
  let A := ‖q.toContinuousMap‖ * (cycleDerivativeBound q k) ^ (n + 1) * Stage4.moment (n + 2) k /
    ((2 : ℝ) ^ (n + 2) * (k.factorial : ℝ))
  let B := (Real.sqrt 10 * ‖toSobolev 0 q‖ / 2) ^ (n + 2)
  let E := (2 : ℝ) ^ p * (p.factorial : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨|A| + E * B, add_nonneg (abs_nonneg _) (mul_nonneg (by dsimp [E]; positivity) hB), ?_⟩
  intro κ hκ
  have hk : 0 < κ := by linarith
  have hp : 1 ≤ κ ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hw : (Real.sqrt 10 * ‖toSobolev 0 q‖ / (2 * κ ^ (3 / 2 : ℝ))) ^ (n + 2) ≤ B := by
    apply pow_le_pow_left₀ (by positivity) _ _
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl := integrated_taylor_error n J q κ hk
  apply (trace_taylor_error n J q κ hκ).trans
  apply (add_le_add hl (mul_le_mul (exponential_bound κ hk p) hw (by positivity) (by positivity))).trans
  rw [add_div]
  apply add_le_add
  · change _ ≤ |A| / κ ^ p
    rw [← div_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg hk.le _)
  · change E / κ ^ p * B ≤ E * B / κ ^ p
    exact le_of_eq (by ring)

end KdV.Stage5
