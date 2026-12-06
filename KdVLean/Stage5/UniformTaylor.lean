import KdVLean.Stage5.IntegerOrbit
import KdVLean.Stage5.CycleTaylor

/-! Uniform Taylor and winding errors for the finitely retained trace degrees. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

/-- Coefficient of the uniform ball radius, including both local and winding errors. -/
def retainedConstant (d n J : ℕ) : ℝ :=
  let k := 2*J+2
  let p := 2*n+2*J+5
  shiftConstant d (n+2) * Stage4.moment (n+2) k / ((2 : ℝ)^(n+2)*(k.factorial : ℝ)) +
    (2 : ℝ)^p*(p.factorial : ℝ)*(Real.sqrt 10 / 2)^(n+2)

theorem uniform_cycle_taylor_error : ∀ (d s J : ℕ), 1 ≤ d → 1 ≤ s → 2*J+2 ≤ 2*d →
    ∀ (B : ℝ) (q : Profile), norm4 (d : ℝ) q ≤ B → ∀ (y : Fin s → ℝ) (κ : ℝ), 0 < κ →
    |cycleTaylorR y q κ J| ≤ shiftConstant d (s+1)*B^(s+1)*(∑ i, |y i|)^(2*J+2) /
      (((2*J+2).factorial : ℝ)*κ^(2*J+2)) := by
  intro d s J hd hs hk B q hq y κ hκ
  let m := 2*J+1
  let D := shiftConstant d (s+1)*B^(s+1)*(∑ i, |y i|)^(m+1)
  let g := fun θ : ℝ => (1-θ)^m * iteratedDeriv (m+1) (periodicF q.toContinuousMap y) (θ/κ)
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
    (((contDiff_infty.mp (cycle_smooth s y q) (m+1)).continuous_iteratedDeriv' (m+1)).comp
      (continuous_id.div_const κ))
  have hw : Continuous (fun θ : ℝ => (1-θ)^m*D) := by fun_prop
  have hab : |∫ θ in (0:ℝ)..1, g θ| ≤ (m+1:ℝ)⁻¹ * D := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..1, |g θ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, (1-θ)^m*D := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable ..) (hw.intervalIntegrable ..)
        intro θ hθ
        rw [show |g θ| = (1-θ)^m * |iteratedDeriv (m+1) (periodicF q.toContinuousMap y) (θ/κ)| by
          dsimp only [g]; rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ.2) _)]]
        exact mul_le_mul_of_nonneg_left (uniform_cycle_derivative d s hd hs (m+1) hk B q hq (θ/κ) y)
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

theorem uniform_integrated_taylor_error : ∀ (d n J : ℕ), 1 ≤ d → 2*J+2 ≤ 2*d → ∀ (B : ℝ) (q : Profile), norm4 (d : ℝ) q ≤ B →
    ∀ (κ : ℝ), 0 < κ →
    (∫ y : Fin (n+1) → ℝ, Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J|) /
        ((2 : ℝ)^(n+2) * κ^(2*n+3)) ≤
      shiftConstant d (n+2) * B^(n+2) * Stage4.moment (n+2) (2*J+2) /
        ((2 : ℝ)^(n+2) * ((2*J+2).factorial : ℝ) * κ^(2*n+2*J+5)) := by
  intro d n J hd hk B q hq κ hκ
  let k := 2 * J + 2
  let D := shiftConstant d (n+2) * B^(n+2)
  let E := D / ((k.factorial : ℝ) * κ ^ k)
  let g := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * (∑ i, |y i|) ^ k
  let r := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * cycleTaylorR y q κ J
  have hg : Integrable g := (stage4_cycle_moments (n + 1) k (by omega)).2.2.1
  have hr : Integrable r := (cycle_taylor n J q κ hκ).1
  have he (y : Fin (n + 1) → ℝ) : ‖r y‖ = Real.exp (-Stage4.L y) * |cycleTaylorR y q κ J| := by
    simp only [r, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb (y : Fin (n + 1) → ℝ) : ‖r y‖ ≤ E * g y := by
    rw [he]
    apply (mul_le_mul_of_nonneg_left (uniform_cycle_taylor_error d (n+1) J hd (by omega) hk B q hq y κ hκ) (Real.exp_nonneg _)).trans_eq
    dsimp only [g, E, D, k]
    ring
  have h := integral_mono hr.norm (hg.const_mul E) hb
  simp only [he, integral_const_mul] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3))).trans_eq
  change (D / ((k.factorial : ℝ) * κ ^ k) * Stage4.moment (n + 2) k) / _ = D * Stage4.moment (n + 2) k / _
  rw [show 2 * n + 2 * J + 5 = (2 * n + 3) + k by dsimp [k]; omega, pow_add]
  ring

private lemma exponential_bound (κ : ℝ) (hκ : 0 < κ) (p : ℕ) :
    Real.exp (-(κ / 2)) ≤ ((2 : ℝ) ^ p * (p.factorial : ℝ)) / κ ^ p := by
  have h := Real.pow_div_factorial_le_exp (κ / 2) (by positivity) p
  rw [Real.exp_neg]
  apply (le_div_iff₀ (pow_pos hκ p)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  linarith

theorem uniform_trace_taylor_error : ∀ (d n J : ℕ), 1 ≤ d → 2*J+2 ≤ 2*d → ∀ (B : ℝ) (q : Profile), norm4 (d : ℝ) q ≤ B →
    ∀ (κ : ℝ) (hκ : 2 ≤ κ),
    ‖powerTrace κ (by linarith) n (toSobolev (-1) q) - (cycleCoeffSum n J q κ : ℂ)‖ ≤
      retainedConstant d n J * B^(n+2) / κ^(2*n+2*J+5) := by
  intro d n J hd horder B q hq κ hκ
  have hk : 0 < κ := by linarith
  let p := 2*n+2*J+5
  let E := (2 : ℝ)^p*(p.factorial : ℝ)
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hq
  have hm : ‖toSobolev 0 q‖ ≤ B := by
    rw [← norm4_zero]
    exact (norm4_mono (by positivity : (0 : ℝ) ≤ (d : ℝ)) q).trans hq
  have hp : 1 ≤ κ^(3/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hw : (Real.sqrt 10 * ‖toSobolev 0 q‖ / (2*κ^(3/2 : ℝ)))^(n+2) ≤
      (Real.sqrt 10 / 2 * B)^(n+2) := by
    apply pow_le_pow_left₀ (by positivity) _ _
    calc
      _ ≤ (Real.sqrt 10 * ‖toSobolev 0 q‖)/2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)) (by norm_num)
  have hl := uniform_integrated_taylor_error d n J hd horder B q hq κ hk
  apply (trace_taylor_error n J q κ hκ).trans
  apply (add_le_add hl (mul_le_mul (exponential_bound κ hk p) hw (by positivity) (by positivity))).trans_eq
  dsimp only [retainedConstant, p]
  rw [mul_pow]
  ring

end KdV.Stage5
