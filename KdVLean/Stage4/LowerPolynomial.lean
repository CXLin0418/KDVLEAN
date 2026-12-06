import KdVLean.Stage4.TracePolynomials
import KdVLean.Stage4.UniformCycleDerivative

/-! Exact lower-Sobolev coefficient estimates for the nonlinear Hamiltonian polynomials. -/
noncomputable section
open KdV KdV.Stage4 Finset
namespace KdV.Stage4

def lowerCoefficient (m ℓ : ℕ) : ℝ :=
  let k := 2*(m+2-ℓ)
  (2:ℝ)^(2*m+3-ℓ) * shiftConstant (m-1) ℓ * moment ℓ k /
    ((ℓ:ℝ) * (k.factorial:ℝ))

def lowerPolynomial (m : ℕ) (B : ℝ) : ℝ :=
  ∑ ℓ ∈ Icc 3 (m+2), lowerCoefficient m ℓ * B^ℓ

end KdV.Stage4

open MeasureTheory Finset
namespace KdV
open Stage4

theorem stage4_shiftConstant_nonneg (d ℓ : ℕ) : 0 ≤ shiftConstant d ℓ := by
  unfold shiftConstant
  positivity

theorem stage4_moment_nonneg (ℓ k : ℕ) : 0 ≤ moment ℓ k :=
  integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (sum_nonneg fun i _ => abs_nonneg (y i)) _)

/-- Integrate the uniform spatial derivative estimate at zero shift. -/
theorem stage4_C_lower_ball (d n r : ℕ) (hd : 1 ≤ d) (hr : r ≤ d) (B : ℝ) (q : Profile)
    (hq : norm4 (d:ℝ) q ≤ B) :
    |C (n+2) r q| ≤ shiftConstant d (n+2) * moment (n+2) (2*r) * B^(n+2) /
      ((2:ℝ)^(n+2) * ((2*r).factorial:ℝ)) := by
  let V := shiftConstant d (n+2) * B^(n+2)
  have hm := (stage4_cycle_moments (n+1) (2*r) (by omega)).2.2.1
  have hi := (stage4_cycle_value_taylor.2.2.1 n 0 q 1 zero_lt_one).2.1 (2*r)
  rw [C, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(n+2) * ((2*r).factorial:ℝ))]
  rw [show n+2-1=n+1 by omega]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∫ y : Fin (n+1) → ℝ, |Real.exp (-L y) * iteratedDeriv (2*r) (F y q) 0| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y : Fin (n+1) → ℝ => Real.exp (-L y) * iteratedDeriv (2*r) (F y q) 0)
    _ ≤ ∫ y : Fin (n+1) → ℝ, V * (Real.exp (-L y) * (∑ i, |y i|)^(2*r)) := by
      apply integral_mono hi.abs (hm.const_mul V)
      intro y
      change |Real.exp (-L y) * iteratedDeriv (2*r) (F y q) 0| ≤ V*(Real.exp (-L y)*(∑ i, |y i|)^(2*r))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h := stage4_uniform_shifted_derivative d (n+1) hd (by omega) (2*r) (by omega) B q hq 0 y
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by dsimp [V]; ring)
    _ = _ := by
      rw [integral_const_mul]
      simp only [moment, show n+2-1=n+1 by omega]
      dsimp [V]; ring

private lemma lower_coefficient_nonneg (m ℓ : ℕ) : 0 ≤ lowerCoefficient m ℓ := by
  unfold lowerCoefficient
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (stage4_shiftConstant_nonneg _ _))
    (stage4_moment_nonneg _ _)) (by positivity)

private lemma lower_P (m : ℕ) (q : Profile) (B : ℝ) (hc : ∀ ℓ ∈ Icc 3 (m+2),
    |C ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * moment ℓ (2*(m+2-ℓ)) * B^ℓ /
      ((2:ℝ)^ℓ * ((2*(m+2-ℓ)).factorial:ℝ))) :
    |P m q| ≤ lowerPolynomial m B := by
  let f := fun ℓ : ℕ => (-1:ℝ)^ℓ / (ℓ:ℝ) * C ℓ (m+2-ℓ) q
  have hn := congrArg abs (stage4_P_normalized m q)
  change |(-1:ℝ)^m * P m q / 2^(2*m+3)| = |∑ ℓ ∈ Icc 3 (m+2), f ℓ| at hn
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*m+3))] at hn
  have hp := (div_eq_iff (by positivity : (2:ℝ)^(2*m+3) ≠ 0)).1 hn
  calc
    _ = (2:ℝ)^(2*m+3) * |∑ ℓ ∈ Icc 3 (m+2), f ℓ| := hp.trans (mul_comm _ _)
    _ ≤ (2:ℝ)^(2*m+3) * ∑ ℓ ∈ Icc 3 (m+2), |f ℓ| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_sum,lowerPolynomial]
      apply sum_le_sum
      intro ℓ hℓ
      obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
      have hpos : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      simp only [f,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos hpos]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc ℓ hℓ) (by positivity : 0 ≤ 1/(ℓ:ℝ))) (by positivity)).trans_eq ?_
      have hpwr : (2:ℝ)^(2*m+3) = 2^(2*m+3-ℓ)*2^ℓ := by
        rw [← pow_add, show 2*m+3-ℓ+ℓ = 2*m+3 by omega]
      rw [hpwr, lowerCoefficient]
      field_simp

/-- The exact manuscript polynomial bounds every member of the lower Sobolev ball. -/
theorem stage4_polynomial_lower_bound :
  ∀ (m : ℕ), 2 ≤ m →
    (∀ ℓ ∈ Icc 3 (m+2), 0 ≤ lowerCoefficient m ℓ) ∧
    (∀ B : ℝ, 0 ≤ B → 0 ≤ lowerPolynomial m B) ∧
    MonotoneOn (lowerPolynomial m) (Set.Ici 0) ∧
    ∀ (B : ℝ) (q : Profile), norm4 ((m-1:ℕ):ℝ) q ≤ B →
      (∀ ℓ ∈ Icc 3 (m+2),
        |C ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * moment ℓ (2*(m+2-ℓ)) * B^ℓ /
          ((2:ℝ)^ℓ * ((2*(m+2-ℓ)).factorial:ℝ))) ∧
      |P m q| ≤ lowerPolynomial m B := by
  intro m hm
  refine ⟨fun ℓ _ => lower_coefficient_nonneg m ℓ, ?_, ?_, ?_⟩
  · intro B hB
    exact sum_nonneg fun ℓ _ => mul_nonneg (lower_coefficient_nonneg m ℓ) (pow_nonneg hB ℓ)
  · intro x hx y _ hxy
    apply sum_le_sum
    intro ℓ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy ℓ) (lower_coefficient_nonneg m ℓ)
  · intro B q hq
    have hc (ℓ : ℕ) (hℓ : ℓ ∈ Icc 3 (m+2)) :
        |C ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * moment ℓ (2*(m+2-ℓ)) * B^ℓ /
          ((2:ℝ)^ℓ * ((2*(m+2-ℓ)).factorial:ℝ)) := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, ℓ=n+2 := ⟨ℓ-2, by omega⟩
      exact stage4_C_lower_ball (m-1) n (m+2-(n+2)) (by omega) (by omega) B q hq
    exact ⟨hc, lower_P m q B hc⟩

end KdV
