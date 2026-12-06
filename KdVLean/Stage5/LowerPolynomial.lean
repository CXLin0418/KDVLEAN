import KdVLean.Stage5.ShiftedProducts
import KdVLean.Stage5.LocalPolynomials

/-! Coefficientwise bounds for Pₘ on the lower periodic Sobolev ball. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

def lowerCoefficient (m ℓ : ℕ) : ℝ :=
  let k := 2*(m+2-ℓ)
  (2:ℝ)^(2*m+3-ℓ) * shiftConstant (m-1) ℓ * Stage4.moment ℓ k /
    ((ℓ:ℝ) * (k.factorial:ℝ))

def lowerPolynomial (m : ℕ) (B : ℝ) : ℝ :=
  ∑ ℓ ∈ Icc 3 (m+2), lowerCoefficient m ℓ * B^ℓ

theorem coefficient_lower_ball : ∀ (d n r : ℕ), 1 ≤ d → r ≤ d → ∀ (B : ℝ) (q : Profile), norm4 (d : ℝ) q ≤ B →
    |localC (n+2) r q| ≤ shiftConstant d (n+2) * Stage4.moment (n+2) (2*r) * B^(n+2) /
      ((2 : ℝ)^(n+2) * ((2*r).factorial : ℝ)) := by
  intro d n r hd hr B q hq
  let V := shiftConstant d (n+2) * B^(n+2)
  have hm := (stage4_cycle_moments (n+1) (2*r) (by omega)).2.2.1
  have hi := cycle_jet_integrable (n+1) (by omega) q (2*r)
  rw [localC, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(n+2) * ((2*r).factorial:ℝ))]
  rw [show n+2-1=n+1 by omega]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∫ y : Fin (n+1) → ℝ, |Real.exp (-Stage4.L y) * iteratedDeriv (2*r) (periodicF q.toContinuousMap y) 0| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y : Fin (n+1) → ℝ => Real.exp (-Stage4.L y) * iteratedDeriv (2*r) (periodicF q.toContinuousMap y) 0)
    _ ≤ ∫ y : Fin (n+1) → ℝ, V * (Real.exp (-Stage4.L y) * (∑ i, |y i|)^(2*r)) := by
      apply integral_mono hi.abs (hm.const_mul V)
      intro y
      change |Real.exp (-Stage4.L y) * iteratedDeriv (2*r) (periodicF q.toContinuousMap y) 0| ≤ V*(Real.exp (-Stage4.L y)*(∑ i, |y i|)^(2*r))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h := uniform_cycle_derivative d (n+1) hd (by omega) (2*r) (by omega) B q hq 0 y
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by dsimp [V]; ring)
    _ = _ := by
      rw [integral_const_mul]
      simp only [Stage4.moment]
      dsimp [V]; ring

private lemma lower_coefficient_nonneg (m ℓ : ℕ) : 0 ≤ lowerCoefficient m ℓ := by
  have hK : 0 ≤ shiftConstant (m-1) ℓ :=
    mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hL : 0 ≤ Stage4.moment ℓ (2*(m+2-ℓ)) := integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (sum_nonneg fun i _ => abs_nonneg (y i)) _)
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hK) hL) (by positivity)

private lemma lower_P (m : ℕ) (q : Profile) (B : ℝ) (hc : ∀ ℓ ∈ Icc 3 (m+2),
    |localC ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * Stage4.moment ℓ (2*(m+2-ℓ)) * B^ℓ /
      ((2:ℝ)^ℓ * ((2*(m+2-ℓ)).factorial:ℝ))) :
    |P m q| ≤ lowerPolynomial m B := by
  let f := fun ℓ : ℕ => (-1:ℝ)^(m+ℓ) / (ℓ:ℝ) * localC ℓ (m+2-ℓ) q
  calc
    _ = (2:ℝ)^(2*m+3) * |∑ ℓ ∈ Icc 3 (m+2), f ℓ| := by
      simp only [P, f, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(2*m+3))]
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

theorem polynomial_lower_bound : ∀ (m : ℕ), 2 ≤ m →
    (∀ ℓ ∈ Icc 3 (m+2), 0 ≤ lowerCoefficient m ℓ) ∧
    (∀ B : ℝ, 0 ≤ B → 0 ≤ lowerPolynomial m B) ∧
    MonotoneOn (lowerPolynomial m) (Set.Ici 0) ∧
    ∀ (B : ℝ) (q : Profile), norm4 ((m-1:ℕ):ℝ) q ≤ B →
      (∀ ℓ ∈ Icc 3 (m+2),
        |localC ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * Stage4.moment ℓ (2*(m+2-ℓ)) * B^ℓ /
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
        |localC ℓ (m+2-ℓ) q| ≤ shiftConstant (m-1) ℓ * Stage4.moment ℓ (2*(m+2-ℓ)) * B^ℓ /
          ((2:ℝ)^ℓ * ((2*(m+2-ℓ)).factorial:ℝ)) := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, ℓ=n+2 := ⟨ℓ-2, by omega⟩
      exact coefficient_lower_ball (m-1) n (m+2-(n+2)) (by omega) (by omega) B q hq
    exact ⟨hc, lower_P m q B hc⟩

end KdV.Stage5
