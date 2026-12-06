import KdVLean.Stage4.CycleTaylor
import KdVLean.AlphaHighEnergyRemainder

/-! Uniform bounds for the signed spatial sum in the differentiated cycle. -/

noncomputable section
open MeasureTheory Finset KdV.Stage4

namespace KdV

/-- Apply the shifted product estimate with an undifferentiated, unshifted first slot. -/
theorem stage4_shifted_spatial_term_le (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (B : ℝ) (q : Profile) (hB : norm4 (d:ℝ) q ≤ B) (h : ℝ) (y : Fin n → ℝ)
    (a : Fin n → ℕ) (ha : (∑ i, a i) ≤ 2*d) :
    |shiftedSpatialTerm y q h a| ≤ shiftConstant d (n+1) * B^(n+1) := by
  have horders : (∑ i, (Fin.cons 0 a) i) ≤ 2*d := by
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add] using ha
  have hp := stage4_shifted_product d (n+1) hd (by omega) (Fin.cons 0 a) horders
    (Fin.cons 0 (fun j => h*y j)) (fun _ => q)
  have hK : 0 ≤ shiftConstant d (n+1) := by unfold shiftConstant; positivity
  have hnorm : 0 ≤ norm4 (d:ℝ) q := Real.sqrt_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm hB (n+1)) hK)
  simpa only [shiftedSpatialTerm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, iteratedDeriv_zero, add_zero] using hp

/-- The entire signed multinomial sum is bounded on the prescribed lower Sobolev ball. -/
theorem stage4_shifted_taylor_sum_bound :
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ (k : ℕ), k ≤ 2*d →
    ∀ (B : ℝ) (q : Profile), norm4 (d:ℝ) q ≤ B → ∀ (h : ℝ) (y : Fin n → ℝ),
      |shiftedTaylorSum y q h k| ≤ shiftConstant d (n+1) * B^(n+1) * (∑ i, |y i|)^k := by
  intro d n hd hn k hk B q hB h y
  classical
  let C := shiftConstant d (n+1) * B^(n+1)
  let w := fun a : Fin n → ℕ => (Nat.multinomial univ a : ℝ) * ∏ i, |y i|^(a i)
  have hw (a) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
  have hsum : (∑ a ∈ piAntidiag univ k, w a) = (∑ i, |y i|)^k :=
    (sum_pow_eq_sum_piAntidiag univ (fun i => |y i|) k).symm
  unfold shiftedTaylorSum
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ piAntidiag univ k, w a * C := by
      refine sum_le_sum (fun a ha => ?_)
      have horder : (∑ i, a i) ≤ 2*d := (mem_piAntidiag.mp ha).1.le.trans hk
      have hterm := stage4_shifted_spatial_term_le d n hd hn B q hB h y a horder
      rw [abs_mul,abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      simp_rw [abs_pow]
      exact mul_le_mul_of_nonneg_left hterm (hw a)
    _ = _ := by rw [← sum_mul, hsum]; exact mul_comm _ _

/-- Bound all real shift derivatives uniformly on the lower Sobolev ball. -/
theorem stage4_uniform_shifted_derivative :
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ (k : ℕ), k ≤ 2*d →
    ∀ (B : ℝ) (q : Profile), norm4 (d:ℝ) q ≤ B → ∀ (h : ℝ) (y : Fin n → ℝ),
      |iteratedDeriv k (F y q) h| ≤ shiftConstant d (n+1) * B^(n+1) * (∑ i, |y i|)^k := by
  intro d n hd hn k hk B q hB h y
  rw [stage4_cycle_spatial_derivative]
  exact stage4_shifted_taylor_sum_bound d n hd hn k hk B q hB h y

end KdV
