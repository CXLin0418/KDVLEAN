import KdVLean.Stage5.QuadraticCycle
import KdVLean.Stage5.UniformTaylor

/-! Decomposition of the corrected remainder and the original-parameter trace tail. -/

noncomputable section
open Finset KdV.OperatorIdeals
namespace KdV.Stage5

/-- Error after retaining the coefficients through r=n+1−ℓ in one trace degree. -/
def degreeError (n ℓ : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile) : ℝ :=
  (powerTrace κ hκ (ℓ-2) (toSobolev (-1) q)).re -
    ∑ r ∈ range (n+2-ℓ), localC ℓ r q / κ^(2*ℓ-1+2*r)

theorem corrected_remainder_split : ∀ (n : ℕ), 2 ≤ n → ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile),
    toSobolev (-1) q ∈ alphaDomain κ hκ →
    correctedRemainder κ hκ n q = quadraticCorrection κ hκ q +
      (∑ ℓ ∈ Icc 3 (n+1), (-1 : ℝ)^ℓ/(ℓ : ℝ)*degreeError n ℓ κ hκ q) +
      ∑' k : ℕ, alphaTerm κ hκ (k+n) (toSobolev (-1) q) := by
  intro n hn κ hκ q ha
  let w := fun ℓ : ℕ => (-1:ℝ)^ℓ / (ℓ:ℝ)
  let t := fun ℓ : ℕ => w ℓ * (powerTrace κ hκ (ℓ-2) (toSobolev (-1) q)).re
  let c := fun ℓ : ℕ => ∑ r ∈ range (n+2-ℓ), localC ℓ r q / κ^(2*ℓ-1+2*r)
  let tail := ∑' k : ℕ, alphaTerm κ hκ (k+n) (toSobolev (-1) q)
  have hs : Summable (fun k : ℕ => alphaTerm κ hκ (k+1) (toSobolev (-1) q)) :=
    (summable_nat_add_iff 1).mpr ((alphaTerm_norm_summable κ hκ _ ha).of_norm)
  have hN : nonlinearTrace κ hκ (toSobolev (-1) q) = (∑ ℓ ∈ Icc 3 (n+1), t ℓ) + tail := by
    rw [nonlinearTrace, ← hs.sum_add_tsum_nat_add (n-1)]
    congr 1
    · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show n+1+1-3=n-1 by omega]
      apply sum_congr rfl
      intro j _
      rw [Nat.add_comm 3 j]
      simp [t,w,alphaTerm, show j+3-2=j+1 by omega, show j+1+2=j+3 by omega]
    · dsimp only [tail]
      apply tsum_congr
      intro k
      rw [show k+(n-1)+1=k+n by omega]
  have hcoef := regroup_local_coefficients (n-1) q κ
  rw [show n-1+2=n+1 by omega, show n-1+3=n+2 by omega] at hcoef
  have hset : Finset.Ico 1 n = Icc 1 (n-1) := by ext j; simp; omega
  simp_rw [mul_pow] at hcoef
  rw [correctedRemainder, nonlinearRemainder, hN, hset, ← hcoef]
  have hC (ℓ : ℕ) : w ℓ * c ℓ = ∑ r ∈ range (n+2-ℓ),
      (-1:ℝ)^ℓ*localC ℓ r q/((ℓ:ℝ)*κ^(2*ℓ-1+2*r)) := by
    dsimp only [c,w]
    rw [mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  change ((∑ ℓ ∈ Icc 3 (n+1), t ℓ)+tail) - _ + quadraticCorrection κ hκ q = quadraticCorrection κ hκ q +
      (∑ ℓ ∈ Icc 3 (n+1), w ℓ*((powerTrace κ hκ (ℓ-2) (toSobolev (-1) q)).re - c ℓ)) + tail
  simp_rw [mul_sub, hC]
  rw [sum_sub_distrib]
  dsimp only [t]
  ring

theorem uniform_degree_tail : ∀ (n : ℕ), 2 ≤ n → ∀ (B κ : ℝ) (hκ : 0 < κ), 2 ≤ κ → ∀ q : Profile,
    norm4 ((n-1 : ℕ) : ℝ) q ≤ B → ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ≤ 1/3 →
    (∑' k : ℕ, ‖alphaTerm κ hκ (k+n) (toSobolev (-1) q)‖) ≤
      ((5/4 : ℝ)*periodicEmbeddingConstant^n)*B^(n+2)/κ^(2*n+3) := by
  intro n hn B κ hκ hk₂ q hq hsmallHS
  let u := toSobolev (-1) q
  let A := sandwichHS κ hκ u
  let b := ‖toOperator (fourierBasis (T := (1 : ℝ))) A‖
  have hs : ‖A‖ ≤ 1 / 3 := hsmallHS
  have hsmall : b ≤ 1 / 3 := (norm_toOperator_le _ _).trans hs
  have h0 : 0 ≤ b := norm_nonneg _
  have H := (absolute_degree_tail κ hκ u n (by change b < 1; linarith)).2
  have hm : (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) = ‖toSobolev 0 q‖ ^ 2 := by
    rw [← mass_eq_norm_zero_sq]
    simpa [momentQ] using (fourierCoeff_parseval q).tsum_eq.symm
  have hsq := sandwich_hs_l2_bound κ (by linarith) q
  rw [hm] at hsq
  have hop : b ≤ ‖q.toContinuousMap‖ / κ ^ 2 := by
    change ‖toOperator _ (sandwichHS κ hκ (toSobolev (-1) q))‖ ≤ _
    rw [sandwichHS_toOperator_smooth, div_eq_inv_mul]
    exact smoothSandwich_norm_le κ hκ q
  have hden : 1 ≤ ((n : ℝ) + 2) * (1 - b) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr (show b ≤ 1 by linarith))]
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hq
  have hM : ‖toSobolev 0 q‖ ≤ B := by
    rw [← norm4_zero]
    exact (norm4_mono (by positivity : (0 : ℝ) ≤ ((n-1 : ℕ) : ℝ)) q).trans hq
  have hs₁ : norm4 1 q ≤ B := (norm4_mono (by exact_mod_cast (show 1 ≤ n-1 by omega)) q).trans hq
  have hS := (sup_le_shifted_one q).trans (mul_le_mul_of_nonneg_left hs₁ (Real.sqrt_nonneg _))
  calc
    _ ≤ _ := H
    _ ≤ ‖A‖ ^ 2 * b ^ n := div_le_self (mul_nonneg (sq_nonneg _) (pow_nonneg h0 _)) hden
    _ ≤ (5 / (4 * κ ^ 3) * ‖toSobolev 0 q‖ ^ 2) * (‖q.toContinuousMap‖ / κ ^ 2) ^ n :=
      mul_le_mul hsq (pow_le_pow_left₀ h0 hop _) (pow_nonneg h0 _) (by positivity)
    _ ≤ (5 / (4 * κ ^ 3) * B ^ 2) * (periodicEmbeddingConstant * B / κ ^ 2) ^ n := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hS (sq_nonneg _)) _
    _ = _ := by
      rw [div_pow, mul_pow, ← pow_mul, pow_add B n 2, show 2*n+3=3+2*n by omega, pow_add]
      ring

end KdV.Stage5
