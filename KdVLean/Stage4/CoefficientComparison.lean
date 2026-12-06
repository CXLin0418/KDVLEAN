import KdVLean.AlphaHighEnergyCoefficients

open Finset

namespace KdV

/-- Two fixed expansions with eventually equal values have the same normalized coefficients. -/
theorem stage4_scaled_coefficients_agree :
  ∀ (m : ℕ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (K₁ K₂ L C D : ℝ),
    1 ≤ K₁ → 1 ≤ K₂ → 0 ≤ C → 0 ≤ D →
    (∀ κ : ℝ, K₁ ≤ κ →
      |F κ - ∑ j ∈ range (m+1), (-1:ℝ)^j * a j / (2*κ)^(2*j+3)| ≤ C/κ^(2*m+5)) →
    (∀ κ : ℝ, K₂ ≤ κ →
      |G κ - ∑ j ∈ range (m+1), (-1:ℝ)^j * b j / (2*κ)^(2*j+3)| ≤ D/κ^(2*m+5)) →
    (∀ κ : ℝ, L ≤ κ → F κ = G κ) → ∀ j : ℕ, j ≤ m → a j = b j := by
  intro m a b F G K₁ K₂ L C D hK₁ _hK₂ hC hD hF hG hFG j hj
  let c := fun j : ℕ => (-1:ℝ)^j * (a j - b j) / 2^(2*j+3)
  have hsum (κ : ℝ) : (∑ i ∈ range (m+1), c i / κ^(2*i+3)) =
      (∑ i ∈ range (m+1), (-1:ℝ)^i * a i / (2*κ)^(2*i+3)) -
       ∑ i ∈ range (m+1), (-1:ℝ)^i * b i / (2*κ)^(2*i+3) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [c]
    rw [div_div, ← mul_pow, mul_sub, sub_div]
  let K := max K₁ (max K₂ L)
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  have hbound (κ : ℝ) (hκ : K ≤ κ) : |∑ i ∈ range (m+1), c i / κ^(2*i+3)| ≤
      (C+D)/κ^(2*m+5) := by
    rw [hsum, add_div]
    apply (abs_sub_le _ (F κ) _).trans
    apply add_le_add
    · rw [abs_sub_comm]
      exact hF κ ((le_max_left _ _).trans hκ)
    · rw [hFG κ ((le_max_right _ _).trans ((le_max_right _ _).trans hκ))]
      exact hG κ ((le_max_left _ _).trans ((le_max_right _ _).trans hκ))
  have hz := stage4_coefficient_unique m c (C+D) K (add_nonneg hC hD) hK hbound j hj
  simpa [c, sub_eq_zero] using hz

end KdV
