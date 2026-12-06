import KdVLean.SchwartzTrace
import KdVLean.SchwartzCalculus
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The source partial sums and their indexing

This finite definition is shared by the two independent limits. It uses neither
adjacent-order cancellation nor differentiability of the infinite alpha series.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- The source sum from degree two through N, empty when N is below two. -/
def B (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (N : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 2 N, (-1 : ℝ) ^ ℓ *
    (T κ hκ q ℓ (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) +
      T κ hκ q ℓ (schwartzNonlinearKdV q))

/-- The low-degree totalization is exactly the source empty sum. -/
theorem B_eq_zero_of_lt_two (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (N : ℕ) (hN : N < 2) : B κ hκ q N = 0 := by
  simp [B, Finset.Icc_eq_empty_of_lt hN]

/-- C00: the first n terms with degree j+2 are exactly B at n+1, including the empty endpoint. -/
theorem B_eq_reindexed_sum (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    B κ hκ q (n + 1) = ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 2) *
      (T κ hκ q (j + 2) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) +
        T κ hκ q (j + 2) (schwartzNonlinearKdV q)) := by
  rw [B, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show n + 1 + 1 - 2 = n by omega]
  simp [Nat.add_comm]

end KdV
