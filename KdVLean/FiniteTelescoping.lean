import KdVLean.BracketPartialSums
import KdVLean.AdjacentTraceIdentity

/-!
# Finite telescoping of the original bracket partial sums

The adjacent-order identity cancels neighboring degrees in the finite sum.
No convergence, alpha differentiability, or smallness hypothesis is used.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- The finite source interval adds precisely its next signed summand. -/
theorem B_succ (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (N : ℕ) (hN : 1 ≤ N) :
    B κ hκ q (N + 1) = B κ hκ q N + (-1 : ℝ) ^ (N + 1) *
      (T κ hκ q (N + 1) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) +
        T κ hκ q (N + 1) (schwartzNonlinearKdV q)) := by
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1) _

/-- C01: the source finite bracket sum telescopes to its signed terminal nonlinear trace. -/
theorem B_eq_terminal_trace (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (N : ℕ) (hN : 2 ≤ N) :
    B κ hκ q N = (-1 : ℝ) ^ N * T κ hκ q N (schwartzNonlinearKdV q) := by
  induction N, hN using Nat.le_induction with
  | base => simp [B, T_two_airy_eq_zero]
  | succ N hN ih =>
    rw [B_succ κ hκ q N (by omega), ih,
      T_airy_eq_T_nonlinear_prev κ hκ q (N + 1) (by omega), Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

end KdV
