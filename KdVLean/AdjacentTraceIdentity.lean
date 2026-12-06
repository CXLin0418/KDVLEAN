import KdVLean.BaseTraceCancellation
import KdVLean.KernelRecurrence
import KdVLean.TraceTranslation

/-!
# The finite adjacent-order trace identity

The degree-two base case and higher-degree kernel recurrence are combined with
translation cancellation. No convergence or smallness hypothesis enters.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- Adjacent-order cancellation in every degree n+2, including the degree-two endpoint. -/
theorem T_airy_eq_T_nonlinear_add_two (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) =
      T κ hκ q (n + 1) (schwartzNonlinearKdV q) := by
  cases n with
  | zero => rw [Nat.zero_add, Nat.zero_add, T_two_airy_eq_zero, T_one_nonlinear_eq_zero]
  | succ n => simpa [Nat.add_assoc, T_deriv_eq_zero] using T_airy_recurrence κ hκ q n

/-- K10: the source adjacent-order trace identity for every integer degree at least two. -/
theorem T_airy_eq_T_nonlinear_prev (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    T κ hκ q ℓ (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) =
      T κ hκ q (ℓ - 1) (schwartzNonlinearKdV q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simpa using T_airy_eq_T_nonlinear_add_two κ hκ q n

end KdV
