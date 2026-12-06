import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Linarith

/-!
# Real Schwartz integration by parts

The selected F02 pair uses spatial derivatives and Lebesgue integrals on `ℝ`.
It supports the integration-by-parts step in `lem:mass-hamiltonian-brackets`
of the approved refined guideline. It does not identify a Hamiltonian gradient.
-/

open MeasureTheory

namespace KdV

/-- The elementary antisymmetric pairing of two real Schwartz functions. -/
theorem schwartz_integral_mul_deriv_antisymm
    (q h : SchwartzMap ℝ ℝ) :
    (∫ x : ℝ, q x * deriv (fun y : ℝ => h y) x) =
      -(∫ x : ℝ, h x * deriv (fun y : ℝ => q y) x) := by
  simpa [mul_comm] using
    (SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul q h)

/-- The derivative pairing of a real Schwartz function with itself vanishes. -/
theorem schwartz_integral_mul_deriv_self_eq_zero
    (q : SchwartzMap ℝ ℝ) :
    (∫ x : ℝ, q x * deriv (fun y : ℝ => q y) x) = 0 := by
  linarith only [schwartz_integral_mul_deriv_antisymm q q]

end KdV
