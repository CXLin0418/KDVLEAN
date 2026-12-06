import KdVLean.SandwichExtension
import KdVLean.OperatorIdeals.TracePowers

/-!
# The direct trace-series definition of alpha

The degree is n+2, so every traced power is an actual trace-class operator.
The total real tsum definition does not assert convergence outside the open
HS-smallness domain. Summability and calculus are separate obligations.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals

namespace KdV

/-- The source admissible set, using the HS norm of the actual rough-potential sandwich. -/
def alphaDomain (κ : ℝ) (hκ : 0 < κ) : Set HMinusOne :=
  {q | ‖A κ hκ q‖ < 1}

/-- A01: the admissible set is open in the existing real H-minus-one norm topology. -/
theorem isOpen_alphaDomain (κ : ℝ) (hκ : 0 < κ) : IsOpen (alphaDomain κ hκ) := by
  exact isOpen_lt (A κ hκ).continuous.norm continuous_const

@[simp]
theorem mem_alphaDomain (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    q ∈ alphaDomain κ hκ ↔ ‖A κ hκ q‖ < 1 := Iff.rfl

/-- The real part of the source trace term, with the degree cast before division. -/
def alphaTerm (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) : ℝ :=
  ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) *
    (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (tcPow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) n)).re

/-- A01: the direct real trace series; analytic assertions require membership in alphaDomain. -/
def alpha (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) : ℝ :=
  ∑' n : ℕ, alphaTerm κ hκ n q

/-- The admissible set contains the zero profile. -/
@[simp]
theorem zero_mem_alphaDomain (κ : ℝ) (hκ : 0 < κ) :
    (0 : HMinusOne) ∈ alphaDomain κ hκ := by
  simp

/-- The first term is the source quadratic term, with positive sign and degree two. -/
theorem alphaTerm_zero (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    alphaTerm κ hκ 0 q = (1 / 2 : ℝ) * ‖A κ hκ q‖ ^ 2 := by
  simp [alphaTerm, trace_tcPow_zero _ _ (A_selfAdjoint κ hκ q), -Complex.ofReal_pow]

end KdV
