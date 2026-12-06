import KdVLean.AlphaDefinition
import KdVLean.SandwichAdmissibility
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Absolute convergence and reality of the direct trace series

The source degree is n+2. Convergence is proved on the actual HS-smallness
domain, and the real-valued definition is identified with the complex series.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals

namespace KdV

/-- The complex source summand, using the same actual trace-class power as alphaTerm. -/
def alphaTraceTerm (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) : ℂ :=
  ((-1 : ℂ) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) *
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (tcPow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) n)

/-- Each complex summand is exactly the real term, by actual self-adjointness of A. -/
theorem alphaTraceTerm_eq_ofReal (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    alphaTraceTerm κ hκ n q = (alphaTerm κ hκ n q : ℂ) := by
  have hi := trace_tcPow_im_eq_zero
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q)
    (A_selfAdjoint κ hκ q) n
  simp only [alphaTraceTerm, alphaTerm, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
  congr 1
  exact Complex.ext rfl hi

/-- The actual power trace is bounded by the corresponding HS-norm power. -/
theorem norm_trace_A_pow_le (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) (n : ℕ) :
    ‖TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (tcPow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) n)‖ ≤
        ‖A κ hκ q‖ ^ (n + 2) := by
  refine (norm_trace_tcPow_le
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) n).trans ?_
  rw [pow_add, mul_comm (‖A κ hκ q‖ ^ n) (‖A κ hκ q‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_toOperator_le (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        (A κ hκ q)) n) (sq_nonneg ‖A κ hκ q‖)

/-- The source summand bound, retaining the positive degree in the denominator. -/
theorem norm_alphaTraceTerm_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    ‖alphaTraceTerm κ hκ n q‖ ≤ ‖A κ hκ q‖ ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
  simp only [alphaTraceTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (norm_trace_A_pow_le κ hκ q n) (by positivity)

/-- The real series term obeys exactly the same source majorant. -/
theorem norm_alphaTerm_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    ‖alphaTerm κ hκ n q‖ ≤ ‖A κ hκ q‖ ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
  simpa [alphaTraceTerm_eq_ofReal] using norm_alphaTraceTerm_le κ hκ n q

/-- Removing the degree denominator gives the geometric majorant used for convergence. -/
theorem norm_alphaTraceTerm_le_geometric (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q : HMinusOne) : ‖alphaTraceTerm κ hκ n q‖ ≤ ‖A κ hκ q‖ ^ (n + 2) := by
  exact (norm_alphaTraceTerm_le κ hκ n q).trans
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n + 2 by omega)))

/-- A02: the complex source series is absolutely summable on the actual admissible set. -/
theorem alphaTraceTerm_norm_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => ‖alphaTraceTerm κ hκ n q‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_alphaTraceTerm_le_geometric κ hκ n q)
    ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq))

/-- A02: the real-part representation is absolutely summable on the same domain. -/
theorem alphaTerm_norm_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => ‖alphaTerm κ hκ n q‖) := by
  simpa [alphaTraceTerm_eq_ofReal] using alphaTraceTerm_norm_summable κ hκ q hq

/-- A02: the total real definition has a convergent defining series on alphaDomain. -/
theorem alphaTerm_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => alphaTerm κ hκ n q) := by
  exact (alphaTerm_norm_summable κ hκ q hq).of_norm

/-- The corresponding complex source series also converges. -/
theorem alphaTraceTerm_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => alphaTraceTerm κ hκ n q) := by
  exact (alphaTraceTerm_norm_summable κ hκ q hq).of_norm

/-- A02: the real alpha equals the convergent complex series specified by the source. -/
theorem alpha_eq_traceSeries (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    (alpha κ hκ q : ℂ) = ∑' n : ℕ, alphaTraceTerm κ hκ n q := by
  simpa [alphaTraceTerm_eq_ofReal, alpha] using
    (Complex.ofRealCLM.hasSum (alphaTerm_summable κ hκ q hq).hasSum).tsum_eq.symm

/-- The convergent complex trace series is real. -/
theorem alphaTraceSeries_im_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    (∑' n : ℕ, alphaTraceTerm κ hκ n q).im = 0 := by
  exact congrArg Complex.im (alpha_eq_traceSeries κ hκ q hq).symm

/-- A02: the proved pointwise large-kappa condition ensures convergence of alpha's series. -/
theorem alpha_summable_of_kappa_large (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hlarge : 1 + ‖q‖ ^ 2 ≤ κ) : Summable (fun n => alphaTerm κ hκ n q) := by
  exact alphaTerm_summable κ hκ q (A_small_of_kappa_large κ hκ q hlarge)

end KdV
