import KdVLean.ResolventCycleTrace
import KdVLean.SchwartzTranslation
import KdVLean.OperatorIdeals.TracePolynomial
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation cancellation of the finite mixed trace

Simultaneous translation of all cycle coordinates proves invariance of the
actual trace polynomial. Its real derivative along the H-minus-one translation
curve gives the source identity T_ell(q') = 0, without a smallness hypothesis.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals
open scoped SchwartzMap

namespace KdV

/-- Translation of every profile is simultaneous translation of the cycle coordinates. -/
theorem mixedCycleKernel_translate (κ a : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    mixedCycleKernel κ (schwartzTranslate a q) (schwartzTranslate a h) n x =
      mixedCycleKernel κ q h n (x + fun _ => a) := by
  simp [mixedCycleKernel_eq]

/-- Lebesgue translation invariance preserves the complete mixed cycle integral. -/
theorem integral_mixedCycleKernel_translate (κ a : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x, mixedCycleKernel κ (schwartzTranslate a q) (schwartzTranslate a h) n x) =
      ∫ x, mixedCycleKernel κ q h n x := by
  simpa [mixedCycleKernel_translate] using
    integral_add_right_eq_self (mixedCycleKernel κ q h n) (fun _ => a)

/-- Simultaneously translating the two real profiles preserves the actual mixed trace. -/
theorem T_translation_invariant (κ : ℝ) (hκ : 0 < κ) (a : ℝ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ (schwartzTranslate a q) (n + 2) (schwartzTranslate a h) =
      T κ hκ q (n + 2) h := by
  simpa [T_eq_cycle_integral] using integral_mixedCycleKernel_translate κ a q h n

/-- K07: the actual complex trace of every positive trace-class power is translation invariant. -/
theorem tracePow_translation_invariant (κ : ℝ) (hκ : 0 < κ) (a : ℝ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    tracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne (schwartzTranslate a q))) =
      tracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne q)) := by
  simpa [ofReal_T, TTraceClass, tracePow, tcPow] using
    congrArg Complex.ofReal (T_translation_invariant κ hκ a q q n)

/-- The real trace polynomial used by the real chain rule has the same invariance. -/
theorem realTracePow_translation_invariant (κ : ℝ) (hκ : 0 < κ) (a : ℝ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    realTracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne (schwartzTranslate a q))) =
      realTracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne q)) := by
  exact congrArg Complex.re (tracePow_translation_invariant κ hκ a q n)

/-- The real derivative of the translated finite trace has the source degree factor. -/
theorem hasDerivAt_tracePow_translate (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    HasDerivAt (fun a : ℝ =>
      realTracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne (schwartzTranslate a q))))
      (((n + 2 : ℕ) : ℝ) * T κ hκ q (n + 2) (schwartz_deriv q)) 0 := by
  simpa [Function.comp_def, T_add_two] using
    (realTracePow_hasFDerivAt (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
      (A κ hκ (schwartzToHMinusOne (schwartzTranslate 0 q)))).comp_hasDerivAt 0
        ((A κ hκ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_translate_hminusOne q))

/-- K07: inserting the spatial derivative of q gives zero at every source degree at least two. -/
theorem T_deriv_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) (schwartz_deriv q) = 0 := by
  have hz : HasDerivAt (fun a : ℝ =>
      realTracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
        (A κ hκ (schwartzToHMinusOne (schwartzTranslate a q)))) 0 0 := by
    exact (hasDerivAt_const (0 : ℝ)
        (realTracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n
          (A κ hκ (schwartzToHMinusOne q)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun a => realTracePow_translation_invariant κ hκ a q n))
  have he := (hasDerivAt_tracePow_translate κ hκ q n).unique hz
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

end KdV
