import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conservation along a supplied real curve

F05 separates the genuine chain rule from scalar zero-derivative constancy.
The real normed-space statement also applies to the source's Banach spaces.
No concrete KdV, Sobolev, or operator construction is assumed here.
-/

namespace KdV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a real functional applied to the velocity of a curve. -/
theorem hasDerivAt_functional_along_curve
    {q : ℝ → E} {F : E → ℝ} {qdot : E} {DF : E →L[ℝ] ℝ} {t : ℝ}
    (hq : HasDerivAt q qdot t) (hF : HasFDerivAt F DF (q t)) :
    HasDerivAt (fun s : ℝ => F (q s)) (DF qdot) t := by
  exact hF.comp_hasDerivAt t hq

/-- A real function with zero derivative on a connected open time set is constant. -/
theorem functional_constant_of_derivative_zero
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I) {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : ℝ) ∈ I) : f t = f 0 := by
  exact hI.is_const_of_deriv_eq_zero hconn
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv) ht h0

/-- A functional is conserved when its differential annihilates the supplied velocity. -/
theorem conserved_of_differential_vanishes
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    {q qdot : ℝ → E} {F : E → ℝ} {DF : E → E →L[ℝ] ℝ}
    (hq : ∀ t ∈ I, HasDerivAt q (qdot t) t)
    (hF : ∀ t ∈ I, HasFDerivAt F (DF (q t)) (q t))
    (hzero : ∀ t ∈ I, DF (q t) (qdot t) = 0)
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : ℝ) ∈ I) :
    F (q t) = F (q 0) := by
  exact functional_constant_of_derivative_zero hI hconn
    (fun s hs => (hasDerivAt_functional_along_curve (hq s hs) (hF s hs)).congr_deriv
      (hzero s hs)) ht h0

end KdV
