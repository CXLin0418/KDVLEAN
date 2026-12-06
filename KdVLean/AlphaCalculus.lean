import KdVLean.AlphaSummability
import KdVLean.AlphaTermCalculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Real C1 calculus of the actual trace series

The continuous-linear-map series is proved norm-summable on alphaDomain.
Differentiation of alpha is localized to the common ball and summable
majorants proved in A03; no global derivative majorant is assumed.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals
open scoped Topology ContDiff

namespace KdV

/-- The series of actual finite real differentials; convergence is proved on alphaDomain. -/
def alphaDifferential (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) : HMinusOne →L[ℝ] ℝ :=
  ∑' n : ℕ, alphaTermDifferential κ hκ n q

/-- A04: the differential series is absolutely summable in continuous-linear-map norm. -/
theorem alphaTermDifferential_norm_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => ‖alphaTermDifferential κ hκ n q‖) := by
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg (alphaTermDifferential κ hκ n q))
    (fun n => norm_alphaTermDifferential_le κ hκ n q)
    (alphaTerm_differential_majorant_summable κ hκ ‖A κ hκ q‖ (norm_nonneg _) hq)

/-- The continuous-linear-map series converges in its Banach norm on the admissible set. -/
theorem alphaTermDifferential_summable (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : Summable (fun n => alphaTermDifferential κ hκ n q) := by
  exact Summable.of_norm (f := fun n : ℕ => alphaTermDifferential κ hκ n q)
    (alphaTermDifferential_norm_summable κ hκ q hq)

/-- A04: differentiating the actual alpha is justified on a common local admissible ball. -/
theorem alpha_hasFDerivAt (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    HasFDerivAt (alpha κ hκ) (alphaDifferential κ hκ q) q := by
  obtain ⟨ρ, hqρ, hρ1⟩ := exists_between (show ‖A κ hκ q‖ < 1 from hq)
  obtain ⟨ε, hε, _, hb⟩ := exists_alpha_local_ball κ hκ q ρ hqρ hρ1
  refine hasFDerivAt_tsum_of_isPreconnected (f := alphaTerm κ hκ)
    (f' := alphaTermDifferential κ hκ) (s := Metric.ball q ε) (x₀ := q)
    (alphaTerm_differential_majorant_summable κ hκ ρ ((norm_nonneg _).trans hqρ.le) hρ1)
    Metric.isOpen_ball (convex_ball q ε).isPreconnected
    (fun n p _ => alphaTerm_hasFDerivAt κ hκ n p) ?_
    (Metric.mem_ball_self hε) (alphaTerm_summable κ hκ q hq) (Metric.mem_ball_self hε)
  simpa [alphaTerm_fderiv] using
    (fun n p hp => alphaTerm_fderiv_local_majorant κ hκ n p ρ (hb p hp))

/-- The real Frechet derivative of alpha is the convergent continuous-linear-map series. -/
theorem alpha_fderiv (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    fderiv ℝ (alpha κ hκ) q = alphaDifferential κ hκ q := by
  exact (alpha_hasFDerivAt κ hκ q hq).fderiv

/-- Local uniform convergence makes the differential sum continuous wherever one HS-radius works. -/
theorem alphaDifferential_continuousOn_of_bound (κ : ℝ) (hκ : 0 < κ)
    (s : Set HMinusOne) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hs : ∀ p ∈ s, ‖A κ hκ p‖ ≤ ρ) : ContinuousOn (alphaDifferential κ hκ) s := by
  refine continuousOn_tsum (f := alphaTermDifferential κ hκ)
    (fun n => (continuous_alphaTermDifferential κ hκ n).continuousOn)
    (alphaTerm_differential_majorant_summable κ hκ ρ hρ0 hρ1) ?_
  simpa [alphaTerm_fderiv] using
    (fun n p hp => alphaTerm_fderiv_local_majorant κ hκ n p ρ (hs p hp))

/-- A04: alpha is C1 at every point of its open admissible domain. -/
theorem alpha_contDiffAt (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) : ContDiffAt ℝ 1 (alpha κ hκ) q := by
  obtain ⟨ρ, hqρ, hρ1⟩ := exists_between (show ‖A κ hκ q‖ < 1 from hq)
  obtain ⟨ε, hε, hd, hb⟩ := exists_alpha_local_ball κ hκ q ρ hqρ hρ1
  exact contDiffAt_one_iff.mpr ⟨alphaDifferential κ hκ, Metric.ball q ε,
    Metric.ball_mem_nhds q hε,
    alphaDifferential_continuousOn_of_bound κ hκ _ ρ ((norm_nonneg _).trans hqρ.le) hρ1 hb,
    fun p hp => alpha_hasFDerivAt κ hκ p (hd hp)⟩

/-- A04: the actual real trace-series functional is C1 on its source admissible domain. -/
theorem alpha_contDiffOn (κ : ℝ) (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (alpha κ hκ) (alphaDomain κ hκ) := by
  exact fun q hq => (alpha_contDiffAt κ hκ q hq).contDiffWithinAt

/-- A04: evaluation commutes with the convergent differential series, giving the source formula. -/
theorem alpha_fderiv_apply (κ : ℝ) (hκ : 0 < κ) (q h : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    fderiv ℝ (alpha κ hκ) q h = ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) *
      (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (A κ hκ q) (A κ hκ h) n)).re := by
  simpa [alpha_fderiv κ hκ q hq, alphaDifferential] using
    (ContinuousLinearMap.apply ℝ ℝ h).map_tsum (alphaTermDifferential_summable κ hκ q hq)

/-- The scalar source differential series is absolutely convergent in every Sobolev direction. -/
theorem alpha_fderiv_series_norm_summable (κ : ℝ) (hκ : 0 < κ) (q h : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    Summable (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 2) *
      (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (A κ hκ q) (A κ hκ h) n)).re‖) := by
  simpa using Summable.of_nonneg_of_le
    (fun n => norm_nonneg (alphaTermDifferential κ hκ n q h))
    (fun n => (alphaTermDifferential κ hκ n q).le_opNorm h)
    ((alphaTermDifferential_norm_summable κ hκ q hq).mul_right ‖h‖)

/-- The complex signed mixed trace in the source differential formula. -/
def alphaDifferentialTraceTerm (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : HMinusOne) : ℂ :=
  (-1 : ℂ) ^ (n + 2) *
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        (A κ hκ q) (A κ hκ h) n)

/-- Both real profiles give self-adjoint sandwiches, so each mixed trace is real. -/
theorem alphaDifferentialTraceTerm_eq_ofReal (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q h : HMinusOne) :
    alphaDifferentialTraceTerm κ hκ n q h = (alphaTermDifferential κ hκ n q h : ℂ) := by
  have hi := trace_tcPowMul_im_eq_zero
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) (A κ hκ h)
    (A_selfAdjoint κ hκ q) (A_selfAdjoint κ hκ h) n
  simp only [alphaDifferentialTraceTerm, alphaTermDifferential_apply, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  congr 1
  exact Complex.ext rfl hi

/-- The complex source differential series is absolutely convergent on the same domain. -/
theorem alphaDifferentialTraceTerm_norm_summable (κ : ℝ) (hκ : 0 < κ) (q h : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    Summable (fun n => ‖alphaDifferentialTraceTerm κ hκ n q h‖) := by
  simpa [alphaDifferentialTraceTerm_eq_ofReal] using
    alpha_fderiv_series_norm_summable κ hκ q h hq

/-- A04: the real derivative agrees exactly with the complex mixed-trace series in the source. -/
theorem alpha_fderiv_apply_complex (κ : ℝ) (hκ : 0 < κ) (q h : HMinusOne)
    (hq : q ∈ alphaDomain κ hκ) :
    (fderiv ℝ (alpha κ hκ) q h : ℂ) = ∑' n : ℕ, alphaDifferentialTraceTerm κ hκ n q h := by
  simpa [alpha_fderiv κ hκ q hq, alphaDifferential,
    alphaDifferentialTraceTerm_eq_ofReal] using
      (Complex.ofRealCLM.hasSum ((ContinuousLinearMap.apply ℝ ℝ h).hasSum
        (alphaTermDifferential_summable κ hκ q hq).hasSum)).tsum_eq.symm

end KdV
