import KdVLean.Stage5.HSComparison
import KdVLean.OperatorIdeals.TracePolynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex

/-! The periodic real trace series at a fixed positive spectral parameter. -/

noncomputable section
open KdV.OperatorIdeals
open scoped ContDiff Topology
namespace KdV.Stage5

/-- Admissibility is an open condition on the Hilbert–Schmidt norm. -/
def alphaDomain (κ : ℝ) (hκ : 0 < κ) : Set (Sobolev (-1)) :=
  {q | ‖sandwichHS κ hκ q‖ < 1}

/-- The source trace-class power of degree n+2. -/
def powerTrace (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) : ℂ :=
  TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (sandwichHS κ hκ q) n)

/-- The mixed trace containing n+1 copies of q and one of the direction h. -/
def mixedTrace (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Sobolev (-1)) : ℂ :=
  TraceClass.trace ℂ CircleL2
    (tcPowMul (fourierBasis (T := 1)) (sandwichHS κ hκ q) (sandwichHS κ hκ h) n)

/-- Real part of the signed trace with the original degree denominator. -/
def alphaTerm (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) : ℝ :=
  ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) * (powerTrace κ hκ n q).re

/-- Direct trace series, whose convergence is asserted on the admissible set. -/
def alpha (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : ℝ := ∑' n : ℕ, alphaTerm κ hκ n q

/-- Nonlinear part beginning at source degree three. -/
def nonlinearTrace (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : ℝ :=
  ∑' n : ℕ, alphaTerm κ hκ (n + 1) q

/-- Real-linear differential of the finite signed trace term. -/
def alphaTermDifferential (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) : Sobolev (-1) →L[ℝ] ℝ :=
  ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) •
    (realTracePowDeriv (fourierBasis (T := 1)) n (sandwichHS κ hκ q)).comp (sandwichHS κ hκ)

/-- The sum in the Banach space of real continuous linear forms. -/
def alphaDifferential (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : Sobolev (-1) →L[ℝ] ℝ :=
  ∑' n : ℕ, alphaTermDifferential κ hκ n q

/-- Openness of the periodic trace-series domain. -/
theorem isOpen_alphaDomain (κ : ℝ) (hκ : 0 < κ) : IsOpen (alphaDomain κ hκ) :=
  isOpen_lt (sandwichHS κ hκ).continuous.norm continuous_const

/-- Trace-ideal inequality retaining the operator norm on the remaining n factors. -/
theorem norm_powerTrace_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) :
    ‖powerTrace κ hκ n q‖ ≤ ‖sandwichHS κ hκ q‖ ^ 2 *
      ‖toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ q)‖ ^ n :=
  norm_trace_tcPow_le _ _ n

private theorem trace_reality (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) :
    ((-1 : ℂ) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) * powerTrace κ hκ n q = (alphaTerm κ hκ n q : ℂ) := by
  simp only [alphaTerm, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
  congr 1
  exact Complex.ext rfl (trace_tcPow_im_eq_zero _ _ (sandwichHS_selfAdjoint κ hκ q) n)

private theorem norm_alphaTerm_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) :
    ‖alphaTerm κ hκ n q‖ ≤ ‖sandwichHS κ hκ q‖ ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
  simp only [alphaTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
    div_mul_eq_mul_div, one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (RCLike.norm_re_le_norm _).trans ((norm_powerTrace_le κ hκ n q).trans ?_)
  rw [pow_add, mul_comm (‖sandwichHS κ hκ q‖ ^ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_toOperator_le _ _) n) (sq_nonneg _)

/-- Absolute convergence of the real series on the periodic admissible domain. -/
theorem alphaTerm_norm_summable (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) :
    q ∈ alphaDomain κ hκ → Summable (fun n : ℕ => ‖alphaTerm κ hκ n q‖) := by
  intro hq
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (norm_alphaTerm_le κ hκ n q).trans ?_)
    ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq))
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n + 2 by omega))

/-- The real-valued functional equals the convergent complex trace series. -/
theorem alpha_trace_hasSum (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : q ∈ alphaDomain κ hκ →
    HasSum (fun n : ℕ => ((-1 : ℂ) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) * powerTrace κ hκ n q)
      (alpha κ hκ q : ℂ) := by
  intro hq
  simpa only [trace_reality, alpha, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasSum (alphaTerm_norm_summable κ hκ q hq).of_norm.hasSum

/-- Isolating degree two leaves the series beginning at degree three. -/
theorem alpha_quadratic_split (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : q ∈ alphaDomain κ hκ →
    alpha κ hκ q = (1 / 2 : ℝ) * ‖sandwichHS κ hκ q‖ ^ 2 + nonlinearTrace κ hκ q := by
  intro hq
  have h0 : alphaTerm κ hκ 0 q = (1 / 2 : ℝ) * ‖sandwichHS κ hκ q‖ ^ 2 := by
    simp [alphaTerm, powerTrace, trace_tcPow_zero _ _ (sandwichHS_selfAdjoint κ hκ q), -Complex.ofReal_pow]
  exact ((alphaTerm_norm_summable κ hκ q hq).of_norm.tsum_eq_zero_add).trans (congrArg (· + nonlinearTrace κ hκ q) h0)

/-- The real finite trace polynomial has its genuine Fréchet differential on H⁻¹. -/
theorem alphaTerm_hasFDerivAt (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) :
    HasFDerivAt (alphaTerm κ hκ n) (alphaTermDifferential κ hκ n q) q :=
  (((realTracePow_hasFDerivAt (fourierBasis (T := 1)) n (sandwichHS κ hκ q)).comp q
    (sandwichHS κ hκ).hasFDerivAt).const_mul ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))

/-- Cyclicity cancels the degree denominator in each finite differential. -/
theorem alphaTermDifferential_apply (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Sobolev (-1)) :
    alphaTermDifferential κ hκ n q h = (-1 : ℝ) ^ (n + 2) * (mixedTrace κ hκ n q h).re := by
  simp [alphaTermDifferential, mixedTrace, mul_assoc, div_eq_mul_inv,
    (show (n : ℝ) + 2 ≠ 0 by positivity)]

private theorem differential_apply_bound (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Sobolev (-1)) :
    ‖alphaTermDifferential κ hκ n q h‖ ≤ ‖sandwichHS κ hκ‖ * ‖sandwichHS κ hκ q‖ ^ (n + 1) * ‖h‖ := by
  simp only [alphaTermDifferential_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (RCLike.norm_re_le_norm _).trans ((norm_trace_tcPowMul_le
    (fourierBasis (T := 1)) (sandwichHS κ hκ q) (sandwichHS κ hκ h) n).trans ?_)
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left ((sandwichHS κ hκ).le_opNorm h) (norm_nonneg (sandwichHS κ hκ q)))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_toOperator_le (fourierBasis (T := 1)) (sandwichHS κ hκ q)) n)
    (by positivity) (by positivity)
  convert hb using 1
  ring

/-- Operator-norm majorant for the real differentials on a fixed HS ball. -/
theorem alphaTermDifferential_local_bound (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Sobolev (-1)) (ρ : ℝ) :
    ‖sandwichHS κ hκ q‖ ≤ ρ → ‖alphaTermDifferential κ hκ n q‖ ≤ ‖sandwichHS κ hκ‖ * ρ ^ (n + 1) := by
  intro hρ
  exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (differential_apply_bound κ hκ n q)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hρ (n + 1)) (norm_nonneg (sandwichHS κ hκ)))

private theorem differential_geometric (κ : ℝ) (hκ : 0 < κ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => ‖sandwichHS κ hκ‖ * ρ ^ (n + 1)) :=
  ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)).mul_left _

/-- On the admissible domain the series of differentials converges absolutely in operator norm. -/
theorem alphaDifferential_norm_summable (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) :
    q ∈ alphaDomain κ hκ → Summable (fun n : ℕ => ‖alphaTermDifferential κ hκ n q‖) := by
  intro hq
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg (alphaTermDifferential κ hκ n q))
    (fun n => alphaTermDifferential_local_bound κ hκ n q _ le_rfl)
    (differential_geometric κ hκ ‖sandwichHS κ hκ q‖ (norm_nonneg _) hq)

private theorem local_ball (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) (ρ : ℝ)
    (hqρ : ‖sandwichHS κ hκ q‖ < ρ) (hρ1 : ρ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball q ε ⊆ alphaDomain κ hκ ∧
      ∀ p ∈ Metric.ball q ε, ‖sandwichHS κ hκ p‖ ≤ ρ := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (sandwichHS κ hκ).continuous.norm (continuous_const : Continuous (fun _ : Sobolev (-1) => ρ))) q hqρ
  exact ⟨ε, hε, (fun _ hp => lt_trans (hb hp) hρ1), fun _ hp => le_of_lt (hb hp)⟩

/-- Real differentiation of the trace series on a common admissible neighborhood. -/
theorem alpha_hasFDerivAt (κ : ℝ) (hκ : 0 < κ) (q : Sobolev (-1)) : q ∈ alphaDomain κ hκ →
    HasFDerivAt (alpha κ hκ) (alphaDifferential κ hκ q) q := by
  intro hq
  obtain ⟨ρ, hqρ, hρ1⟩ := exists_between (show ‖sandwichHS κ hκ q‖ < 1 from hq)
  obtain ⟨ε, hε, _, hb⟩ := local_ball κ hκ q ρ hqρ hρ1
  refine hasFDerivAt_tsum_of_isPreconnected (f := alphaTerm κ hκ)
    (f' := alphaTermDifferential κ hκ) (s := Metric.ball q ε) (x₀ := q)
    (differential_geometric κ hκ ρ ((norm_nonneg _).trans hqρ.le) hρ1)
    Metric.isOpen_ball (convex_ball q ε).isPreconnected
    (fun n p _ => alphaTerm_hasFDerivAt κ hκ n p) ?_
    (Metric.mem_ball_self hε) (alphaTerm_norm_summable κ hκ q hq).of_norm (Metric.mem_ball_self hε)
  exact fun n p hp => alphaTermDifferential_local_bound κ hκ n p ρ (hb p hp)

private theorem continuous_differential_term (κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    Continuous (alphaTermDifferential κ hκ n) := by
  have hc : ContDiff ℝ 1 (alphaTerm κ hκ n) :=
    contDiff_const.mul ((realTracePow_contDiff (fourierBasis (T := 1)) n 1).comp (sandwichHS κ hκ).contDiff)
  exact (hc.continuous_fderiv one_ne_zero).congr (fun q => (alphaTerm_hasFDerivAt κ hκ n q).fderiv)

/-- Continuous real Fréchet differentiability on the periodic admissible domain. -/
theorem alpha_contDiffOn (κ : ℝ) (hκ : 0 < κ) : ContDiffOn ℝ 1 (alpha κ hκ) (alphaDomain κ hκ) := by
  intro q hq
  obtain ⟨ρ, hqρ, hρ1⟩ := exists_between (show ‖sandwichHS κ hκ q‖ < 1 from hq)
  obtain ⟨ε, hε, hd, hb⟩ := local_ball κ hκ q ρ hqρ hρ1
  have hc : ContinuousOn (alphaDifferential κ hκ) (Metric.ball q ε) :=
    continuousOn_tsum (f := alphaTermDifferential κ hκ)
      (fun n => (continuous_differential_term κ hκ n).continuousOn)
      (differential_geometric κ hκ ρ ((norm_nonneg _).trans hqρ.le) hρ1)
      (fun n p hp => alphaTermDifferential_local_bound κ hκ n p ρ (hb p hp))
  exact (contDiffAt_one_iff.mpr ⟨alphaDifferential κ hκ, Metric.ball q ε,
    Metric.ball_mem_nhds q hε, hc, fun p hp => alpha_hasFDerivAt κ hκ p (hd hp)⟩).contDiffWithinAt

private theorem mixed_reality (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Sobolev (-1)) :
    (-1 : ℂ) ^ (n + 2) * mixedTrace κ hκ n q h = (alphaTermDifferential κ hκ n q h : ℂ) := by
  simp only [alphaTermDifferential_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  congr 1
  exact Complex.ext rfl (trace_tcPowMul_im_eq_zero _ _ _ (sandwichHS_selfAdjoint κ hκ q)
    (sandwichHS_selfAdjoint κ hκ h) n)

/-- The actual Banach-space derivative evaluated on h is the convergent signed mixed-trace series. -/
theorem alpha_fderiv_trace_hasSum (κ : ℝ) (hκ : 0 < κ) (q h : Sobolev (-1)) : q ∈ alphaDomain κ hκ →
    HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 2) * mixedTrace κ hκ n q h)
      ((fderiv ℝ (alpha κ hκ) q h : ℝ) : ℂ) := by
  intro hq
  have hs := Summable.of_norm (f := fun n : ℕ => alphaTermDifferential κ hκ n q)
    (alphaDifferential_norm_summable κ hκ q hq)
  have he := (ContinuousLinearMap.apply ℝ ℝ h).hasSum hs.hasSum
  have hc := Complex.ofRealCLM.hasSum he
  simpa only [mixed_reality, (alpha_hasFDerivAt κ hκ q hq).fderiv, alphaDifferential,
    Complex.ofRealCLM_apply, ContinuousLinearMap.apply_apply] using hc

end KdV.Stage5
