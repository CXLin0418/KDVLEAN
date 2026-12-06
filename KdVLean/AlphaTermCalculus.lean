import KdVLean.AlphaDefinition
import KdVLean.OperatorIdeals.TracePolynomial

/-!
# Real calculus of the individual alpha terms

Each finite term is a smooth real function on the actual H-minus-one space.
Its differential is a continuous real-linear map, obtained from the proved
trace-polynomial calculus and the actual sandwich map. No infinite sum is
differentiated here.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals
open scoped ContDiff

namespace KdV

/-- The real differential of one source trace-series term, as a continuous linear map. -/
def alphaTermDifferential (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    HMinusOne →L[ℝ] ℝ :=
  ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) •
    (realTracePowDeriv (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      n (A κ hκ q)).comp (A κ hκ)

/-- The actual finite alpha term has the differential supplied by the real chain rule. -/
theorem alphaTerm_hasFDerivAt (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    HasFDerivAt (alphaTerm κ hκ n) (alphaTermDifferential κ hκ n q) q := by
  exact (((realTracePow_hasFDerivAt
      (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n (A κ hκ q)).comp q
        (A κ hκ).hasFDerivAt).const_mul ((-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))

/-- The degree factor in the finite derivative cancels the source denominator. -/
@[simp]
theorem alphaTermDifferential_apply (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q h : HMinusOne) :
    alphaTermDifferential κ hκ n q h = (-1 : ℝ) ^ (n + 2) *
      (TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (A κ hκ q) (A κ hκ h) n)).re := by
  simp [alphaTermDifferential, mul_assoc, div_eq_mul_inv,
    (show (n : ℝ) + 2 ≠ 0 by positivity)]

/-- The named continuous linear map is the genuine real Frechet derivative. -/
theorem alphaTerm_fderiv (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    fderiv ℝ (alphaTerm κ hκ n) q = alphaTermDifferential κ hκ n q := by
  exact (alphaTerm_hasFDerivAt κ hκ n q).fderiv

/-- Every individual term is smooth in the real H-minus-one norm topology. -/
theorem alphaTerm_contDiff (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (alphaTerm κ hκ n) := by
  exact contDiff_const.mul
    ((realTracePow_contDiff (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n k).comp
      (A κ hκ).contDiff)

/-- The finite differentials vary continuously in continuous-linear-map norm. -/
theorem continuous_alphaTermDifferential (κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    Continuous (alphaTermDifferential κ hκ n) := by
  exact ((alphaTerm_contDiff κ hκ n 1).continuous_fderiv one_ne_zero).congr
    (alphaTerm_fderiv κ hκ n)

/-- The pointwise bound is uniform in the direction after factoring out its Sobolev norm. -/
theorem norm_alphaTermDifferential_apply_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q h : HMinusOne) :
    ‖alphaTermDifferential κ hκ n q h‖ ≤ ‖A κ hκ‖ * ‖A κ hκ q‖ ^ (n + 1) * ‖h‖ := by
  simp only [alphaTermDifferential_apply, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  refine (RCLike.norm_re_le_norm _).trans ((norm_trace_tcPowMul_le
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) (A κ hκ h) n).trans ?_)
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left ((A κ hκ).le_opNorm h) (norm_nonneg (A κ hκ q)))
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_toOperator_le (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        (A κ hκ q)) n) (by positivity) (by positivity)
  convert hb using 1
  ring

/-- A03: the source bound holds in the norm of continuous real-linear differentials. -/
theorem norm_alphaTermDifferential_le (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : HMinusOne) :
    ‖alphaTermDifferential κ hκ n q‖ ≤ ‖A κ hκ‖ * ‖A κ hκ q‖ ^ (n + 1) := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_alphaTermDifferential_apply_le κ hκ n q)

/-- A03: a common HS-radius bounds every original term with its source degree denominator. -/
theorem alphaTerm_local_majorant (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q : HMinusOne) (ρ : ℝ) (hρ : ‖A κ hκ q‖ ≤ ρ) :
    ‖alphaTerm κ hκ n q‖ ≤ ρ ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
  simp only [alphaTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, Real.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (RCLike.norm_re_le_norm _).trans ((norm_trace_tcPow_le
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ q) n).trans ?_)
  rw [pow_add, mul_comm (ρ ^ n) (ρ ^ 2)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hρ 2)
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_toOperator_le (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
        (A κ hκ q)).trans hρ) n) (by positivity) (sq_nonneg ρ)

/-- A03: the genuine real Frechet derivatives have a profile-independent radius majorant. -/
theorem alphaTerm_fderiv_local_majorant (κ : ℝ) (hκ : 0 < κ) (n : ℕ)
    (q : HMinusOne) (ρ : ℝ) (hρ : ‖A κ hκ q‖ ≤ ρ) :
    ‖fderiv ℝ (alphaTerm κ hκ n) q‖ ≤ ‖A κ hκ‖ * ρ ^ (n + 1) := by
  simpa [alphaTerm_fderiv] using (norm_alphaTermDifferential_le κ hκ n q).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hρ (n + 1))
      (norm_nonneg (A κ hκ)))

/-- A03: one open ball has the common radius bound and stays inside the admissible set. -/
theorem exists_alpha_local_ball (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) (ρ : ℝ)
    (hqρ : ‖A κ hκ q‖ < ρ) (hρ1 : ρ < 1) :
    ∃ ε > 0, Metric.ball q ε ⊆ alphaDomain κ hκ ∧
      ∀ p ∈ Metric.ball q ε, ‖A κ hκ p‖ ≤ ρ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (A κ hκ).continuous.norm
      (continuous_const : Continuous (fun _ : HMinusOne => ρ))) q hqρ
  exact ⟨ε, hε, (fun _ hp => lt_trans (hball hp) hρ1), fun _ hp => le_of_lt (hball hp)⟩

/-- The uniform original-term majorant is summable for every nonnegative radius below one. -/
theorem alphaTerm_majorant_summable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => ρ ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => div_le_self (by positivity)
      (by exact_mod_cast (show 1 ≤ n + 2 by omega)))
    ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hρ0 hρ1))

/-- The uniform continuous-linear-map majorant is a summable shifted geometric series. -/
theorem alphaTerm_differential_majorant_summable (κ : ℝ) (hκ : 0 < κ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => ‖A κ hκ‖ * ρ ^ (n + 1)) := by
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hρ0 hρ1)).mul_left ‖A κ hκ‖

end KdV
