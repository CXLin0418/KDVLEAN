import KdVLean.FiniteTelescoping
import KdVLean.AlphaDefinition
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Decay of the finite telescoping endpoint

The mixed trace bound uses the actual Hilbert–Schmidt sandwich norms.
The zero limit requires the strict HS-smallness domain, including norm zero.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap Topology

namespace KdV

/-- The degree n+2 mixed trace is bounded by the source HS norms. -/
theorem norm_T_add_two_le (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    ‖T κ hκ q (n + 2) h‖ ≤
      ‖A κ hκ (schwartzToHMinusOne q)‖ ^ (n + 1) * ‖A κ hκ (schwartzToHMinusOne h)‖ := by
  rw [T_add_two]
  refine (RCLike.norm_re_le_norm _).trans ((norm_trace_tcPowMul_le
    (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (A κ hκ (schwartzToHMinusOne q)) (A κ hκ (schwartzToHMinusOne h)) n).trans ?_)
  have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_toOperator_le (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (A κ hκ (schwartzToHMinusOne q))) n)
      (by positivity : 0 ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ *
        ‖A κ hκ (schwartzToHMinusOne h)‖)
  convert hb using 1
  ring

/-- C02: the finite bracket endpoint obeys the source geometric bound. -/
theorem B_bound (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (N : ℕ) (hN : 2 ≤ N) :
    |B κ hκ q N| ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ ^ (N - 1) *
      ‖A κ hκ (schwartzToHMinusOne (schwartzNonlinearKdV q))‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [B_eq_terminal_trace κ hκ q (n + 2) hN, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  simpa [Real.norm_eq_abs] using norm_T_add_two_le κ hκ q (schwartzNonlinearKdV q) n

/-- C02: the original partial sums tend to zero on the actual HS-smallness domain. -/
theorem tendsto_B_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    Tendsto (B κ hκ q) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine squeeze_zero_norm (a := fun n => ‖A κ hκ (schwartzToHMinusOne q)‖ ^ (n + 1) *
    ‖A κ hκ (schwartzToHMinusOne (schwartzNonlinearKdV q))‖) (fun n => ?_) ?_
  · simpa [Real.norm_eq_abs] using B_bound κ hκ q (n + 2) (by omega)
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      ((mem_alphaDomain κ hκ _).mp hq)).comp (tendsto_add_atTop_nat 1)).mul_const
        ‖A κ hκ (schwartzToHMinusOne (schwartzNonlinearKdV q))‖

end KdV
