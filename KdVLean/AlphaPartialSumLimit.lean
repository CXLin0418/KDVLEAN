import KdVLean.AlphaCalculus
import KdVLean.BracketPartialSums

/-!
# The independent differential limit of the source partial sums

The norm-summable real differential series is evaluated at the actual Schwartz
KdV direction. Finite linearity and the source indexing identify B_N without
using adjacent-order cancellation, finite telescoping, or endpoint decay.
-/

noncomputable section

open Filter
open scoped SchwartzMap Topology

namespace KdV

/-- The finite differential evaluated on Schwartz data is the signed actual mixed trace. -/
theorem alphaTermDifferential_schwartz (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    alphaTermDifferential κ hκ n (schwartzToHMinusOne q) (schwartzToHMinusOne h) =
      (-1 : ℝ) ^ (n + 2) * T κ hκ q (n + 2) h := by
  simp only [alphaTermDifferential_apply, T_add_two]

/-- Finite real linearity identifies the KdV differential term with the source B summand. -/
theorem alphaTermDifferential_schwartz_kdv (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    alphaTermDifferential κ hκ n (schwartzToHMinusOne q)
      (schwartzToHMinusOne (schwartzKdVVelocity q)) =
      (-1 : ℝ) ^ (n + 2) *
        (T κ hκ q (n + 2) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) +
          T κ hκ q (n + 2) (schwartzNonlinearKdV q)) := by
  rw [schwartzKdVVelocity, map_add, map_add, alphaTermDifferential_schwartz,
    alphaTermDifferential_schwartz, mul_add]

/-- Each Schwartz direction gives an absolutely convergent signed trace series on the domain. -/
theorem T_signed_norm_summable (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    Summable (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 2) * T κ hκ q (n + 2) h‖) := by
  simpa only [T_add_two] using
    alpha_fderiv_series_norm_summable κ hκ (schwartzToHMinusOne q) (schwartzToHMinusOne h) hq

/-- Evaluation of the convergent differential series gives the source B summand series. -/
theorem hasSum_B_terms_fderiv_kdv (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 2) *
      (T κ hκ q (n + 2) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) +
        T κ hκ q (n + 2) (schwartzNonlinearKdV q)))
      (fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q)
        (schwartzToHMinusOne (schwartzKdVVelocity q))) := by
  have hs := (ContinuousLinearMap.apply ℝ ℝ
    (schwartzToHMinusOne (schwartzKdVVelocity q))).hasSum
      (alphaTermDifferential_summable κ hκ (schwartzToHMinusOne q) hq).hasSum
  simpa only [ContinuousLinearMap.apply_apply, alphaTermDifferential_schwartz_kdv,
    alpha_fderiv κ hκ (schwartzToHMinusOne q) hq, alphaDifferential] using hs

/-- C03: B_N tends to the actual alpha differential on the embedded Schwartz KdV direction. -/
theorem tendsto_B_fderiv_kdv (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    Tendsto (B κ hκ q) atTop
      (𝓝 (fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q)
        (schwartzToHMinusOne (schwartzKdVVelocity q)))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [B_eq_reindexed_sum] using (hasSum_B_terms_fderiv_kdv κ hκ q hq).tendsto_sum_nat

end KdV
