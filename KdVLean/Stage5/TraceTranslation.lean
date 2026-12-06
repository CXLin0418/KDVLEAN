import KdVLean.Stage5.MixedCycle
import Mathlib.Analysis.Normed.Group.Tannery

/-! Spatial translation of the smooth periodic trace powers. -/

noncomputable section
open MeasureTheory Filter KdV.OperatorIdeals
open scoped Topology
namespace KdV.Stage5

private def phaseError (a ξ : ℝ) : ℂ :=
  (a : ℂ)⁻¹ * (Complex.exp (((a * ξ : ℝ) : ℂ) * Complex.I) - 1) - Complex.I * (ξ : ℂ)

private theorem phase_limit (ξ : ℝ) :
    Tendsto (fun a => phaseError a ξ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hd : HasDerivAt (fun a : ℝ => Complex.exp (((a * ξ : ℝ) : ℂ) * Complex.I)) (Complex.I * ξ) 0 := by
    simpa [mul_comm] using ((((hasDerivAt_id (0 : ℝ)).mul_const ξ).ofReal_comp.mul_const Complex.I).cexp)
  simpa [phaseError, slope, Complex.real_smul] using
    hd.tendsto_slope.sub (tendsto_const_nhds (x := Complex.I * (ξ : ℂ)))

private theorem phase_bound (a ξ : ℝ) (ha : a ≠ 0) : ‖phaseError a ξ‖ ≤ 2 * ‖ξ‖ := by
  have he : ‖Complex.exp (((a * ξ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ ‖a‖ * ‖ξ‖ := by
    simpa [mul_comm, -Complex.ofReal_mul] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * ξ)
  have hs : ‖(a : ℂ)⁻¹ * (Complex.exp (((a * ξ : ℝ) : ℂ) * Complex.I) - 1)‖ ≤ ‖ξ‖ := by
    simpa [norm_mul, ← mul_assoc, ha] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (norm_nonneg a))
  exact (norm_sub_le _ _).trans (by simpa [norm_mul, two_mul] using add_le_add_right hs ‖Complex.I * (ξ : ℂ)‖)

private def translationError (q : Profile) (a : ℝ) : Sobolev (-1) :=
  a⁻¹ • (toSobolev (-1) (q.translate a) - toSobolev (-1) (q.translate 0)) - toSobolev (-1) (q.spatialDeriv 1)

private theorem error_coordinate (q : Profile) (a : ℝ) (j : ℤ) :
    (translationError q a).val j = phaseError a (frequency j) * ((toSobolev (-1) q).val j) := by
  change a⁻¹ • (standardWeight (-1) j • (q.translate a).coeff j - standardWeight (-1) j • (q.translate 0).coeff j) -
    standardWeight (-1) j • (q.spatialDeriv 1).coeff j = _ * (standardWeight (-1) j • q.coeff j)
  simp only [fourierCoeff_translate, fourierCoeff_spatialDeriv, pow_one, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, one_mul, phaseError, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  rw [show Complex.I * (a : ℂ) * (frequency j : ℂ) = (a : ℂ) * (frequency j : ℂ) * Complex.I by ring]
  ring

private theorem derivative_coord_norm (q : Profile) (j : ℤ) :
    ‖(toSobolev (-1) (q.spatialDeriv 1)).val j‖ = ‖frequency j‖ * ‖(toSobolev (-1) q).val j‖ := by
  change ‖standardWeight (-1) j • (q.spatialDeriv 1).coeff j‖ = _ * ‖standardWeight (-1) j • q.coeff j‖
  simp [fourierCoeff_spatialDeriv, mul_left_comm]

private theorem error_limit (q : Profile) :
    Tendsto (fun a => ‖translationError q a‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let v := (toSobolev (-1) (q.spatialDeriv 1)).val
  have hv : Summable (fun j : ℤ => ‖v j‖ ^ 2) := by simpa using (lp.memℓp v).summable (by norm_num)
  have hu := hv.mul_left (4 : ℝ)
  let f := fun a : ℝ => fun j : ℤ => ‖(translationError q a).val j‖ ^ 2
  have hl (j : ℤ) : Tendsto (fun a => f a j) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [f, error_coordinate, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((phase_limit (frequency j)).mul_const ((toSobolev (-1) q).val j)).norm.pow 2)
  have hb : ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ j, ‖f a j‖ ≤ 4 * ‖v j‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with a ha j
    rw [Real.norm_of_nonneg (show 0 ≤ f a j from sq_nonneg _)]
    simp only [f, error_coordinate, norm_mul, v, derivative_coord_norm]
    have h := mul_le_mul_of_nonneg_right (phase_bound a (frequency j) ha) (norm_nonneg ((toSobolev (-1) q).val j))
    have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
    nlinarith only [hs]
  have h := tendsto_tsum_of_dominated_convergence (g := fun _ : ℤ => (0 : ℝ)) hu hl hb
  have he (a : ℝ) : ‖translationError q a‖ ^ 2 = ∑' j, f a j := by
    simpa [f] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (translationError q a).val
  simp_rw [he]
  simpa only [tsum_zero] using h

theorem hasDerivAt_translate_hminusOne (q : Profile) :
    HasDerivAt (fun a : ℝ => toSobolev (-1) (q.translate a)) (toSobolev (-1) (q.spatialDeriv 1)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  simpa [slope, translationError] using (error_limit q).sqrt

private theorem weight_translate (p : Profile) (a : ℝ) (z : UnitAddCircle) :
    (p.translate a).complexWeight z = p.complexWeight (z + (a : UnitAddCircle)) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

private theorem cycle_translate (a κ : ℝ) (q h : Profile) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    greenCycle κ (q.translate a).complexWeight (h.translate a).complexWeight n x =
      greenCycle κ q.complexWeight h.complexWeight n (x + fun _ => (a : UnitAddCircle)) := by
  unfold greenCycle
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  cases i using Fin.cases with
  | zero => simp [weight_translate]
  | succ j => simp [weight_translate]

theorem mixedTrace_translate (κ : ℝ) (hκ : 0 < κ) (a : ℝ) (q h : Profile) (n : ℕ) :
    mixedTrace κ hκ n (toSobolev (-1) (q.translate a)) (toSobolev (-1) (h.translate a)) =
      mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) h) := by
  simp only [periodic_mixed_trace, cycle_translate]
  exact integral_add_right_eq_self (greenCycle κ q.complexWeight h.complexWeight n)
    (fun _ => (a : UnitAddCircle)) (μ := torusProduct (n + 2))

theorem powerTrace_translate (κ : ℝ) (hκ : 0 < κ) (a : ℝ) (q : Profile) (n : ℕ) :
    powerTrace κ hκ n (toSobolev (-1) (q.translate a)) = powerTrace κ hκ n (toSobolev (-1) q) :=
  mixedTrace_translate κ hκ a q q n

private theorem translate_zero (q : Profile) : toSobolev (-1) (q.translate 0) = toSobolev (-1) q := by
  apply Subtype.ext
  apply lp.ext
  funext j
  change standardWeight (-1) j • (q.translate 0).coeff j = standardWeight (-1) j • q.coeff j
  simp [fourierCoeff_translate]

theorem mixedTrace_spatialDeriv_zero (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) (q.spatialDeriv 1)) = 0 := by
  let b := fourierBasis (T := (1 : ℝ))
  let A := sandwichHS κ hκ
  let u := toSobolev (-1) q
  let v := toSobolev (-1) (q.spatialDeriv 1)
  have hd := (realTracePow_hasFDerivAt b n (A (toSobolev (-1) (q.translate 0)))).comp_hasDerivAt 0
    (A.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_translate_hminusOne q))
  have hf (a : ℝ) : realTracePow b n (A (toSobolev (-1) (q.translate a))) = realTracePow b n (A u) :=
    congrArg Complex.re (powerTrace_translate κ hκ a q n)
  have hz : HasDerivAt (fun a : ℝ => realTracePow b n (A (toSobolev (-1) (q.translate a)))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (realTracePow b n (A u))).congr_of_eventuallyEq (Eventually.of_forall hf)
  have he := hd.unique hz
  simp only [realTracePowDeriv_apply, translate_zero] at he
  have hre := (mul_eq_zero.mp he).resolve_left (by positivity)
  exact Complex.ext hre (trace_tcPowMul_im_eq_zero b (A u) (A v) (sandwichHS_selfAdjoint κ hκ u)
    (sandwichHS_selfAdjoint κ hκ v) n)

end KdV.Stage5
