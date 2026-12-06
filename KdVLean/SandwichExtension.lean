import KdVLean.SandwichBounds
import KdVLean.SobolevDistribution
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The continuous real-linear sandwich on H-minus-one

The actual Schwartz sandwich extends by its proved fixed-kappa bound and
Schwartz density. Rough profiles are never interpreted as bounded multipliers.
Its exact Fourier norm is represented by a bounded multiplier on the existing
weighted Fourier coordinates, so the norm identity passes to the completion.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap BoundedContinuousFunction

namespace KdV

/-- The unique continuous extension of the genuine Schwartz sandwich to real H-minus-one. -/
def A (κ : ℝ) (hκ : 0 < κ) :
    HMinusOne →L[ℝ] HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (sandwichSchwartzHSLinear κ hκ).extendOfNorm schwartzToHMinusOne.toLinearMap

/-- The dense extension recovers the constructed HS sandwich on every real Schwartz profile. -/
@[simp]
theorem A_schwartz (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    A κ hκ (schwartzToHMinusOne q) = sandwichSchwartzHS κ hκ q := by
  exact LinearMap.extendOfNorm_eq (f := sandwichSchwartzHSLinear κ hκ)
    (e := schwartzToHMinusOne.toLinearMap) denseRange_schwartzToHMinusOne
    ⟨Real.sqrt (κ⁻¹ * max 1 ((4 * κ ^ 2)⁻¹)), sandwichSchwartzHS_bound κ hκ⟩ q

/-- R04: on Schwartz inputs, the faithful inclusion is the original product S q S. -/
theorem A_eq_sandwich_schwartz (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (A κ hκ (schwartzToHMinusOne q)) = sandwichSchwartz κ hκ q := by
  simp

/-- The fixed-positive-kappa estimate passes to the completed real H-minus-one space. -/
theorem A_norm_le (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    ‖A κ hκ q‖ ≤ Real.sqrt (κ⁻¹ * max 1 ((4 * κ ^ 2)⁻¹)) * ‖q‖ := by
  exact LinearMap.norm_extendOfNorm_apply_le (f := sandwichSchwartzHSLinear κ hκ)
    (e := schwartzToHMinusOne.toLinearMap) denseRange_schwartzToHMinusOne
    (Real.sqrt (κ⁻¹ * max 1 ((4 * κ ^ 2)⁻¹))) (sandwichSchwartzHS_bound κ hκ) q

/-- The continuous real-linear extension is unique once its Schwartz values are fixed. -/
theorem A_unique (κ : ℝ) (hκ : 0 < κ)
    (T : HMinusOne →L[ℝ] HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hT : ∀ q : 𝓢(ℝ, ℝ), T (schwartzToHMinusOne q) = sandwichSchwartzHS κ hκ q) :
    T = A κ hκ := by
  ext q : 1
  refine denseRange_schwartzToHMinusOne.induction_on q ?_ ?_
  · exact isClosed_eq T.continuous (A κ hκ).continuous
  · simpa using hT

/-- R04: the bounded realization of every real H-minus-one sandwich is self-adjoint. -/
theorem A_selfAdjoint (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    IsSelfAdjoint (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (A κ hκ q)) := by
  change star (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (A κ hκ q)) =
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (A κ hκ q)
  refine denseRange_schwartzToHMinusOne.induction_on q ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simpa [IsSelfAdjoint] using sandwichSchwartz_selfAdjoint κ hκ

private theorem continuous_resolvent_sobolev_symbol {κ : ℝ} (hκ : 0 < κ) :
    Continuous (fun ξ : ℝ =>
      (Real.sqrt ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) : ℂ)) := by
  exact Complex.continuous_ofReal.comp
    (((continuous_const.add (continuous_id.pow 2)).div
      ((continuous_id.pow 2).add continuous_const)
        (fun ξ : ℝ => (show ξ ^ 2 + 4 * κ ^ 2 ≠ 0 by positivity))).sqrt)

private theorem norm_resolvent_sobolev_symbol_le {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    ‖(Real.sqrt ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) : ℂ)‖ ≤
      Real.sqrt (max 1 ((4 * κ ^ 2)⁻¹)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
    (show 1 + ξ ^ 2 ≠ 0 by positivity)] using
      mul_le_mul_of_nonneg_right (resolvent_sobolev_weight_le κ hκ ξ)
        (show 0 ≤ 1 + ξ ^ 2 by positivity)

/-- The bounded coefficient changing H-minus-one Fourier coordinates to the resolvent weight. -/
def resolventSobolevSymbol (κ : ℝ) (hκ : 0 < κ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : ℝ => (Real.sqrt ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) : ℂ))
    (continuous_resolvent_sobolev_symbol hκ) (Real.sqrt (max 1 ((4 * κ ^ 2)⁻¹)))
    (norm_resolvent_sobolev_symbol_le hκ)

@[simp]
theorem resolventSobolevSymbol_apply (κ : ℝ) (hκ : 0 < κ) (ξ : ℝ) :
    resolventSobolevSymbol κ hκ ξ =
      (Real.sqrt ((1 + ξ ^ 2) / (ξ ^ 2 + 4 * κ ^ 2)) : ℂ) := rfl

/-- An unweighted angular Fourier representative of the existing H-minus-one coordinates. -/
def hMinusOneFourier (q : HMinusOne) (ξ : ℝ) : ℂ :=
  (sobolevWeight 1 ξ : ℂ) * (q.val : ℝ → ℂ) ξ

/-- The unweighted representative is measurable for every completed real profile. -/
theorem hMinusOneFourier_aestronglyMeasurable (q : HMinusOne) :
    AEStronglyMeasurable (hMinusOneFourier q) volume := by
  exact (complex_sobolevWeight_hasTemperateGrowth 1).1.continuous.aestronglyMeasurable.mul
    (Lp.memLp q.val).aestronglyMeasurable

/-- On Schwartz profiles, unweighting recovers the actual source angular Fourier transform. -/
theorem hMinusOneFourier_schwartz (q : 𝓢(ℝ, ℝ)) :
    hMinusOneFourier (schwartzToHMinusOne q) =ᵐ[volume]
      (angularFourierSchwartz (schwartzComplexify q) : ℝ → ℂ) := by
  filter_upwards [(weightedFourierSchwartz (-1) (schwartzComplexify q)).coeFn_toLp 2 volume]
    with ξ hq
  simp [hMinusOneFourier, hq, (sobolevWeight_pos 1 ξ).ne']

/-- Squaring the unweighted representative exactly removes the H-minus-one Fourier weight. -/
theorem norm_hMinusOneFourier_sq (q : HMinusOne) (ξ : ℝ) :
    ‖hMinusOneFourier q ξ‖ ^ 2 = (1 + ξ ^ 2) * ‖(q.val : ℝ → ℂ) ξ‖ ^ 2 := by
  simp [hMinusOneFourier, mul_pow, sobolevWeight_sq]

/-- The resolvent-weighted Fourier coordinates depend continuously and real-linearly on q. -/
def resolventWeightedFourier (κ : ℝ) (hκ : 0 < κ) :
    HMinusOne →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((boundedMultiplier (resolventSobolevSymbol κ hκ)).restrictScalars ℝ).comp
    (sobolevRealSubspace (-1)).subtypeL

@[simp]
theorem resolventWeightedFourier_apply (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    resolventWeightedFourier κ hκ q = boundedMultiplier (resolventSobolevSymbol κ hκ) q.val := rfl

private theorem resolvent_weighted_norm_integrand (κ : ℝ) (hκ : 0 < κ)
    (q : HMinusOne) (ξ : ℝ) :
    ‖resolventSobolevSymbol κ hκ ξ * (q.val : ℝ → ℂ) ξ‖ ^ 2 =
      ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) := by
  simp only [resolventSobolevSymbol_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity), norm_hMinusOneFourier_sq]
  ring

/-- The continuous weighted coordinates have the actual multiplier representative. -/
theorem resolventWeightedFourier_coeFn (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    (resolventWeightedFourier κ hκ q : ℝ → ℂ) =ᵐ[volume]
      fun ξ => resolventSobolevSymbol κ hκ ξ * (q.val : ℝ → ℂ) ξ := by
  exact coeFn_boundedMultiplier (resolventSobolevSymbol κ hκ) q.val

/-- The exact resolvent Fourier integrand is absolutely integrable for every rough profile. -/
theorem integrable_hMinusOneFourier_resolvent_norm (κ : ℝ) (hκ : 0 < κ)
    (q : HMinusOne) :
    Integrable (fun ξ => ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2)) := by
  refine ((Lp.memLp (resolventWeightedFourier κ hκ q)).norm.integrable_sq).congr ?_
  filter_upwards [resolventWeightedFourier_coeFn κ hκ q] with ξ hq
  rw [hq, resolvent_weighted_norm_integrand]

/-- The weighted Fourier L² norm equals the exact source integral on rough profiles. -/
theorem resolventWeightedFourier_norm_sq (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    ‖resolventWeightedFourier κ hκ q‖ ^ 2 =
      ∫ ξ, ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) := by
  rw [l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [resolventWeightedFourier_coeFn κ hκ q] with ξ hq
  rw [hq, resolvent_weighted_norm_integrand]

/-- Both sides are continuous in the real H-minus-one norm, so the Schwartz identity extends. -/
theorem A_norm_sq_eq_weightedFourier (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    ‖A κ hκ q‖ ^ 2 = κ⁻¹ * ‖resolventWeightedFourier κ hκ q‖ ^ 2 := by
  refine denseRange_schwartzToHMinusOne.induction_on q ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    rw [A_schwartz, sandwich_schwartz_hsNorm_sq, resolventWeightedFourier_norm_sq]
    congr 1
    apply integral_congr_ae
    filter_upwards [hMinusOneFourier_schwartz a] with ξ hξ
    rw [hξ]

/-- R04: the exact source Fourier norm identity holds for every real H-minus-one profile. -/
theorem A_hsNorm_sq (κ : ℝ) (hκ : 0 < κ) (q : HMinusOne) :
    ‖A κ hκ q‖ ^ 2 =
      κ⁻¹ * ∫ ξ, ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) := by
  rw [A_norm_sq_eq_weightedFourier, resolventWeightedFourier_norm_sq]

/-- The unweighted representative has an integrable dual Fourier pairing with every test. -/
theorem integrable_hMinusOneFourier_test_pairing (q : HMinusOne) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ => schwartzConj (angularFourierSchwartz (schwartzConj φ)) ξ *
      hMinusOneFourier q ξ) := by
  simpa [sobolevTestMap, hMinusOneFourier, Pi.mul_def, mul_assoc, mul_comm, mul_left_comm] using
    ((sobolevTestMap (-1) φ).memLp 2 volume).integrable_mul (Lp.memLp q.val)

/-- The unweighted Fourier representative reconstructs the existing D00 distribution. -/
theorem hMinusOneFourier_distribution_pairing (q : HMinusOne) (φ : 𝓢(ℝ, ℂ)) :
    sobolevRealToDistribution (-1) q φ =
      ∫ ξ, schwartzConj (angularFourierSchwartz (schwartzConj φ)) ξ *
        hMinusOneFourier q ξ := by
  simp [Lp.toTemperedDistribution_apply, sobolevTestMap, hMinusOneFourier,
    smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

end KdV
