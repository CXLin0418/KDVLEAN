import KdVLean.Stage5.HSComparison
import KdVLean.Stage5.Solution
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Mean and mass of the supplied smooth real periodic KdV trajectories. -/

noncomputable section
open MeasureTheory
namespace KdV.Stage5

private theorem deriv_spatial (q : Profile) (m : ℕ) (x : ℝ) :
    HasDerivAt (q.spatialDeriv m).pullback ((q.spatialDeriv (m + 1)).pullback x) x := by
  change HasDerivAt (iteratedDeriv m q.pullback) (iteratedDeriv (m + 1) q.pullback x) x
  rw [iteratedDeriv_succ]
  exact (((q.spatialDeriv m).smooth.differentiable (by simp)) x).hasDerivAt

private theorem deriv_profile (q : Profile) (x : ℝ) :
    HasDerivAt q.pullback ((q.spatialDeriv 1).pullback x) x := by
  change HasDerivAt q.pullback (iteratedDeriv 1 q.pullback x) x
  rw [iteratedDeriv_one]
  exact (q.smooth.differentiable (by simp) x).hasDerivAt

private theorem endpoints (q : Profile) : q.pullback 1 = q.pullback 0 := by
  simp [Profile.pullback, AddCircle.coe_period]

/-- Integrating the periodic KdV velocity gives zero even at nonzero mean. -/
theorem mean_velocity_zero (q v : Profile) : (∀ x : ℝ, v.pullback x = -(q.spatialDeriv 3).pullback x +
    6 * q.pullback x * (q.spatialDeriv 1).pullback x) → v.coeff 0 = 0 := by
  intro hv
  let F := fun x : ℝ => -(q.spatialDeriv 2).pullback x + 3 * (q.pullback x) ^ 2
  have hd (x : ℝ) : HasDerivAt F (v.pullback x) x := by
    rw [hv]
    convert (deriv_spatial q 2 x).neg.add (((deriv_profile q x).fun_pow 2).const_mul 3) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun x _ => hd x) (v.smooth.continuous.intervalIntegrable 0 1)
  simp [zeroCoeff_eq_integral, h, F, endpoints]

/-- The smooth mass pairing vanishes by a full-period flux identity. -/
theorem mass_velocity_zero (q v : Profile) : (∀ x : ℝ, v.pullback x = -(q.spatialDeriv 3).pullback x +
    6 * q.pullback x * (q.spatialDeriv 1).pullback x) →
    (∫ x in (0 : ℝ)..1, 2 * q.pullback x * v.pullback x) = 0 := by
  intro hv
  let F := fun x : ℝ => -(2 * (q.pullback x * (q.spatialDeriv 2).pullback x)) +
    ((q.spatialDeriv 1).pullback x) ^ 2 + 4 * (q.pullback x) ^ 3
  have hd (x : ℝ) : HasDerivAt F (2 * q.pullback x * v.pullback x) x := by
    rw [hv]
    convert (((((deriv_profile q x).mul (deriv_spatial q 2 x)).const_mul 2).neg).add
      ((deriv_spatial q 1 x).fun_pow 2)).add (((deriv_profile q x).fun_pow 3).const_mul 4) using 1
    ring
  have hcont : Continuous (fun x => 2 * q.pullback x * v.pullback x) :=
    (continuous_const.mul q.smooth.continuous).mul v.smooth.continuous
  simpa [F, endpoints] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun x _ => hd x) (hcont.intervalIntegrable 0 1)

/-- The mean of every supplied periodic solution equals its initial mean at all real times. -/
theorem mean_conserved (q : ℝ → Profile) : IsPeriodicSolution q → ∀ t : ℝ, (q t).coeff 0 = (q 0).coeff 0 := by
  intro hq t
  let μ := (physicalCoeff (-1) 0).comp (realFourierSubspace (-1)).toSubmodule.subtypeL
  have he (p : Profile) : μ (toSobolev (-1) p) = p.coeff 0 := physicalCoeff_toSobolev (-1) p 0
  have hd (r : ℝ) : HasDerivAt (fun s => (q s).coeff 0) 0 r := by
    obtain ⟨v, ht, _, hv⟩ := hq r
    have hc := μ.hasFDerivAt.comp_hasDerivAt r ht
    simpa only [Function.comp_def, he, mean_velocity_zero (q r) v hv] using hc
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0

private def smoothComplex (q : Profile) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => (q.toContinuousMap z : ℂ), Complex.continuous_ofReal.comp q.toContinuousMap.continuous⟩

private def smoothL2 (q : Profile) : CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothComplex q)

private def hOneToL2 : Sobolev 1 →L[ℝ] CircleL2 :=
  ((circleSqrtR0 1 zero_lt_one).restrictScalars ℝ).comp
    (((fourierBasis (T := 1)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (realFourierSubspace 1).toSubmodule.subtypeL)

private theorem hOne_smooth (q : Profile) : hOneToL2 (toSobolev 1 q) = smoothL2 q := by
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext j
  rw [fourierBasis_repr, fourierBasis_repr]
  change fourierCoeff (circleSqrtR0 1 zero_lt_one ((fourierBasis (T := 1)).repr.symm _)) j =
    fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothComplex q)) j
  rw [circleSqrtR0_coeff, ← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply, fourierCoeff_toLp]
  have he := physicalCoeff_toSobolev 1 q j
  change (standardWeight 1 j)⁻¹ • ((toSobolev 1 q).val j) = q.coeff j at he
  change ((Real.sqrt (frequency j ^ 2 + 1 ^ 2))⁻¹ : ℝ) • ((toSobolev 1 q).val j) = q.coeff j
  rw [one_pow, add_comm (frequency j ^ 2) 1, Real.sqrt_eq_rpow]
  exact he

private theorem mass_inner (q v : Profile) :
    inner ℝ (smoothL2 q) (smoothL2 v) = ∫ x in (0 : ℝ)..1, q.pullback x * v.pullback x := by
  have hq : (smoothL2 q : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] smoothComplex q :=
    ContinuousMap.coeFn_toLp _ _
  have hv : (smoothL2 v : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] smoothComplex v :=
    ContinuousMap.coeFn_toLp _ _
  have he : inner ℝ (smoothL2 q) (smoothL2 v) =
      ∫ z, q.toContinuousMap z * v.toContinuousMap z ∂AddCircle.haarAddCircle := by
    rw [MeasureTheory.L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hq, hv] with z hqz hvz
    rw [hqz, hvz]
    change inner ℝ (q.toContinuousMap z : ℂ) (v.toContinuousMap z : ℂ) = _
    simp [RCLike.inner_apply, real_inner_eq_re_inner ℂ, mul_comm]
  rw [he, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
  rfl

private theorem smoothL2_mass (q : Profile) : ‖smoothL2 q‖ ^ 2 = momentQ 0 q := by
  rw [← real_inner_self_eq_norm_sq, mass_inner]
  have h := (fourierCoeff_parseval q).tsum_eq
  simpa only [momentQ, mul_zero, pow_zero, one_mul, pow_two] using h.symm

/-- Conservation of the squared L² mass using the supplied H¹ derivative along the trajectory. -/
theorem mass_conserved (q : ℝ → Profile) : IsPeriodicSolution q → ∀ t : ℝ, momentQ 0 (q t) = momentQ 0 (q 0) := by
  intro hq t
  have hd (r : ℝ) : HasDerivAt (fun s => momentQ 0 (q s)) 0 r := by
    obtain ⟨v, _, ht, hv⟩ := hq r
    have hc := (hOneToL2.hasFDerivAt.comp_hasDerivAt r ht).norm_sq
    have hz : 2 * inner ℝ (smoothL2 (q r)) (smoothL2 v) = 0 := by
      rw [mass_inner, ← intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using mass_velocity_zero (q r) v hv
    simpa only [Function.comp_def, hOne_smooth, smoothL2_mass, hz] using hc
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0

end KdV.Stage5
