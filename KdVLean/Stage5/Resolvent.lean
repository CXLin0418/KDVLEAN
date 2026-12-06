import KdVLean.Stage5.GreenKernel
import KdVLean.Stage5.Moments
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! The free resolvent and its smooth sandwich as bounded operators on periodic complex L². -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction ENNReal
namespace KdV.Stage5

abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))

private def diagonal (m : ℝ →ᵇ ℂ) : FourierCoordinates →L[ℂ] FourierCoordinates :=
  lp.mapCLM 2 (fun j : ℤ => m (frequency j) • ContinuousLinearMap.id ℂ ℂ)
    (norm_nonneg m) (fun j => by simpa [norm_smul] using m.norm_coe_le_norm (frequency j))

private def circleMultiplier (m : ℝ →ᵇ ℂ) : CircleL2 →L[ℂ] CircleL2 :=
  (fourierBasis (T := 1)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal m).comp (fourierBasis (T := 1)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The periodic resolvent with symbol (ξ²+κ²)⁻¹. -/
def circleR0 (κ : ℝ) (hκ : 0 < κ) : CircleL2 →L[ℂ] CircleL2 :=
  circleMultiplier (R0Symbol κ hκ)

/-- Positive Fourier square root of the periodic resolvent. -/
def circleSqrtR0 (κ : ℝ) (hκ : 0 < κ) : CircleL2 →L[ℂ] CircleL2 :=
  circleMultiplier (sqrtR0Symbol κ hκ)

private def profileBounded (q : Profile) : UnitAddCircle →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (q.toContinuousMap x : ℂ), Complex.continuous_ofReal.comp q.toContinuousMap.continuous⟩

/-- Multiplication by the actual smooth real profile, acting on complex L². -/
def profileMultiplier (q : Profile) : CircleL2 →L[ℂ] CircleL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL AddCircle.haarAddCircle ⊤ 2 2
    (((profileBounded q).memLp_top (μ := AddCircle.haarAddCircle)).toLp _)

/-- The bounded smooth sandwich on complex L² of the circle. -/
def smoothSandwich (κ : ℝ) (hκ : 0 < κ) (q : Profile) : CircleL2 →L[ℂ] CircleL2 :=
  (circleSqrtR0 κ hκ).comp ((profileMultiplier q).comp (circleSqrtR0 κ hκ))

private theorem repr_multiplier (m : ℝ →ᵇ ℂ) (f : CircleL2) :
    (fourierBasis (T := 1)).repr (circleMultiplier m f) = diagonal m ((fourierBasis (T := 1)).repr f) := by
  simp [circleMultiplier]

private theorem coeff_multiplier (m : ℝ →ᵇ ℂ) (f : CircleL2) (j : ℤ) :
    fourierCoeff (circleMultiplier m f) j = m (frequency j) * fourierCoeff f j := by
  rw [← fourierBasis_repr, repr_multiplier, ← fourierBasis_repr]
  rfl

/-- The periodic resolvent acts with the unshifted resolvent symbol. -/
theorem circleR0_coeff (κ : ℝ) (hκ : 0 < κ) (f : CircleL2) (j : ℤ) :
    fourierCoeff (circleR0 κ hκ f) j = (((frequency j ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) * fourierCoeff f j :=
  coeff_multiplier (R0Symbol κ hκ) f j

/-- Fourier action of the positive square root on every periodic L² input. -/
theorem circleSqrtR0_coeff (κ : ℝ) (hκ : 0 < κ) (f : CircleL2) (j : ℤ) :
    fourierCoeff (circleSqrtR0 κ hκ f) j =
      (((Real.sqrt (frequency j ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ) * fourierCoeff f j :=
  coeff_multiplier (sqrtR0Symbol κ hκ) f j

private theorem equal_coeff {f g : CircleL2} (h : ∀ j : ℤ, fourierCoeff f j = fourierCoeff g j) : f = g := by
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext j
  simpa only [fourierBasis_repr] using h j

/-- The Fourier square root composes to the free resolvent. -/
theorem circleSqrtR0_sq (κ : ℝ) (hκ : 0 < κ) :
    (circleSqrtR0 κ hκ).comp (circleSqrtR0 κ hκ) = circleR0 κ hκ := by
  ext1 f
  apply equal_coeff
  intro j
  simp only [ContinuousLinearMap.comp_apply, circleSqrtR0_coeff, circleR0_coeff, ← mul_assoc,
    ← sq, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (show 0 ≤ frequency j ^ 2 + κ ^ 2 by positivity)]

private theorem multiplier_basis (m : ℝ →ᵇ ℂ) (n : ℤ) :
    circleMultiplier m ((fourierBasis (T := 1)) n) = m (frequency n) • ((fourierBasis (T := 1)) n) := by
  apply (fourierBasis (T := 1)).repr.injective
  rw [repr_multiplier, map_smul, HilbertBasis.repr_self]
  apply lp.ext
  funext j
  change m (frequency j) * (lp.single (E := fun _ : ℤ => ℂ) 2 n 1 j) =
    m (frequency n) * (lp.single (E := fun _ : ℤ => ℂ) 2 n 1 j)
  by_cases h : j = n
  · rw [h]
  · rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 n 1 h]
    simp

private theorem norm_circleMultiplier_le (m : ℝ →ᵇ ℂ) : ‖circleMultiplier m‖ ≤ ‖m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f => ?_)
  rw [← (fourierBasis (T := 1)).repr.norm_map (circleMultiplier m f), repr_multiplier]
  simpa only [LinearIsometryEquiv.norm_map] using (diagonal m).le_of_opNorm_le
    (lp.norm_mapCLM_le 2 _ (norm_nonneg m) _) ((fourierBasis (T := 1)).repr f)

/-- The constant Fourier mode attains the operator norm of the square root. -/
theorem circleSqrtR0_norm (κ : ℝ) (hκ : 0 < κ) : ‖circleSqrtR0 κ hκ‖ = κ⁻¹ := by
  refine le_antisymm ((norm_circleMultiplier_le _).trans (norm_sqrtR0Symbol_le κ hκ)) ?_
  have h := (circleMultiplier (sqrtR0Symbol κ hκ)).le_opNorm ((fourierBasis (T := 1)) 0)
  rw [multiplier_basis, norm_smul, (fourierBasis (T := 1)).orthonormal.1 0, mul_one, mul_one] at h
  simpa [circleSqrtR0, frequency, Real.sqrt_sq hκ.le, abs_of_pos hκ] using h

/-- The multiplier agrees almost everywhere with multiplication by the given real profile. -/
theorem profileMultiplier_apply_ae (q : Profile) (f : CircleL2) :
    (profileMultiplier q f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (fun x => (q.toContinuousMap x : ℂ) * f x) := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (((profileBounded q).memLp_top (μ := AddCircle.haarAddCircle)).toLp _) f,
    ((profileBounded q).memLp_top (μ := AddCircle.haarAddCircle)).coeFn_toLp] with x hmul hm
  rw [hm] at hmul
  exact hmul

private theorem coeff_profile_basis (q : Profile) (m n : ℤ) :
    fourierCoeff (profileMultiplier q ((fourierBasis (T := 1)) n)) m = q.coeff (m - n) := by
  unfold Profile.coeff fourierCoeff
  apply integral_congr_ae
  have hf : (⇑((fourierBasis (T := 1)) n) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] fourier n := by
    rw [coe_fourierBasis]; exact coeFn_fourierLp 2 n
  filter_upwards [profileMultiplier_apply_ae q ((fourierBasis (T := 1)) n), hf] with z hmul hz
  have hchar : fourier (-(m - n)) z = fourier (-m) z * fourier n z := by
    rw [show -(m - n) = -m + n by abel, fourier_add]
  simp only [hmul, hz, hchar, smul_eq_mul]
  ring

private theorem coeff_smul_lp (a : ℂ) (f : CircleL2) (j : ℤ) :
    fourierCoeff (a • f) j = a * fourierCoeff f j := by
  rw [← fourierBasis_repr, map_smul, ← fourierBasis_repr]
  rfl

/-- Matrix entries of the actual smooth L² sandwich in the period-one Fourier basis. -/
theorem smoothSandwich_matrix (κ : ℝ) (hκ : 0 < κ) (q : Profile) (m n : ℤ) :
    fourierCoeff (smoothSandwich κ hκ q ((fourierBasis (T := 1)) n)) m = q.coeff (m - n) /
      ((Real.sqrt (frequency m ^ 2 + κ ^ 2) : ℂ) * (Real.sqrt (frequency n ^ 2 + κ ^ 2) : ℂ)) := by
  change fourierCoeff (circleSqrtR0 κ hκ (profileMultiplier q (circleMultiplier (sqrtR0Symbol κ hκ)
    ((fourierBasis (T := 1)) n)))) m = _
  rw [circleSqrtR0_coeff, multiplier_basis, map_smul, coeff_smul_lp, coeff_profile_basis]
  simp [sqrtR0Symbol_apply, div_eq_mul_inv, mul_comm, mul_assoc]

private theorem norm_profile_le (q : Profile) : ‖profileMultiplier q‖ ≤ ‖q.toContinuousMap‖ := by
  let v := ((profileBounded q).memLp_top (μ := AddCircle.haarAddCircle)).toLp _
  have hv : ‖v‖ ≤ ‖q.toContinuousMap‖ := by
    rw [Lp.norm_toLp]
    apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
    rw [eLpNorm_exponent_top (profileBounded q).continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall (fun x => by
      simpa [profileBounded] using q.toContinuousMap.norm_coe_le_norm x)
  let T := (ContinuousLinearMap.mul ℂ ℂ).holderL (AddCircle.haarAddCircle (T := (1 : ℝ))) ⊤ 2 2
  have hT : ‖T‖ ≤ 1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le.trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  exact (T.le_opNorm v).trans ((mul_le_mul hT hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Operator norm bound for the sandwich, with the actual spatial supremum norm. -/
theorem smoothSandwich_norm_le (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    ‖smoothSandwich κ hκ q‖ ≤ (κ ^ 2)⁻¹ * ‖q.toContinuousMap‖ := by
  have hS := circleSqrtR0_norm κ hκ
  have hm := ContinuousLinearMap.opNorm_comp_le (profileMultiplier q) (circleSqrtR0 κ hκ)
  have ha := ContinuousLinearMap.opNorm_comp_le (circleSqrtR0 κ hκ) ((profileMultiplier q).comp (circleSqrtR0 κ hκ))
  calc
    _ ≤ ‖circleSqrtR0 κ hκ‖ * (‖profileMultiplier q‖ * ‖circleSqrtR0 κ hκ‖) := ha.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    _ ≤ κ⁻¹ * (‖q.toContinuousMap‖ * κ⁻¹) := by rw [hS]; gcongr; exact norm_profile_le q
    _ = _ := by ring

private theorem symmetric_profile (q : Profile) : IsSelfAdjoint (profileMultiplier q) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [profileMultiplier_apply_ae q f, profileMultiplier_apply_ae q g] with x hf hg
  simp [RCLike.inner_apply, hf, hg, mul_comm, mul_left_comm]

private theorem symmetric_root (κ : ℝ) (hκ : 0 < κ) : IsSelfAdjoint (circleSqrtR0 κ hκ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (circleSqrtR0 κ hκ f) g = inner ℂ f (circleSqrtR0 κ hκ g)
  let e := (fourierBasis (T := 1)).repr
  rw [← e.inner_map_map (circleSqrtR0 κ hκ f) g, ← e.inner_map_map f (circleSqrtR0 κ hκ g),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  simp [e, fourierBasis_repr, circleSqrtR0_coeff, RCLike.inner_apply, mul_assoc, mul_left_comm]

/-- The smooth sandwich is self-adjoint for every real profile. -/
theorem smoothSandwich_selfAdjoint (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    IsSelfAdjoint (smoothSandwich κ hκ q) := by
  have hS := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (symmetric_root κ hκ)
  have hM := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (symmetric_profile q)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact (hS _ _).trans ((hM _ _).trans (hS _ _))

/-- The Fourier basis diagonalizes the square root on the circle. -/
theorem circleSqrtR0_basis (κ : ℝ) (hκ : 0 < κ) (n : ℤ) :
    circleSqrtR0 κ hκ ((fourierBasis (T := 1)) n) =
      (((Real.sqrt (frequency n ^ 2 + κ ^ 2))⁻¹ : ℝ) : ℂ) • ((fourierBasis (T := 1)) n) :=
  multiplier_basis (sqrtR0Symbol κ hκ) n

end KdV.Stage5
