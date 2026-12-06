import KdVLean.Stage5.Profile

/-! Fourier coefficients for real profiles on the circle of period one. -/

noncomputable section
open MeasureTheory

namespace KdV.Stage5

/-- The coefficient in the probability-Haar Fourier basis, written on a unit interval. -/
theorem fourierCoeff_eq_unitInterval (q : C(AddCircle (1 : ℝ), ℝ)) (j : ℤ) :
    fourierCoeff (fun z => (q z : ℂ)) j =
      ∫ x in (0 : ℝ)..1,
        (q (x : AddCircle (1 : ℝ)) : ℂ) *
          Complex.exp (-(Complex.I * ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * (x : ℂ))) := by
  simpa [fourier_coe_apply, ← Complex.exp_conj, map_ofNat, mul_comm, mul_left_comm,
    mul_assoc] using
    fourierCoeff_eq_intervalIntegral (fun z => (q z : ℂ)) j (0 : ℝ)

private def character (j : ℤ) (x : ℝ) : ℂ :=
  fourier (-j) (x : AddCircle (1 : ℝ))

private theorem coeff_eq_character (q : Profile) (j : ℤ) :
    q.coeff j = ∫ x in (0 : ℝ)..1, character j x * (q.pullback x : ℂ) := by
  simpa [Profile.coeff, Profile.pullback, character, fourier_coe_apply, ← Complex.exp_conj,
    map_ofNat, mul_comm, mul_left_comm, mul_assoc] using fourierCoeff_eq_unitInterval q.toContinuousMap j

private theorem character_deriv (j : ℤ) (x : ℝ) :
    HasDerivAt (fun t => character j t) (-(Complex.I * (frequency j : ℂ)) * character j x) x := by
  simpa [character, frequency, mul_comm, mul_left_comm, mul_assoc] using
    hasDerivAt_fourier_neg (1 : ℝ) j x

private theorem coeff_deriv (q p : Profile)
    (h : ∀ x, HasDerivAt q.pullback (p.pullback x) x) (j : ℤ) :
    p.coeff j = Complex.I * (frequency j : ℂ) * q.coeff j := by
  have hc : Continuous (character j) := continuous_iff_continuousAt.2
    (fun x => (character_deriv j x).continuousAt)
  have hp : Continuous (fun x => (p.pullback x : ℂ)) :=
    Complex.continuous_ofReal.comp p.smooth.continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun t _ => character_deriv j t) (fun t _ => (h t).ofReal_comp)
    ((continuous_const.mul hc).intervalIntegrable _ _) (hp.intervalIntegrable _ _)
  have hper : q.pullback 1 = q.pullback 0 := by
    simp [Profile.pullback, AddCircle.coe_period]
  have hcper : character j 1 = character j 0 := by
    simp [character, AddCircle.coe_period]
  rw [coeff_eq_character, coeff_eq_character, hibp, hper, hcper, sub_self, zero_sub]
  simp [mul_assoc, intervalIntegral.integral_const_mul]

/-- Each spatial derivative contributes its signed angular-frequency multiplier. -/
theorem fourierCoeff_spatialDeriv (q : Profile) (m : ℕ) (j : ℤ) :
    (q.spatialDeriv m).coeff j = (Complex.I * (frequency j : ℂ)) ^ m * q.coeff j := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, coeff_eq_character]
    change (∫ x in (0 : ℝ)..1, character j x * ((iteratedDeriv 0 q.pullback x : ℝ) : ℂ)) = _
    rw [iteratedDeriv_zero]
  | succ m ih =>
    have hd (x : ℝ) : HasDerivAt (q.spatialDeriv m).pullback ((q.spatialDeriv (m + 1)).pullback x) x := by
      change HasDerivAt (iteratedDeriv m q.pullback) (iteratedDeriv (m + 1) q.pullback x) x
      rw [iteratedDeriv_succ]
      exact (((q.spatialDeriv m).smooth.differentiable (by simp)) x).hasDerivAt
    simp only [coeff_deriv _ _ hd, ih, pow_succ', mul_assoc]

/-- Reality of the spatial profile pairs the positive and negative modes. -/
theorem fourierCoeff_neg (q : Profile) (j : ℤ) :
    q.coeff (-j) = (starRingEnd ℂ) (q.coeff j) := by
  simp [Profile.coeff, fourierCoeff, ← integral_conj, smul_eq_mul]

private theorem character_translate (j : ℤ) (h x : ℝ) :
    Complex.exp (Complex.I * (h : ℂ) * (frequency j : ℂ)) * character j (x + h) =
      character j x := by
  simp only [character, fourier_coe_apply, ← Complex.exp_add, frequency, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Int.cast_neg, div_one]
  congr 1
  ring

/-- The translation x ↦ x+h contributes the positive phase at frequency ξⱼ. -/
theorem fourierCoeff_translate (q : Profile) (h : ℝ) (j : ℤ) :
    (q.translate h).coeff j = Complex.exp (Complex.I * (h : ℂ) * (frequency j : ℂ)) * q.coeff j := by
  let f (x : ℝ) := character j x * (q.pullback x : ℂ)
  have hp : Function.Periodic f 1 := fun x => by
    simp only [f, character, Profile.pullback, AddCircle.coe_add_period]
  have hshift : (∫ x in (0 : ℝ)..1, f (x + h)) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 h] using
      hp.intervalIntegral_add_eq h 0
  rw [coeff_eq_character, coeff_eq_character]
  change (∫ x in (0 : ℝ)..1, character j x * (q.pullback (x + h) : ℂ)) =
    Complex.exp (Complex.I * (h : ℂ) * (frequency j : ℂ)) * ∫ x in (0 : ℝ)..1, f x
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun x _ => by simp only [f, ← mul_assoc, character_translate])

/-- Parseval for the real lift with Lebesgue measure on a full period. -/
theorem fourierCoeff_parseval (q : Profile) :
    HasSum (fun j : ℤ => ‖q.coeff j‖ ^ 2) (∫ x in (0 : ℝ)..1, (q.pullback x) ^ 2) := by
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z => (q.toContinuousMap z : ℂ), Complex.continuous_ofReal.comp q.toContinuousMap.continuous⟩
  let F := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f
  have h := hasSum_sq_fourierCoeff (T := 1) F
  have hcoeff (j : ℤ) : fourierCoeff F j = q.coeff j := fourierCoeff_toLp f j
  simp only [hcoeff] at h
  have he : F =ᵐ[AddCircle.haarAddCircle] f := ContinuousMap.coeFn_toLp _ f
  have heq : (∫ z, ‖F z‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ z, ‖f z‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_congr_ae (he.mono (fun _ hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz))
  rw [heq, AddCircle.integral_haarAddCircle, inv_one, one_smul] at h
  have hint := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun z => ‖f z‖ ^ 2)
  rw [← hint] at h
  simpa [f, Profile.pullback, Real.norm_eq_abs] using h

end KdV.Stage5
