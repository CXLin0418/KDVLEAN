import KdVLean.Stage5.Shifted

/-! Periodic derivative moments and resolvent-weighted spectral moments. -/

noncomputable section
namespace KdV.Stage5

/-- Squared L² mass of the mth derivative, expressed in angular Fourier coordinates. -/
def momentQ (m : ℕ) (q : Profile) : ℝ :=
  ∑' j : ℤ, frequency j ^ (2 * m) * ‖q.coeff j‖ ^ 2

/-- Periodic resolvent moment Iₙ at a positive spectral parameter. -/
def spectralI (n : ℕ) (κ : ℝ) (q : Profile) : ℝ :=
  ∑' j : ℤ, frequency j ^ (2 * n) * ‖q.coeff j‖ ^ 2 / (frequency j ^ 2 + 4 * κ ^ 2)

/-- Parseval at derivative order m identifies the physical and Fourier energies. -/
theorem momentQ_hasSum (m : ℕ) (q : Profile) :
    HasSum (fun j : ℤ => frequency j ^ (2 * m) * ‖q.coeff j‖ ^ 2)
      (∫ x in (0 : ℝ)..1, (q.spatialDeriv m).pullback x ^ 2) := by
  have h := fourierCoeff_parseval (q.spatialDeriv m)
  have hnorm (j : ℤ) : ‖(q.spatialDeriv m).coeff j‖ ^ 2 = frequency j ^ (2 * m) * ‖q.coeff j‖ ^ 2 := by
    simp [fourierCoeff_spatialDeriv, norm_pow, mul_pow, Real.norm_eq_abs,
      pow_right_comm |frequency j| m 2, pow_mul]
  simpa only [hnorm] using h

/-- The spectral moment equals the squared derivative integral over one period. -/
theorem momentQ_eq_integral (m : ℕ) (q : Profile) :
    momentQ m q = ∫ x in (0 : ℝ)..1, (q.spatialDeriv m).pullback x ^ 2 :=
  (momentQ_hasSum m q).tsum_eq

/-- For positive κ the resolvent moments converge absolutely at every integer order. -/
theorem spectralI_summable (n : ℕ) (κ : ℝ) (q : Profile) : 0 < κ →
    Summable (fun j : ℤ => frequency j ^ (2 * n) * ‖q.coeff j‖ ^ 2 / (frequency j ^ 2 + 4 * κ ^ 2)) := by
  intro hκ
  have hm (j : ℤ) : 0 ≤ frequency j ^ (2 * n) * ‖q.coeff j‖ ^ 2 :=
    mul_nonneg ((even_two_mul n).pow_nonneg _) (sq_nonneg _)
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (hm j) (by positivity)) (fun j => ?_)
    ((momentQ_hasSum n q).summable.div_const (4 * κ ^ 2))
  exact div_le_div_of_nonneg_left (hm j) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

/-- The zero Fourier coefficient records the full real mean. -/
theorem zeroCoeff_eq_integral (q : Profile) :
    q.coeff 0 = ((∫ x in (0 : ℝ)..1, q.pullback x : ℝ) : ℂ) := by
  simpa [Profile.coeff, Profile.pullback, intervalIntegral.integral_ofReal] using
    fourierCoeff_eq_unitInterval q.toContinuousMap 0

/-- The zero Fourier coefficient is bounded by the standard norm at every Sobolev order. -/
theorem zeroCoeff_le_norm (s : ℝ) (u : Sobolev s) : ‖physicalCoeff s 0 u.val‖ ≤ ‖u‖ := by
  change ‖(standardWeight s 0)⁻¹ • u.val 0‖ ≤ ‖u.val‖
  simpa [standardWeight, frequency] using lp.norm_apply_le_norm (by norm_num) u.val 0

end KdV.Stage5
