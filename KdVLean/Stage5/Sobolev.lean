import KdVLean.Stage5.Fourier
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! Real periodic Sobolev spaces in weighted Fourier coordinates. -/

noncomputable section

namespace KdV.Stage5

/-- Multiplying physical coefficients by this factor gives the ordinary ℓ² coordinates. -/
def standardWeight (s : ℝ) (j : ℤ) : ℝ := (1 + frequency j ^ 2) ^ (s / 2)

abbrev FourierCoordinates := lp (fun _ : ℤ => ℂ) 2

/-- Recover one physical coefficient from the weighted coordinates. -/
def physicalCoeff (s : ℝ) (j : ℤ) : FourierCoordinates →L[ℝ] ℂ :=
  (standardWeight s j)⁻¹ • lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j

/-- Conjugate symmetry of the physical Fourier coefficients is a closed real-linear condition. -/
def realFourierSubspace (s : ℝ) : ClosedSubmodule ℝ FourierCoordinates :=
  ⨅ j : ℤ, (⊥ : ClosedSubmodule ℝ ℂ).comap
    (physicalCoeff s (-j) - Complex.conjCLE.toContinuousLinearMap.comp (physicalCoeff s j))

/-- The real Sobolev space of order s, with its inherited Hilbert norm. -/
abbrev Sobolev (s : ℝ) : Type := ↥(realFourierSubspace s).toSubmodule

instance (s : ℝ) : CompleteSpace (Sobolev s) :=
  inferInstanceAs (CompleteSpace (realFourierSubspace s))

private theorem nat_weight_bound (t : ℝ) (n : ℕ) :
    (1 + t ^ 2) ^ n ≤ 2 ^ n * (1 + (t ^ 2) ^ n) := by
  have h : 1 + t ^ 2 ≤ 2 * max 1 (t ^ 2) := by
    linarith [le_max_left (1 : ℝ) (t ^ 2), le_max_right (1 : ℝ) (t ^ 2)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + t ^ 2 by positivity) h n
  rw [mul_pow] at hpow
  rcases le_total (t ^ 2) 1 with ht | ht <;>
    simp [ht] at hpow <;> nlinarith [pow_nonneg (sq_nonneg t) n,
      mul_nonneg (show 0 ≤ (2 : ℝ)^n by positivity) (pow_nonneg (sq_nonneg t) n),
      show 0 ≤ (2 : ℝ)^n by positivity]

/-- Smooth unit-periodic profiles have finite standard Sobolev norm at every real order. -/
theorem smooth_weighted_summable (q : Profile) (s : ℝ) :
    Summable (fun j : ℤ => (1 + frequency j ^ 2) ^ s * ‖q.coeff j‖ ^ 2) := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  have h0 := (fourierCoeff_parseval q).summable
  have hd := (fourierCoeff_parseval (q.spatialDeriv m)).summable
  have hnorm (j : ℤ) : ‖(q.spatialDeriv m).coeff j‖ ^ 2 =
      (frequency j ^ 2) ^ m * ‖q.coeff j‖ ^ 2 := by
    simp [fourierCoeff_spatialDeriv, norm_pow, mul_pow, Real.norm_eq_abs,
      pow_right_comm |frequency j| m 2]
  simp only [hnorm] at hd
  have hmajor := (h0.add hd).mul_left ((2 : ℝ) ^ m)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hmajor
  have hw := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + frequency j ^ 2 by linarith [sq_nonneg (frequency j)]) hm
  rw [Real.rpow_natCast] at hw
  have hle := mul_le_mul_of_nonneg_right (hw.trans (nat_weight_bound (frequency j) m))
    (sq_nonneg ‖q.coeff j‖)
  simpa only [Pi.add_apply, mul_add, add_mul, mul_assoc, one_mul] using hle

private theorem standardWeight_pos (s : ℝ) (j : ℤ) : 0 < standardWeight s j :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem standardWeight_sq (s : ℝ) (j : ℤ) :
    standardWeight s j ^ 2 = (1 + frequency j ^ 2) ^ s := by
  rw [standardWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private def smoothCoordinates (s : ℝ) (q : Profile) : FourierCoordinates :=
  ⟨fun j => standardWeight s j • q.coeff j, memℓp_gen (by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (standardWeight_pos _ _), mul_pow,
      standardWeight_sq] using smooth_weighted_summable q s)⟩

private theorem physicalCoeff_smooth (s : ℝ) (j : ℤ) (q : Profile) :
    physicalCoeff s j (smoothCoordinates s q) = q.coeff j :=
  inv_smul_smul₀ (standardWeight_pos s j).ne' (q.coeff j)

/-- Embed a real smooth periodic profile using its weighted Fourier sequence. -/
def toSobolev (s : ℝ) (q : Profile) : Sobolev s :=
  ⟨smoothCoordinates s q, ClosedSubmodule.mem_iInf.mpr (fun j => by
    change physicalCoeff s (-j) (smoothCoordinates s q) -
      Complex.conjCLE (physicalCoeff s j (smoothCoordinates s q)) = 0
    simp only [physicalCoeff_smooth, fourierCoeff_neg, Complex.conjCLE_apply, sub_self])⟩

/-- The inherited Hilbert norm recovers the standard squared Fourier series. -/
theorem norm_toSobolev_sq (s : ℝ) (q : Profile) : ‖toSobolev s q‖ ^ 2 =
    ∑' j : ℤ, (1 + frequency j ^ 2) ^ s * ‖q.coeff j‖ ^ 2 := by
  change ‖smoothCoordinates s q‖ ^ 2 = _
  simpa [smoothCoordinates, norm_smul, Real.norm_eq_abs, abs_of_pos (standardWeight_pos _ _),
    mul_pow, standardWeight_sq] using lp.norm_rpow_eq_tsum (by norm_num) (smoothCoordinates s q)

/-- Squared Sobolev distance in the same Fourier coordinates, for two smooth profiles. -/
theorem norm_sub_toSobolev_sq (s : ℝ) (p q : Profile) : ‖toSobolev s p - toSobolev s q‖ ^ 2 =
    ∑' j : ℤ, (1 + frequency j ^ 2) ^ s * ‖p.coeff j - q.coeff j‖ ^ 2 := by
  change ‖smoothCoordinates s p - smoothCoordinates s q‖ ^ 2 = _
  have coord (j : ℤ) : (smoothCoordinates s p - smoothCoordinates s q) j =
      standardWeight s j • (p.coeff j - q.coeff j) := (smul_sub _ _ _).symm
  simpa [coord, norm_smul, Real.norm_eq_abs, abs_of_pos (standardWeight_pos _ _), mul_pow,
    standardWeight_sq] using lp.norm_rpow_eq_tsum (by norm_num) (smoothCoordinates s p - smoothCoordinates s q)

end KdV.Stage5
