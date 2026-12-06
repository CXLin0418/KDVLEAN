import KdVLean.Stage5.SupEmbedding
import KdVLean.Stage5.Moments

/-! Shifted periodic Sobolev norms of a smooth profile and its derivatives. -/

noncomputable section
namespace KdV.Stage5

/-- The shifted Sobolev norm of a smooth periodic profile. -/
def norm4 (s : ℝ) (q : Profile) : ℝ := Real.sqrt (toSobolev s q).shiftedNormSq

/-- The constant given by Fourier inversion and Cauchy–Schwarz on the unit circle. -/
def periodicEmbeddingConstant : ℝ := Real.sqrt (∑' j : ℤ, (4 + frequency j ^ 2)⁻¹)

theorem shifted_embedding_weight_summable : Summable (fun j : ℤ => (4 + frequency j ^ 2)⁻¹) := by
  apply twoThirds_weight_summable.of_nonneg_of_le (fun j => by positivity)
  intro j
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + frequency j ^ 2 by positivity)
    (show 1 + frequency j ^ 2 ≤ 4 + frequency j ^ 2 by linarith) (show (-1 : ℝ) ≤ 0 by norm_num)
  rw [Real.rpow_neg_one, Real.rpow_neg_one] at h
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + frequency j ^ 2 by linarith [sq_nonneg (frequency j)])
    (show (-1 : ℝ) ≤ -2/3 by norm_num)
  exact h.trans (by simpa only [Real.rpow_neg_one] using hpow)

private theorem shifted_coefficient_bound (q : Profile) (F : Finset ℤ) :
    ∑ j ∈ F, ‖q.coeff j‖ ≤ periodicEmbeddingConstant * norm4 1 q := by
  let f := fun j : ℤ => (4 + frequency j ^ 2)⁻¹
  let g := fun j : ℤ => (4 + frequency j ^ 2) * ‖q.coeff j‖ ^ 2
  have hf (j : ℤ) : 0 ≤ f j := by dsimp [f]; positivity
  have hg (j : ℤ) : 0 ≤ g j := by dsimp [g]; positivity
  have he (j : ℤ) : Real.sqrt (f j) * Real.sqrt (g j) = ‖q.coeff j‖ := by
    rw [← Real.sqrt_mul (hf j)]
    dsimp only [f, g]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, Real.sqrt_sq (norm_nonneg _)]
  have hcs := Real.sum_sqrt_mul_sqrt_le F hf hg
  simp_rw [he] at hcs
  have hs : Summable g := by
    apply (shiftedMass_summable 1 (toSobolev 1 q)).congr
    intro j
    simp [g, Sobolev.shiftedMass, physicalCoeff_toSobolev]
  have hgts : (∑' j, g j) = (toSobolev 1 q).shiftedNormSq := by
    simp [g, Sobolev.shiftedNormSq, Sobolev.shiftedMass, physicalCoeff_toSobolev]
  refine hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact Real.sqrt_le_sqrt (shifted_embedding_weight_summable.sum_le_tsum F (fun j _ => hf j))
  · simpa only [norm4, ← hgts] using Real.sqrt_le_sqrt (hs.sum_le_tsum F (fun j _ => hg j))

theorem sup_le_shifted_one : ∀ q : Profile, ‖q.toContinuousMap‖ ≤ periodicEmbeddingConstant * norm4 1 q := by
  intro q
  have hnorm := summable_of_sum_le (fun j : ℤ => norm_nonneg (q.coeff j)) (shifted_coefficient_bound q)
  have hs : Summable (fourierCoeff q.complexWeight) := hnorm.of_norm
  have htotal := Real.tsum_le_of_sum_le (fun j : ℤ => norm_nonneg (q.coeff j)) (shifted_coefficient_bound q)
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  intro x
  have he := has_pointwise_sum_fourier_series_of_summable hs x
  have hcoeff (j : ℤ) : fourierCoeff q.complexWeight j = q.coeff j := rfl
  have hsum : Summable (fun j : ℤ => ‖fourierCoeff q.complexWeight j • fourier j x‖) := by
    simpa only [norm_smul, fourier_apply, Circle.norm_coe, mul_one, hcoeff] using hnorm
  calc
    ‖q.toContinuousMap x‖ = ‖q.complexWeight x‖ := (Complex.norm_real _).symm
    _ = _ := congrArg norm he.tsum_eq.symm
    _ ≤ _ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := by
      simpa only [norm4, periodicEmbeddingConstant, norm_smul, fourier_apply, Circle.norm_coe, mul_one, hcoeff] using htotal

private theorem shifted_nat_series (p : ℕ) (q : Profile) :
    HasSum (fun j : ℤ => (4 + frequency j ^ 2) ^ p * ‖q.coeff j‖ ^ 2)
      (toSobolev p q).shiftedNormSq := by
  apply (shiftedMass_summable (p : ℝ) (toSobolev p q)).hasSum.congr_fun
  intro j
  simp [Sobolev.shiftedMass, physicalCoeff_toSobolev]

private theorem shifted_derivative_norm (p i d : ℕ) (q : Profile) (hle : p + i ≤ d) :
    norm4 p (q.spatialDeriv i) ≤ norm4 d q := by
  apply Real.sqrt_le_sqrt
  rw [← (shifted_nat_series p (q.spatialDeriv i)).tsum_eq, ← (shifted_nat_series d q).tsum_eq]
  apply (shifted_nat_series p (q.spatialDeriv i)).summable.tsum_le_tsum _ (shifted_nat_series d q).summable
  intro j
  have hn : ‖(q.spatialDeriv i).coeff j‖ ^ 2 = (frequency j ^ 2) ^ i * ‖q.coeff j‖ ^ 2 := by
    simp [fourierCoeff_spatialDeriv, norm_pow, mul_pow, Real.norm_eq_abs, pow_right_comm |frequency j| i 2]
  have hx : 1 ≤ 4 + frequency j ^ 2 := by linarith [sq_nonneg (frequency j)]
  have ht : (frequency j ^ 2) ^ i ≤ (4 + frequency j ^ 2) ^ i :=
    pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
  rw [hn, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left ht (pow_nonneg (by positivity) _)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ hx hle)

theorem derivative_L2_le_shifted : ∀ (d i : ℕ) (q : Profile), i ≤ d →
    Real.sqrt (∫ x in (0 : ℝ)..1, (q.spatialDeriv i).pullback x ^ 2) ≤ norm4 d q := by
  intro d i q hi
  have h := shifted_derivative_norm 0 i d q (by omega)
  have he := (shifted_nat_series 0 (q.spatialDeriv i)).unique (by simpa using fourierCoeff_parseval (q.spatialDeriv i) :
    HasSum (fun j : ℤ => (4 + frequency j ^ 2) ^ (0 : ℕ) * ‖(q.spatialDeriv i).coeff j‖ ^ 2)
      (∫ x in (0 : ℝ)..1, (q.spatialDeriv i).pullback x ^ 2))
  simpa only [norm4, he] using h

theorem derivative_sup_le_shifted : ∀ (d i : ℕ) (q : Profile), i < d →
    ‖(q.spatialDeriv i).toContinuousMap‖ ≤ periodicEmbeddingConstant * norm4 d q := by
  intro d i q hi
  apply (sup_le_shifted_one (q.spatialDeriv i)).trans
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one] using shifted_derivative_norm 1 i d q (by omega)) (Real.sqrt_nonneg _)

end KdV.Stage5
