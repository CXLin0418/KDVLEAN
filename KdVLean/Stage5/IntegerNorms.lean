import KdVLean.Stage5.ShiftedEmbedding
import KdVLean.Stage5.Admissibility

/-! Comparison of shifted periodic Sobolev norms with the homogeneous moments. -/

noncomputable section
open Finset
namespace KdV.Stage5

theorem norm4_series : ∀ (s : ℝ) (q : Profile),
    HasSum (fun j : ℤ => (4 + frequency j ^ 2)^s * ‖q.coeff j‖^2) (norm4 s q ^ 2) := by
  intro s q
  have hs := (shiftedMass_summable s (toSobolev s q)).hasSum
  have hpos : 0 ≤ (toSobolev s q).shiftedNormSq := tsum_nonneg fun _ =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  rw [norm4, Real.sq_sqrt hpos]
  apply hs.congr_fun
  intro j
  simp only [Sobolev.shiftedMass, physicalCoeff_toSobolev]

theorem norm4_mono : ∀ {s t : ℝ}, s ≤ t → ∀ q : Profile, norm4 s q ≤ norm4 t q := by
  intro s t h q
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  change norm4 s q ^ 2 ≤ norm4 t q ^ 2
  rw [← (norm4_series s q).tsum_eq, ← (norm4_series t q).tsum_eq]
  apply (norm4_series s q).summable.tsum_le_tsum _ (norm4_series t q).summable
  intro j
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (frequency j)]) h) (sq_nonneg _)

theorem norm4_zero : ∀ q : Profile, norm4 0 q = ‖toSobolev 0 q‖ := by
  intro q
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  change norm4 0 q ^ 2 = ‖toSobolev 0 q‖ ^ 2
  rw [← (norm4_series 0 q).tsum_eq, norm_toSobolev_sq]
  simp

theorem norm4_one_sq : ∀ q : Profile, norm4 1 q ^ 2 = momentQ 1 q + 4 * momentQ 0 q := by
  intro q
  have h0 := (momentQ_hasSum 0 q).summable
  have h1 := (momentQ_hasSum 1 q).summable
  rw [← (norm4_series 1 q).tsum_eq, momentQ, momentQ, ← tsum_mul_left, ← h1.tsum_add (h0.mul_left 4)]
  apply tsum_congr
  intro j
  simp only [Real.rpow_one, mul_zero, mul_one, pow_zero, one_mul, add_mul]
  ring

theorem momentQ_le_norm4_sq : ∀ (m : ℕ) (q : Profile), momentQ m q ≤ norm4 (m : ℝ) q ^ 2 := by
  intro m q
  have h := derivative_L2_le_shifted m m q le_rfl
  rw [← momentQ_eq_integral] at h
  have hQ : 0 ≤ momentQ m q := tsum_nonneg fun j =>
    mul_nonneg ((even_two_mul m).pow_nonneg _) (sq_nonneg _)
  simpa only [norm4, Real.sq_sqrt hQ] using (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).2 h

private theorem nat_series (m : ℕ) (q : Profile) :
    HasSum (fun j : ℤ => (4 + frequency j ^ 2)^m * ‖q.coeff j‖^2) (norm4 (m : ℝ) q ^ 2) := by
  simpa only [Real.rpow_natCast] using norm4_series (m : ℝ) q

private lemma weight_successor (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x+4)^(m+1) ≤ x^(m+1) + 4*((m+1:ℕ):ℝ)*(x+4)^m := by
  have hs : (∑ j ∈ range (m+1), (x+4)^j * x^(m+1-1-j)) ≤
      ∑ _j ∈ range (m+1), (x+4)^m := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith : x ≤ x+4) _) (by positivity)).trans_eq
    rw [← pow_add, show j+(m+1-1-j)=m by omega]
  simp only [sum_const,card_range,nsmul_eq_mul] at hs
  have he := geom_sum₂_mul (x+4) x (m+1)
  rw [show x+4-x=4 by ring] at he
  linarith

theorem norm4_integer_successor : ∀ (m : ℕ) (q : Profile), norm4 ((m+1 : ℕ) : ℝ) q ^ 2 ≤
    momentQ (m+1) q + 4*((m+1 : ℕ) : ℝ)*norm4 (m : ℝ) q ^ 2 := by
  intro m q
  let A := 4*((m+1 : ℕ) : ℝ)
  have hx := (momentQ_hasSum (m+1) q).summable
  have hy := (nat_series m q).summable.mul_left A
  rw [← (nat_series (m+1) q).tsum_eq, ← (nat_series m q).tsum_eq, momentQ]
  change _ ≤ _ + A * _
  rw [← tsum_mul_left, ← hx.tsum_add hy]
  apply (nat_series (m+1) q).summable.tsum_le_tsum _ (hx.add hy)
  intro j
  have hw := mul_le_mul_of_nonneg_right (weight_successor m (frequency j^2) (sq_nonneg _)) (sq_nonneg ‖q.coeff j‖)
  simpa only [Pi.add_apply, A, pow_mul, add_mul, mul_assoc, add_comm (frequency j ^ 2) 4] using hw

end KdV.Stage5
