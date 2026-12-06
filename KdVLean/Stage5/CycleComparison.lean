import KdVLean.Stage5.BoundedCycle
import KdVLean.Stage5.Admissibility

/-! The exact periodic comparison between the sandwich trace and the scaled local cycle. -/

noncomputable section
open MeasureTheory KdV.OperatorIdeals
namespace KdV.Stage5

private lemma abs_mass (q : Profile) :
    (∫ z, (absWeight q.toContinuousMap) z ^ 2 ∂AddCircle.haarAddCircle) = ‖toSobolev 0 q‖ ^ 2 := by
  simp only [absWeight, ContinuousMap.coe_mk, sq_abs]
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, ← mass_eq_norm_zero_sq]
  simpa [momentQ, Profile.pullback] using (fourierCoeff_parseval q).tsum_eq.symm

private theorem half_norm (κ : ℝ) (hκ : 2 ≤ κ) (q : Profile) :
    ‖continuousSandwich (κ / 2) (by linarith) (absWeight q.toContinuousMap)‖ ≤
      Real.sqrt 10 * ‖toSobolev 0 q‖ / κ ^ (3 / 2 : ℝ) := by
  have hk : 0 < κ := by linarith
  have hd : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk _
  have hd2 : (κ ^ (3 / 2 : ℝ)) ^ 2 = κ ^ 3 := by
    rw [← Real.rpow_mul_natCast hk.le]
    norm_num
  have h := continuousSandwich_l2 (κ / 2) (by linarith) (absWeight q.toContinuousMap)
  rw [abs_mass] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, hd2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  exact h.trans_eq (by field_simp; ring)

theorem trace_cycle_comparison : ∀ (κ : ℝ) (hκ : 2 ≤ κ) (q : Profile) (n : ℕ),
    ‖powerTrace κ (by linarith) n (toSobolev (-1) q) -
      (((∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * periodicF q.toContinuousMap y κ⁻¹) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) : ℝ) : ℂ)‖ ≤
      Real.exp (-(κ / 2)) *
        (Real.sqrt 10 * ‖toSobolev 0 q‖ / (2 * κ ^ (3 / 2 : ℝ))) ^ (n + 2) := by
  intro κ hκ q n
  have hk : 0 < κ := by linarith
  have hk' : 0 < κ / 2 := by positivity
  let w := q.toContinuousMap
  let v := absWeight w
  let b := fourierBasis (T := (1 : ℝ))
  let A := continuousSandwich (κ / 2) hk' v
  let D := Real.sqrt 10 * ‖toSobolev 0 q‖ / κ ^ (3 / 2 : ℝ)
  have ht : powerTrace κ hk n (toSobolev (-1) q) = (cycleIntegral κ w w n : ℂ) := by
    rw [trace_cycle_images, (cycleIntegral_images κ hk _ n).tsum_eq]
  have htr := continuousSandwich_trace (κ / 2) hk' v n
  have hnorm := norm_trace_tcPow_le b A n
  have hc : cycleIntegral (κ / 2) v v n ≤ D ^ (n + 2) := by
    calc
      _ ≤ ‖(cycleIntegral (κ / 2) v v n : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ ‖A‖ ^ 2 * ‖toOperator b A‖ ^ n := by rw [← htr]; exact hnorm
      _ ≤ ‖A‖ ^ 2 * ‖A‖ ^ n := by gcongr; exact norm_toOperator_le b A
      _ = ‖A‖ ^ (n + 2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (half_norm κ hκ q) _
  rw [ht, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply (winding_cycle_error κ hk w n).trans
  calc
    _ ≤ (2 : ℝ)⁻¹ ^ (n + 2) * Real.exp (-(κ / 2)) * D ^ (n + 2) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [mul_right_comm, ← mul_pow, mul_comm _ (Real.exp _)]
      congr 2
      dsimp [D]
      ring

end KdV.Stage5
