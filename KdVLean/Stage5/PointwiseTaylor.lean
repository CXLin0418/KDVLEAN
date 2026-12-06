import KdVLean.Stage5.LocalCoefficients

/-! The fixed-profile Taylor formula before integration of the displacement variables. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

/-- The integral remainder of order 2J+1 on one displacement ray. -/
def cycleTaylorR {d : ℕ} (y : Fin d → ℝ) (q : Profile) (κ : ℝ) (J : ℕ) : ℝ :=
  κ⁻¹ ^ (2 * J + 2) / ((2 * J + 1).factorial : ℝ) *
    ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (2 * J + 1) * iteratedDeriv (2 * J + 2) (periodicF q.toContinuousMap y) (θ / κ)

/-- The largest supremum norm of the periodic spatial derivatives through order k. -/
def cycleDerivativeBound (q : Profile) (k : ℕ) : ℝ :=
  (range (k + 1)).sup' nonempty_range_add_one fun j => ‖(q.spatialDeriv j).toContinuousMap‖

private lemma derivative_le (q : Profile) (k j : ℕ) (hj : j ≤ k) :
    ‖(q.spatialDeriv j).toContinuousMap‖ ≤ cycleDerivativeBound q k :=
  Finset.le_sup' (f := fun i => ‖(q.spatialDeriv i).toContinuousMap‖) (mem_range.mpr (by omega))

theorem fixed_cycle_derivative_bound : ∀ (d : ℕ) (q : Profile) (y : Fin d → ℝ) (h : ℝ) (k : ℕ),
    |iteratedDeriv k (periodicF q.toContinuousMap y) h| ≤
      ‖q.toContinuousMap‖ * (cycleDerivativeBound q k) ^ d * (∑ i, |y i|) ^ k := by
  intro d q y h k
  classical
  let B := cycleDerivativeBound q k
  let D := ‖q.toContinuousMap‖ * B ^ d
  let w := fun a : Fin d → ℕ => (Nat.multinomial univ a : ℝ) * ∏ i, |y i|^a i
  have hw (a) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
  have hsum : (∑ a ∈ piAntidiag univ k, w a) = (∑ i, |y i|)^k :=
    (sum_pow_eq_sum_piAntidiag univ (fun i => |y i|) k).symm
  have hterm (a : Fin d → ℕ) (ha : a ∈ piAntidiag univ k) : |shiftedSpatialTerm y q h a| ≤ D := by
    have horder (i : Fin d) : a i ≤ k := (single_le_sum (fun j _ => Nat.zero_le (a j))
      (mem_univ i)).trans_eq (mem_piAntidiag.mp ha).1
    have hp (x : ℝ) : ‖q.pullback x * ∏ i, iteratedDeriv (a i) q.pullback (x + h * y i)‖ ≤ D := by
      rw [norm_mul, norm_prod]
      apply mul_le_mul (q.toContinuousMap.norm_coe_le_norm (x : UnitAddCircle)) _
        (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
      rw [show B ^ d = ∏ _ : Fin d, B by simp]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
      exact ((q.spatialDeriv (a i)).toContinuousMap.norm_coe_le_norm
        ((x + h * y i : ℝ) : UnitAddCircle)).trans (derivative_le q k (a i) (horder i))
    have he := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1)
      (by simp) (fun x _ => hp x)
    simpa only [Real.volume_real_Ico_of_le zero_le_one, sub_zero, mul_one, Real.norm_eq_abs,
      shiftedSpatialTerm] using he
  rw [cycle_spatial_derivative,shiftedTaylorSum]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ piAntidiag univ k, w a * D := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.abs_prod]
      simp_rw [abs_pow]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (hw a)
    _ = _ := by rw [← sum_mul,hsum]; exact mul_comm _ _

theorem cycle_taylor_pointwise : ∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile) (κ : ℝ) (J : ℕ),
    periodicF q.toContinuousMap y κ⁻¹ =
      (∑ j ∈ range (2 * J + 2), iteratedDeriv j (periodicF q.toContinuousMap y) 0 /
        ((j.factorial : ℝ) * κ ^ j)) + cycleTaylorR y q κ J := by
  intro d y q κ J
  exact stage4_scalar_taylor_integral (periodicF q.toContinuousMap y) (cycle_smooth d y q) κ (2 * J + 1)

private theorem unit_taylor_weight (m : ℕ) :
    (∫ θ in (0:ℝ)..1, (1-θ)^m) = ((m:ℝ)+1)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m) 1]
  simp [integral_pow, one_div]

theorem cycle_pointwise_error : ∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile) (κ : ℝ), 0 < κ → ∀ J : ℕ,
    |cycleTaylorR y q κ J| ≤ ‖q.toContinuousMap‖ * (cycleDerivativeBound q (2 * J + 2)) ^ d *
      (∑ i, |y i|) ^ (2 * J + 2) / (((2 * J + 2).factorial : ℝ) * κ ^ (2 * J + 2)) := by
  intro d y q κ hκ J
  let m := 2*J+1
  let D := ‖q.toContinuousMap‖*(cycleDerivativeBound q (m+1))^d*(∑ i, |y i|)^(m+1)
  let g := fun θ : ℝ => (1-θ)^m * iteratedDeriv (m+1) (periodicF q.toContinuousMap y) (θ/κ)
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
    (((contDiff_infty.mp (cycle_smooth d y q) (m+1)).continuous_iteratedDeriv' (m+1)).comp
      (continuous_id.div_const κ))
  have hw : Continuous (fun θ : ℝ => (1-θ)^m*D) := by fun_prop
  have hab : |∫ θ in (0:ℝ)..1, g θ| ≤ (m+1:ℝ)⁻¹ * D := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..1, |g θ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, (1-θ)^m*D := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable ..) (hw.intervalIntegrable ..)
        intro θ hθ
        rw [show |g θ| = (1-θ)^m * |iteratedDeriv (m+1) (periodicF q.toContinuousMap y) (θ/κ)| by
          dsimp only [g]; rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ.2) _)]]
        exact mul_le_mul_of_nonneg_left (fixed_cycle_derivative_bound d q y (θ/κ) (m+1))
          (pow_nonneg (sub_nonneg.mpr hθ.2) _)
      _ = _ := by rw [intervalIntegral.integral_mul_const,unit_taylor_weight]
  change |κ⁻¹^(m+1)/(m.factorial:ℝ)*(∫ θ in (0:ℝ)..1,g θ)| ≤ D / _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))).trans_eq
  change _ = D/(((m+1).factorial:ℝ)*κ^(m+1))
  have factorial_scale (j : ℕ) (X : ℝ) : κ⁻¹^(j+1)/(j.factorial:ℝ)*(((j:ℝ)+1)⁻¹*X) =
      X / (((j+1).factorial:ℝ)*κ^(j+1)) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  exact factorial_scale m D

end KdV.Stage5
