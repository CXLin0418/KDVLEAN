import KdVLean.Stage5.Profile
import KdVLean.FreeKernel
import Mathlib.Analysis.Fourier.PoissonSummation

/-! The periodic Green kernel obtained by summing translated copies of the line kernel. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- Complex form of the real exponential kernel used on the line. -/
def greenLine (κ : ℝ) : C(ℝ, ℂ) :=
  ⟨fun x => (freeKernel κ x : ℂ), Complex.continuous_ofReal.comp (continuous_freeKernel κ)⟩

/-- Descend the period-one sum of the integer translates of the free kernel to the circle. -/
def periodicGreen (κ : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨((greenLine κ).periodic_tsum_comp_add_zsmul 1).lift,
    continuous_coinduced_dom.mpr (map_continuous _)⟩

private theorem summable_images_exp (κ : ℝ) (hκ : 0 < κ) :
    Summable (fun j : ℤ => Real.exp (-κ * |(j : ℝ)|)) := by
  have hn := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hκ)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa [mul_comm] using hn, by simpa [mul_comm] using hn⟩

/-- On each compact set the series of sup norms of the image kernels converges. -/
theorem green_images_summable (κ : ℝ) : 0 < κ → ∀ K : TopologicalSpace.Compacts ℝ,
    Summable (fun j : ℤ => ‖((greenLine κ).comp (ContinuousMap.addRight (j : ℝ))).restrict K‖) := by
  intro hκ K
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  let C := (2 * κ)⁻¹ * Real.exp (κ * r)
  refine ((summable_images_exp κ hκ).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  apply (ContinuousMap.norm_le _ (mul_nonneg (by dsimp [C]; positivity) (Real.exp_pos _).le)).mpr
  rintro ⟨x, hx⟩
  have hxr : |x| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  have hj : |(j : ℝ)| ≤ |x + j| + r :=
    calc |(j : ℝ)| = |x + j + -x| := by ring_nf
         _ ≤ |x + j| + |-x| := abs_add_le _ _
         _ ≤ _ := by simpa only [abs_neg] using add_le_add_right hxr |x + j|
  change ‖(freeKernel κ (x + (j : ℝ)) : ℂ)‖ ≤ C * Real.exp (-κ * |(j : ℝ)|)
  rw [Complex.norm_real, Real.norm_of_nonneg (freeKernel_pos κ hκ _).le, freeKernel]
  have he := Real.exp_monotone (show -κ * |x + (j : ℝ)| ≤ κ * r + -κ * |(j : ℝ)| by
    nlinarith [mul_le_mul_of_nonneg_left hj hκ.le])
  simpa only [C, Real.exp_add, mul_assoc] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2 * κ)⁻¹)

/-- The circle kernel sums the actual translated free kernels at every representative. -/
theorem periodicGreen_hasSum (κ : ℝ) : 0 < κ → ∀ x : ℝ, HasSum (fun j : ℤ => (freeKernel κ (x + j) : ℂ))
    (periodicGreen κ (x : UnitAddCircle)) := by
  intro hκ x
  have h := ContinuousMap.hasSum_apply (ContinuousMap.summable_of_locally_summable_norm (green_images_summable κ hκ)).hasSum x
  simpa only [periodicGreen, ContinuousMap.coe_mk, Function.Periodic.lift_coe, zsmul_one,
    ContinuousMap.comp_apply, ContinuousMap.coe_addRight, greenLine] using h

/-- Unfolding the image sum gives precisely the free-resolvent Fourier multiplier. -/
theorem fourierCoeff_periodicGreen (κ : ℝ) : 0 < κ → ∀ j : ℤ, fourierCoeff (periodicGreen κ) j =
    (((frequency j ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) := by
  intro hκ j
  change fourierCoeff ((greenLine κ).periodic_tsum_comp_add_zsmul 1).lift j = _
  rw [Real.fourierCoeff_tsum_comp_add (green_images_summable κ hκ), Real.fourier_real_eq_integral_exp_smul]
  have hp (x : ℝ) : -2 * Real.pi * x * (j : ℝ) = -(x * frequency j) := by unfold frequency; ring
  simpa only [hp, smul_eq_mul, greenLine, ContinuousMap.coe_mk] using integral_freeKernel_phase κ hκ (frequency j)

/-- The two geometric half-series give the closed kernel on a full period, including both endpoints. -/
theorem periodicGreen_on_period (κ : ℝ) : 0 < κ → ∀ x ∈ Icc (0 : ℝ) 1,
    periodicGreen κ (x : UnitAddCircle) =
      (((Real.exp (-κ * x) + Real.exp (-κ * (1 - x))) / (2 * κ * (1 - Real.exp (-κ))) : ℝ) : ℂ) := by
  intro hκ x hx
  let A := (2 * κ)⁻¹ * Real.exp (-κ * x)
  let B := (2 * κ)⁻¹ * Real.exp (-κ * (1 - x))
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-κ)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
  have hpos (n : ℕ) : freeKernel κ (x + ((n : ℤ) : ℝ)) = A * Real.exp (-κ) ^ n := by
    push_cast
    rw [freeKernel, abs_of_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)),
      show -κ * (x + n) = -κ * x + (n : ℝ) * (-κ) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [A, mul_assoc]
  have hneg (n : ℕ) : freeKernel κ (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) = B * Real.exp (-κ) ^ n := by
    push_cast
    rw [freeKernel, abs_of_nonpos (by linarith [hx.2, Nat.cast_nonneg (α := ℝ) n]),
      show -κ * -(x + -((n : ℝ) + 1)) = -κ * (1 - x) + (n : ℝ) * (-κ) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [B, mul_assoc]
  have hreal : HasSum (fun j : ℤ => freeKernel κ (x + j))
      (A * (1 - Real.exp (-κ))⁻¹ + B * (1 - Real.exp (-κ))⁻¹) :=
    HasSum.of_nat_of_neg_add_one (by simpa only [hpos] using hg.mul_left A) (by simpa only [hneg] using hg.mul_left B)
  have hval := (periodicGreen_hasSum κ hκ x).unique (Complex.ofRealCLM.hasSum hreal)
  rw [hval]
  change ((A * (1 - Real.exp (-κ))⁻¹ + B * (1 - Real.exp (-κ))⁻¹ : ℝ) : ℂ) = _
  apply congrArg Complex.ofReal
  simp only [A, B, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem half_factors (κ : ℝ) (hκ : 0 < κ) :
    Real.cosh (κ / 2) / Real.sinh (κ / 2) = (1 + Real.exp (-κ)) / (1 - Real.exp (-κ)) ∧
    (8 * κ ^ 2 * Real.sinh (κ / 2) ^ 2)⁻¹ = Real.exp (-κ) / (2 * κ ^ 2 * (1 - Real.exp (-κ)) ^ 2) := by
  let t := Real.exp (-(κ / 2))
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfull : Real.exp (-κ) = t ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hhalf : Real.exp (κ / 2) = t⁻¹ := by simp [t, Real.exp_neg]
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [(sq_lt_sq₀ ht.le (by norm_num : (0 : ℝ) ≤ 1)).mpr ht1]
  rw [Real.cosh_eq, Real.sinh_eq, hhalf, hfull]
  change (t⁻¹ + t) / 2 / ((t⁻¹ - t) / 2) = (1 + t ^ 2) / (1 - t ^ 2) ∧
    (8 * κ ^ 2 * ((t⁻¹ - t) / 2) ^ 2)⁻¹ = t ^ 2 / (2 * κ ^ 2 * (1 - t ^ 2) ^ 2)
  constructor <;> field_simp [ht.ne', hκ.ne', ht2.ne']
  ring

/-- The cusp value includes the full contribution of the nonzero images. -/
theorem periodicGreen_zero (κ : ℝ) : 0 < κ → periodicGreen κ 0 =
    (((Real.cosh (κ / 2) / Real.sinh (κ / 2)) / (2 * κ) : ℝ) : ℂ) := by
  intro hκ
  have hz := periodicGreen_on_period κ hκ 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  rw [(half_factors κ hκ).1, div_div]
  simpa [mul_comm] using hz

private theorem square_algebra (κ A B t : ℝ) (hκ : 0 < κ) (ht : 0 < t) (ht1 : t < 1)
    (hab : A * B = t) :
    ((A + B) / (2 * κ * (1 - t))) ^ 2 =
      ((1 + t) / (1 - t) / κ) * ((A ^ 2 + B ^ 2) / (2 * (2 * κ) * (1 - t ^ 2))) +
      t / (2 * κ ^ 2 * (1 - t) ^ 2) := by
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
  field_simp [hκ.ne', (sub_pos.mpr ht1).ne', (by positivity : 0 < 1 + t).ne']
  rw [← hab]
  ring

/-- The quadratic kernel splits into the double-parameter kernel and a constant mean correction. -/
theorem periodicGreen_square (κ : ℝ) : 0 < κ → ∀ z : UnitAddCircle, periodicGreen κ z ^ 2 =
    (((Real.cosh (κ / 2) / Real.sinh (κ / 2)) / κ : ℝ) : ℂ) * periodicGreen (2 * κ) z +
    (((8 * κ ^ 2 * Real.sinh (κ / 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
  intro hκ z
  let x := (AddCircle.equivIco (1 : ℝ) 0 z).val
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(AddCircle.equivIco 1 0 z).property.1, by simpa only [zero_add] using (AddCircle.equivIco 1 0 z).property.2.le⟩
  have hxz : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  rw [← hxz, periodicGreen_on_period κ hκ x hx, periodicGreen_on_period (2 * κ) (by positivity) x hx,
    (half_factors κ hκ).1, (half_factors κ hκ).2]
  have hd (v : ℝ) : Real.exp (-(2 * κ) * v) = Real.exp (-κ * v) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd1 : Real.exp (-(2 * κ)) = Real.exp (-κ) ^ 2 := by simpa only [mul_one] using hd 1
  rw [hd, hd, hd1]
  have hab : Real.exp (-κ * x) * Real.exp (-κ * (1 - x)) = Real.exp (-κ) := by
    rw [← Real.exp_add]; congr 1; ring
  exact_mod_cast square_algebra κ _ _ _ hκ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)) hab

end KdV.Stage5
