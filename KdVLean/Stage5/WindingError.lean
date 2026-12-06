import KdVLean.Stage5.ScaledCycle

/-! The half-parameter estimate for the nonzero-winding image sector. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- The absolute vertex weight, which is continuous for any continuous real weight. -/
def absWeight (w : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) :=
  ⟨fun z => |w z|, w.continuous.abs⟩

private theorem abs_image (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) {ℓ : ℕ}
    (m : Fin ℓ → ℤ) (x : Fin ℓ → ℝ) : |cycleImage κ w m x| = cycleImage κ (absWeight w) m x := by
  simp only [cycleImage, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * κ)⁻¹ ^ ℓ),
    abs_of_nonneg (Real.exp_pos _).le, Finset.abs_prod]
  rfl

theorem nonzero_image_half : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (ℓ : ℕ) (m : Fin ℓ → ℤ),
    netWinding m ≠ 0 → ∀ x : Fin ℓ → ℝ, |cycleImage κ w m x| ≤
      (2 : ℝ)⁻¹ ^ ℓ * Real.exp (-(κ / 2)) * cycleImage (κ / 2) (absWeight w) m x := by
  intro κ hκ w ℓ m hm x
  have hlen := (winding_length_lower ℓ x m).2 hm
  have he : Real.exp (-κ * imageLength x m) ≤
      Real.exp (-(κ / 2)) * Real.exp (-(κ / 2) * imageLength x m) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hlen)]
  let p := ∏ i, (absWeight w) (x i : UnitAddCircle)
  have hp : 0 ≤ p := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hfactor : (2 * κ)⁻¹ ^ ℓ = (2 : ℝ)⁻¹ ^ ℓ * (2 * (κ / 2))⁻¹ ^ ℓ := by
    rw [show 2 * (κ / 2) = κ by ring, mul_inv, mul_pow]
  rw [abs_image κ hκ]
  change (2 * κ)⁻¹ ^ ℓ * p * _ ≤ _ * ((2 * (κ / 2))⁻¹ ^ ℓ * p * _)
  calc
    _ ≤ (2 * κ)⁻¹ ^ ℓ * p * (Real.exp (-(κ / 2)) * Real.exp (-(κ / 2) * imageLength x m)) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) hp)
    _ = _ := by rw [hfactor]; ring

theorem winding_cycle_error : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (n : ℕ),
    |cycleIntegral κ w w n -
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * periodicF w y κ⁻¹) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3))| ≤
      (2 : ℝ)⁻¹ ^ (n + 2) * Real.exp (-(κ / 2)) *
        cycleIntegral (κ / 2) (absWeight w) (absWeight w) n := by
  classical
  intro κ hκ w n
  let X := Fin (n + 2) → ℤ
  let s : Set X := {m | netWinding m = 0}
  let a := fun m : X => ∫ x, cycleImage κ w m x ∂periodCell (n + 2)
  let b := fun m : X => ∫ x, cycleImage (κ / 2) (absWeight w) m x ∂periodCell (n + 2)
  let C := (2 : ℝ)⁻¹ ^ (n + 2) * Real.exp (-(κ / 2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha := cycleIntegral_images κ hκ w n
  have hb := cycleIntegral_images (κ / 2) (half_pos hκ) (absWeight w) n
  have hA : Summable a := ha.summable
  have hB : Summable b := hb.summable
  have hn (m : X) : 0 ≤ b m := integral_nonneg fun x => (abs_image _ (half_pos hκ) w m x) ▸ abs_nonneg _
  have heq : cycleIntegral κ w w n -
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * periodicF w y κ⁻¹) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) = ∑' m : ↥(sᶜ), a m.val := by
    rw [← (zeroWinding_cycle_integral κ hκ w n).2, ← ha.tsum_eq]
    exact sub_eq_iff_eq_add.mpr ((hA.tsum_subtype_add_tsum_subtype_compl s).symm.trans (add_comm _ _))
  have hpoint (m : ↥(sᶜ)) : |a m.val| ≤ C * b m.val := by
    have h1 := (cycle_images_absolute κ hκ w (n + 2)).1 m.val
    have h2 := (cycle_images_absolute (κ / 2) (half_pos hκ) (absWeight w) (n + 2)).1 m.val
    calc
      _ ≤ ∫ x, |cycleImage κ w m.val x| ∂periodCell (n + 2) := by
        simpa only [a, Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := periodCell (n + 2)) (cycleImage κ w m.val)
      _ ≤ ∫ x, C * cycleImage (κ / 2) (absWeight w) m.val x ∂periodCell (n + 2) :=
        integral_mono h1.abs (h2.const_mul C) (nonzero_image_half κ hκ w _ m.val m.property)
      _ = _ := integral_const_mul _ _
  rw [heq, ← hb.tsum_eq]
  change |∑' m : ↥(sᶜ), a m.val| ≤ C * ∑' m, b m
  have hsa := (hA.subtype (· ∈ sᶜ)).norm
  calc
    _ ≤ ∑' m : ↥(sᶜ), |a m.val| := norm_tsum_le_tsum_norm hsa
    _ ≤ ∑' m : ↥(sᶜ), C * b m.val := hsa.tsum_le_tsum hpoint ((hB.subtype _).mul_left C)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← hB.tsum_subtype_add_tsum_subtype_compl s]
      exact le_add_of_nonneg_left (tsum_nonneg fun m => hn m.val)

end KdV.Stage5
