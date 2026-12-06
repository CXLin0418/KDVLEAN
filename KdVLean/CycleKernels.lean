import KdVLean.FreeKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Finite source cycle integrands

Each coordinate has one profile factor and one outgoing free Green kernel.
The cyclic successor is explicit, including the last-to-first edge. Absolute
integrability and the source L¹ bound precede changes of integration variables.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace KdV

/-- The finite cycle with possibly different real Schwartz profiles at its vertices. -/
def cycleKernel (κ : ℝ) {ℓ : ℕ} (p : Fin ℓ → 𝓢(ℝ, ℝ)) (x : Fin ℓ → ℝ) : ℝ :=
  ∏ i, freeKernel κ (x i - x (finRotate ℓ i)) * p i (x i)

/-- The cycle integrand is continuous even when adjacent coordinates coincide. -/
theorem continuous_cycleKernel (κ : ℝ) {ℓ : ℕ} (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    Continuous (cycleKernel κ p) := by
  exact continuous_finsetProd _ (fun i _ =>
    ((continuous_freeKernel κ).comp
      ((continuous_apply i).sub (continuous_apply (finRotate ℓ i)))).mul
      ((p i).continuous.comp (continuous_apply i)))

/-- The kernel factors have the exact source supremum bound at every coordinate. -/
theorem norm_cycleKernel_le (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) (x : Fin ℓ → ℝ) :
    ‖cycleKernel κ p x‖ ≤ (2 * κ)⁻¹ ^ ℓ * ∏ i, ‖p i (x i)‖ := by
  have hb (i : Fin ℓ) : ‖freeKernel κ (x i - x (finRotate ℓ i))‖ ≤ (2 * κ)⁻¹ := by
    simpa [Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ _)] using
      freeKernel_le κ hκ (x i - x (finRotate ℓ i))
  simpa [cycleKernel, norm_prod, norm_mul, Finset.prod_mul_distrib] using
    Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (norm_nonneg (freeKernel κ (x i - x (finRotate ℓ i))))
        (norm_nonneg (p i (x i))))
      (fun i _ => mul_le_mul_of_nonneg_right (hb i) (norm_nonneg (p i (x i))))

/-- The source cycle is absolutely integrable on its finite-dimensional Lebesgue space. -/
theorem integrable_cycleKernel (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) : Integrable (cycleKernel κ p) := by
  exact ((Integrable.fintype_prod (fun i => (p i).integrable.norm)).const_mul
    ((2 * κ)⁻¹ ^ ℓ)).mono' (continuous_cycleKernel κ p).aestronglyMeasurable
    (Eventually.of_forall (norm_cycleKernel_le κ hκ p))

/-- The integral of the absolute cycle is bounded by the product of the source L¹ norms. -/
theorem integral_norm_cycleKernel_le (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    (∫ x, ‖cycleKernel κ p x‖) ≤ (2 * κ)⁻¹ ^ ℓ * ∏ i, ∫ y, ‖p i y‖ := by
  have hi := integral_mono (integrable_cycleKernel κ hκ p).norm
    ((Integrable.fintype_prod (fun i => (p i).integrable.norm)).const_mul ((2 * κ)⁻¹ ^ ℓ))
    (norm_cycleKernel_le κ hκ p)
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun i y => ‖p i y‖)] at hi
  exact hi

/-- Simultaneously rotating coordinates and profiles preserves the finite cycle. -/
theorem cycleKernel_rotate (κ : ℝ) {ℓ : ℕ} (p : Fin ℓ → 𝓢(ℝ, ℝ))
    (x : Fin ℓ → ℝ) :
    cycleKernel κ (fun i => p (finRotate ℓ i)) (fun i => x (finRotate ℓ i)) =
      cycleKernel κ p x := by
  exact Equiv.prod_comp (finRotate ℓ)
    (fun i => freeKernel κ (x i - x (finRotate ℓ i)) * p i (x i))

/-- Cyclically relabeling the profile factors preserves the Lebesgue cycle integral. -/
theorem integral_cycleKernel_rotate (κ : ℝ) {ℓ : ℕ} (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    (∫ x, cycleKernel κ (fun i => p (finRotate ℓ i)) x) = ∫ x, cycleKernel κ p x := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin ℓ => ℝ)
    (finRotate ℓ).symm).integral_comp' (cycleKernel κ (fun i => p (finRotate ℓ i)))
  have he (x : Fin ℓ → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin ℓ => ℝ) (finRotate ℓ).symm x =
        fun i => x (finRotate ℓ i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp_rw [he, cycleKernel_rotate] at hm
  exact hm.symm

/-- Degree `n+2` has `n+1` q factors followed by the single h factor. -/
def mixedCycleKernel (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) : (Fin (n + 2) → ℝ) → ℝ :=
  cycleKernel κ (Fin.snoc (fun _ : Fin (n + 1) => q) h)

/-- Expanded agreement with the manuscript's ordering and exact profile-factor count. -/
theorem mixedCycleKernel_eq (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    mixedCycleKernel κ q h n x =
      (∏ i, freeKernel κ (x i - x (finRotate (n + 2) i))) *
      (∏ i : Fin (n + 1), q (x i.castSucc)) * h (x (Fin.last (n + 1))) := by
  simp [mixedCycleKernel, cycleKernel, Finset.prod_mul_distrib, Fin.prod_univ_castSucc, mul_assoc]

/-- Absolute integrability of the actual mixed source cycle at every required degree. -/
theorem integrable_mixedCycleKernel (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (mixedCycleKernel κ q h n) := by
  exact integrable_cycleKernel κ hκ _

/-- The exact manuscript L¹ majorant for the mixed cycle. -/
theorem integral_norm_mixedCycleKernel_le (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x, ‖mixedCycleKernel κ q h n x‖) ≤
      (2 * κ)⁻¹ ^ (n + 2) * (∫ y, ‖q y‖) ^ (n + 1) * ∫ y, ‖h y‖ := by
  simpa [mixedCycleKernel, Fin.prod_univ_castSucc, mul_assoc] using
    integral_norm_cycleKernel_le κ hκ (Fin.snoc (fun _ : Fin (n + 1) => q) h)

/-- At degree two the finite-coordinate cycle has the established paired-kernel integrand. -/
theorem mixedCycleKernel_zero (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (x : Fin 2 → ℝ) :
    mixedCycleKernel κ q h 0 x =
      freeKernel κ (x 0 - x 1) * freeKernel κ (x 1 - x 0) * q (x 0) * h (x 1) := by
  simp [mixedCycleKernel_eq, Fin.prod_univ_two, mul_assoc, mul_comm, mul_left_comm]

end KdV
