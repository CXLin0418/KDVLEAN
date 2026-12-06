import KdVLean.CycleKernels
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrability and coordinate changes for differentiated cycles

Each Green factor may be replaced by its first spatial derivative. The
derivative is the actual totalized `deriv`, including the cusp; its uniform
bound follows from the checked Lipschitz estimate. Finite products of Schwartz
profiles provide the integrable majorants required by the cycle calculation.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace KdV

/-- The actual totalized derivative is bounded even at the cusp. -/
theorem norm_deriv_freeKernel_le_half (κ : ℝ) (hκ : 0 < κ) (x : ℝ) :
    ‖deriv (freeKernel κ) x‖ ≤ (1 / 2 : ℝ) := by
  simpa using norm_deriv_le_of_lipschitz (x₀ := x) (lipschitzWith_freeKernel κ hκ)

/-- The source derivative majorant also holds at zero for the totalized derivative. -/
theorem norm_deriv_freeKernel_le (κ : ℝ) (hκ : 0 < κ) (x : ℝ) :
    ‖deriv (freeKernel κ) x‖ ≤ κ * freeKernel κ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [freeKernel, hκ.ne', mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      norm_deriv_freeKernel_le_half κ hκ 0
  · exact (abs_deriv_freeKernel κ hκ x hx).le

/-- One source cycle edge, optionally differentiated once in its scalar argument. -/
def cycleEdge (κ : ℝ) (differentiated : Bool) : ℝ → ℝ :=
  if differentiated then deriv (freeKernel κ) else freeKernel κ

/-- Both choices of a cycle edge are measurable, including at the derivative cusp. -/
theorem measurable_cycleEdge (κ : ℝ) (differentiated : Bool) :
    Measurable (cycleEdge κ differentiated) := by
  exact Bool.rec (continuous_freeKernel κ).measurable (measurable_deriv (freeKernel κ))
    differentiated

/-- Each edge has a uniform bound, with the differentiated and undifferentiated constants explicit. -/
theorem norm_cycleEdge_le (κ : ℝ) (hκ : 0 < κ) (differentiated : Bool) (x : ℝ) :
    ‖cycleEdge κ differentiated x‖ ≤
      if differentiated then (1 / 2 : ℝ) else (2 * κ)⁻¹ := by
  cases differentiated
  · simpa [cycleEdge, Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ x)] using
      freeKernel_le κ hκ x
  · exact norm_deriv_freeKernel_le_half κ hκ x

/-- A finite source cycle with a specified set of first-differentiated edges. -/
def differentiatedCycleKernel (κ : ℝ) {ℓ : ℕ} (d : Fin ℓ → Bool)
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) (x : Fin ℓ → ℝ) : ℝ :=
  ∏ i, cycleEdge κ (d i) (x i - x (finRotate ℓ i)) * p i (x i)

/-- Undifferentiated edges recover the existing source cycle exactly. -/
theorem differentiatedCycleKernel_false (κ : ℝ) {ℓ : ℕ}
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    differentiatedCycleKernel κ (fun _ => false) p = cycleKernel κ p := by
  rfl

/-- Differentiated cycles are measurable as finite products of measurable edges and profiles. -/
theorem measurable_differentiatedCycleKernel (κ : ℝ) {ℓ : ℕ} (d : Fin ℓ → Bool)
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) : Measurable (differentiatedCycleKernel κ d p) := by
  exact Finset.measurable_fun_prod _ (fun i _ =>
    ((measurable_cycleEdge κ (d i)).comp
      ((measurable_pi_apply i).sub (measurable_pi_apply (finRotate ℓ i)))).mul
      ((p i).continuous.measurable.comp (measurable_pi_apply i)))

/-- An explicit product of Schwartz L1 factors majorizes every differentiated cycle. -/
theorem norm_differentiatedCycleKernel_le (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (d : Fin ℓ → Bool) (p : Fin ℓ → 𝓢(ℝ, ℝ)) (x : Fin ℓ → ℝ) :
    ‖differentiatedCycleKernel κ d p x‖ ≤
      (∏ i, if d i then (1 / 2 : ℝ) else (2 * κ)⁻¹) * ∏ i, ‖p i (x i)‖ := by
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (norm_nonneg (cycleEdge κ (d i) (x i - x (finRotate ℓ i))))
        (norm_nonneg (p i (x i))))
      (fun i _ => mul_le_mul_of_nonneg_right (norm_cycleEdge_le κ hκ (d i) _)
        (norm_nonneg (p i (x i))))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
  simpa [differentiatedCycleKernel, norm_prod, norm_mul, Finset.prod_mul_distrib] using hp

/-- K04: all finite cycles of the specified differentiated Green factors are absolutely integrable. -/
theorem cycle_integrable (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (d : Fin ℓ → Bool) (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    Integrable (differentiatedCycleKernel κ d p) := by
  exact ((Integrable.fintype_prod (fun i => (p i).integrable.norm)).const_mul
    (∏ i, if d i then (1 / 2 : ℝ) else (2 * κ)⁻¹)).mono'
      (measurable_differentiatedCycleKernel κ d p).aestronglyMeasurable
      (Eventually.of_forall (norm_differentiatedCycleKernel_le κ hκ d p))

/-- The absolute differentiated-cycle integral has the corresponding product L1 bound. -/
theorem integral_norm_differentiatedCycleKernel_le (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (d : Fin ℓ → Bool) (p : Fin ℓ → 𝓢(ℝ, ℝ)) :
    (∫ x, ‖differentiatedCycleKernel κ d p x‖) ≤
      (∏ i, if d i then (1 / 2 : ℝ) else (2 * κ)⁻¹) * ∏ i, ∫ y, ‖p i y‖ := by
  have hi := integral_mono (cycle_integrable κ hκ d p).norm
    ((Integrable.fintype_prod (fun i => (p i).integrable.norm)).const_mul
      (∏ i, if d i then (1 / 2 : ℝ) else (2 * κ)⁻¹))
    (norm_differentiatedCycleKernel_le κ hκ d p)
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun i y => ‖p i y‖)] at hi
  exact hi

/-- K04: every finite-coordinate permutation preserves the cycle integral's Lebesgue measure. -/
theorem cycle_relabel {ℓ : ℕ} (f : (Fin ℓ → ℝ) → ℝ) (e : Equiv.Perm (Fin ℓ)) :
    (∫ x : Fin ℓ → ℝ, f (fun i => x (e i))) = ∫ x, f x := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin ℓ => ℝ) e.symm).integral_comp' f
  have he (x : Fin ℓ → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin ℓ => ℝ) e.symm x = fun i => x (e i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa [he] using hm

/-- Distinct coordinates of finite-dimensional Lebesgue space are almost everywhere unequal. -/
theorem coordinate_diagonal_ae_ne {ℓ : ℕ} (i j : Fin ℓ) (hij : i ≠ j) :
    ∀ᵐ x : Fin ℓ → ℝ, x i ≠ x j := by
  let L : (Fin ℓ → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i - LinearMap.proj j
  have hL : L ≠ 0 := by
    intro he
    simpa [L, hij, hij.symm] using
      congrArg (fun M : (Fin ℓ → ℝ) →ₗ[ℝ] ℝ => M (Pi.single i 1)) he
  have hz := Measure.addHaar_submodule (volume : Measure (Fin ℓ → ℝ)) L.ker
    (fun he => hL (LinearMap.ker_eq_top.mp he))
  change volume {x : Fin ℓ → ℝ | x i - x j = 0} = 0 at hz
  simpa [ae_iff, sub_eq_zero] using hz

/-- K04: the remaining n+2 vertices have distinct endpoint neighbors almost everywhere.
This corresponds to an original cycle of degree n+3, never the exceptional degree two. -/
theorem cycle_diagonal_ae_ne (n : ℕ) :
    ∀ᵐ x : Fin (n + 2) → ℝ, x (Fin.last (n + 1)) ≠ x 0 := by
  exact coordinate_diagonal_ae_ne (Fin.last (n + 1)) 0
    (Fin.ne_of_val_ne (by simp))

/-- Extra Schwartz factors at endpoints preserve integrability of differentiated cycles. -/
theorem cycle_integrable_mul_profile (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ}
    (d : Fin ℓ → Bool) (p : Fin ℓ → 𝓢(ℝ, ℝ)) (r : 𝓢(ℝ, ℝ)) (i : Fin ℓ) :
    Integrable (fun x : Fin ℓ → ℝ => differentiatedCycleKernel κ d p x * r (x i)) := by
  exact (cycle_integrable κ hκ d p).mul_bdd
    (r.continuous.comp (continuous_apply i)).aestronglyMeasurable
    (Eventually.of_forall (fun x => SchwartzMap.norm_le_seminorm ℝ r (x i)))

end KdV
