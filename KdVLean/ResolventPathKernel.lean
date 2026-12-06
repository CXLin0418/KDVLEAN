import KdVLean.CycleKernels
import KdVLean.ResolventProfileKernel
import KdVLean.OperatorIdeals.KernelComposition

/-!
# Finite path integrals for powers of the profile resolvent

There are n internal coordinates between the fixed endpoints x and y.
The n+1 Green factors have q at their input vertices, matching (R0 q)^(n+1).
The finite-product majorant justifies each Fubini recurrence.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- The finite path product, with one q factor at each input vertex. -/
def pathWeight (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) (x y : ℝ) (v : Fin n → ℝ) : ℝ :=
  let w : Fin (n + 1) → ℝ := Fin.snoc v y
  let w' : Fin (n + 2) → ℝ := Fin.cons x w
  ∏ i : Fin (n + 1), freeKernel κ (w' i.castSucc - w i) * q (w i)

/-- With no internal vertex, the path is the actual one-step resolvent kernel. -/
theorem pathWeight_zero (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (x y : ℝ) (v : Fin 0 → ℝ) :
    pathWeight κ q 0 x y v = freeKernel κ (x - y) * q y := by
  simp [pathWeight, Fin.snoc_zero]

/-- Peeling the first internal vertex gives the source kernel-composition order. -/
theorem pathWeight_succ (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) (x y z : ℝ)
    (v : Fin n → ℝ) :
    pathWeight κ q (n + 1) x y (Fin.cons z v) =
      freeKernel κ (x - z) * q z * pathWeight κ q n z y v := by
  simp [pathWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons, mul_assoc]

/-- For fixed endpoints, the finite path integrand is continuous in all internal vertices. -/
theorem continuous_pathWeight (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) (x y : ℝ) :
    Continuous (pathWeight κ q n x y) := by
  have hw : Continuous (fun v : Fin n → ℝ => (Fin.snoc v y : Fin (n + 1) → ℝ)) :=
    Continuous.finSnoc (A := fun _ : Fin (n + 1) => ℝ) continuous_id continuous_const
  have hw' : Continuous (fun v : Fin n → ℝ =>
      (Fin.cons x (Fin.snoc v y) : Fin (n + 2) → ℝ)) :=
    Continuous.finCons (A := fun _ : Fin (n + 2) => ℝ) continuous_const hw
  exact continuous_finsetProd _ (fun i _ =>
    ((continuous_freeKernel κ).comp (((continuous_apply i.castSucc).comp hw').sub ((continuous_apply i).comp hw))).mul
      (q.continuous.comp ((continuous_apply i).comp hw)))

/-- The finite path has an integrable product majorant in its internal coordinates. -/
theorem norm_pathWeight_le (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x y : ℝ) (v : Fin n → ℝ) :
    ‖pathWeight κ q n x y v‖ ≤
      (2 * κ)⁻¹ ^ (n + 1) * (∏ i, ‖q (v i)‖) * ‖q y‖ := by
  have hb (a : ℝ) : ‖freeKernel κ a‖ ≤ (2 * κ)⁻¹ := by
    simpa [Real.norm_eq_abs, abs_of_pos (freeKernel_pos κ hκ a)] using freeKernel_le κ hκ a
  have hp : ‖pathWeight κ q n x y v‖ ≤ (2 * κ)⁻¹ ^ (n + 1) *
      ∏ i : Fin (n + 1), ‖q ((Fin.snoc v y : Fin (n + 1) → ℝ) i)‖ := by
    simpa [pathWeight, norm_prod, norm_mul, Finset.prod_mul_distrib] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => mul_nonneg
          (norm_nonneg (freeKernel κ
            ((Fin.cons x (Fin.snoc v y) : Fin (n + 2) → ℝ) i.castSucc -
              (Fin.snoc v y : Fin (n + 1) → ℝ) i)))
          (norm_nonneg (q ((Fin.snoc v y : Fin (n + 1) → ℝ) i))))
        (fun i _ => mul_le_mul_of_nonneg_right (hb _) (norm_nonneg (q ((Fin.snoc v y : Fin (n + 1) → ℝ) i))))
  simpa [Fin.prod_univ_castSucc, mul_assoc] using hp

/-- Every fixed-endpoint path product is absolutely integrable in its internal vertices. -/
theorem integrable_pathWeight (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x y : ℝ) : Integrable (pathWeight κ q n x y) := by
  exact (((Integrable.fintype_prod (fun _ : Fin n => q.integrable.norm)).const_mul
    ((2 * κ)⁻¹ ^ (n + 1))).mul_const ‖q y‖).mono'
    (continuous_pathWeight κ q n x y).aestronglyMeasurable
    (Eventually.of_forall (norm_pathWeight_le κ hκ q n x y))

/-- Fubini after separating any one coordinate of finite-dimensional Lebesgue space. -/
theorem integral_fin_insertNth_real (n : ℕ) (i : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Integrable f) :
    (∫ v, f v) = ∫ a : ℝ, ∫ v : Fin n → ℝ, f (i.insertNth a v) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using hm.integrable_comp_of_integrable hf
  rw [← hm.integral_comp' f]
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Measure.volume_eq_prod] using integral_prod (fun z : ℝ × (Fin n → ℝ) =>
      f (i.insertNth z.1 z.2)) hi

/-- The path integral obeys the actual first-vertex composition recurrence. -/
theorem integral_pathWeight_succ (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x y : ℝ) :
    (∫ v : Fin (n + 1) → ℝ, pathWeight κ q (n + 1) x y v) =
      ∫ z : ℝ, freeKernel κ (x - z) * q z * ∫ v : Fin n → ℝ, pathWeight κ q n z y v := by
  simpa [pathWeight_succ, integral_const_mul] using
    integral_fin_insertNth_real n 0 (pathWeight κ q (n + 1) x y)
      (integrable_pathWeight κ hκ q (n + 1) x y)

/-- The actual repeated integral composition, always a positive kernel power. -/
def resolventPowerKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) : ℕ → (ℝ × ℝ → ℂ)
  | 0 => resolventProfileKernel κ q
  | n + 1 => kernelComp volume (resolventProfileKernel κ q) (resolventPowerKernel κ q n)

/-- The finite path integral agrees pointwise with the repeated composed kernel. -/
theorem resolventPowerKernel_eq_path_integral (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) (x y : ℝ) :
    resolventPowerKernel κ q n (x, y) = (∫ v : Fin n → ℝ, pathWeight κ q n x y v : ℝ) := by
  induction n generalizing x y with
  | zero =>
      rw [Measure.volume_pi_eq_dirac]
      simp [resolventPowerKernel, resolventProfileKernel, pathWeight_zero]
  | succ n ih =>
      rw [resolventPowerKernel, kernelComp, integral_pathWeight_succ κ hκ]
      simp [resolventProfileKernel, ih, ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Strong measurability survives every positive kernel power. -/
theorem stronglyMeasurable_resolventPowerKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    StronglyMeasurable (resolventPowerKernel κ q n) := by
  exact Nat.rec (continuous_resolventProfileKernel κ q).stronglyMeasurable
    (fun _ ih => stronglyMeasurable_kernelComp
      (continuous_resolventProfileKernel κ q).stronglyMeasurable ih) n

/-- Every positive composed kernel is square-integrable on the spatial product measure. -/
theorem resolventPowerKernel_memLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    MemLp (resolventPowerKernel κ q n) 2 (volume.prod volume) := by
  exact Nat.rec (resolventProfileKernel_memLp κ hκ q)
    (fun n ih => kernelComp_memLp (continuous_resolventProfileKernel κ q).stronglyMeasurable
      (stronglyMeasurable_resolventPowerKernel κ q n) (resolventProfileKernel_memLp κ hκ q) ih) n

/-- The positive composed kernel represents exactly the corresponding bounded resolvent power. -/
theorem kernelOperator_resolventPowerKernel (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    kernelOperator (resolventPowerKernel_memLp κ hκ q n) =
      (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify q)) ^ (n + 1) := by
  induction n with
  | zero =>
      simpa [resolventPowerKernel, ContinuousLinearMap.mul_def] using
        kernelOperator_resolventProfileKernel κ hκ q
  | succ n ih =>
      change kernelOperator (kernelComp_memLp
        (continuous_resolventProfileKernel κ q).stronglyMeasurable
        (stronglyMeasurable_resolventPowerKernel κ q n) (resolventProfileKernel_memLp κ hκ q)
        (resolventPowerKernel_memLp κ hκ q n)) = _
      rw [kernelOperator_kernelComp (continuous_resolventProfileKernel κ q).stronglyMeasurable
        (stronglyMeasurable_resolventPowerKernel κ q n) (resolventProfileKernel_memLp κ hκ q)
        (resolventPowerKernel_memLp κ hκ q n), kernelOperator_resolventProfileKernel κ hκ q, ih]
      exact (pow_succ' (R0 κ hκ * schwartzL2Multiplier (schwartzComplexify q)) (n + 1)).symm

/-- The mixed source trace is the legal paired-kernel trace of the positive power and R0h. -/
theorem ofReal_T_eq_power_kernel_integral (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (T κ hκ q (n + 2) h : ℂ) =
      ∫ z : ℝ × ℝ, resolventPowerKernel κ q n z * resolventProfileKernel κ h z.swap
        ∂volume.prod volume := by
  rw [← trace_kernel_product (resolventPowerKernel_memLp κ hκ q n)
    (resolventProfileKernel_memLp κ hκ h)]
  apply ofReal_T_eq_resolvent_trace_of_inclusion
  simp [HilbertSchmidt.inclusion_product, inclusion_hs_of_l2_kernel,
    kernelOperator_resolventPowerKernel κ hκ q n,
    kernelOperator_resolventProfileKernel κ hκ h, ContinuousLinearMap.mul_def]

end KdV
