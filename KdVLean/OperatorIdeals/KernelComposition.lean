import KdVLean.OperatorIdeals.KernelAdjoint

/-!
# Composition of square-integrable kernels

The composed kernel is the actual integral over the shared spatial coordinate.
Row/column Cauchy–Schwarz proves square integrability, and the integrable
three-factor product justifies the Fubini step identifying operator composition.
Strong measurability is explicit and holds for the continuous source kernels.
-/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace KdV.OperatorIdeals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Integral composition in the same order as bounded-operator composition. -/
def kernelComp (μ : Measure α) (K L : α × α → ℂ) (z : α × α) : ℂ :=
  ∫ y, K (z.1, y) * L (y, z.2) ∂μ

/-- Joint measurability is preserved by integrating out the shared coordinate. -/
theorem stronglyMeasurable_kernelComp {K L : α × α → ℂ}
    (hK : StronglyMeasurable K) (hL : StronglyMeasurable L) :
    StronglyMeasurable (kernelComp μ K L) := by
  exact ((hK.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
    (hL.comp_measurable (measurable_snd.prodMk measurable_fst.snd))).integral_prod_right'

/-- Almost every column of an L² kernel is square-integrable. -/
theorem kernel_columns_memLp {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ y ∂μ, MemLp (fun x => K (x, y)) 2 μ := by
  exact kernel_rows_memLp (hK.comp_measurePreserving Measure.measurePreserving_swap)

/-- Cauchy–Schwarz bounds the composed kernel by row and column energies. -/
theorem kernelComp_sq_le_ae {K L : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    ∀ᵐ z ∂μ.prod μ, ‖kernelComp μ K L z‖ ^ 2 ≤
      (∫ y, ‖K (z.1, y)‖ ^ 2 ∂μ) * (∫ y, ‖L (y, z.2)‖ ^ 2 ∂μ) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (kernel_rows_memLp hK),
    Measure.quasiMeasurePreserving_snd.ae (kernel_columns_memLp hL)] with z hx hy
  exact norm_integral_mul_sq_le hx hy

/-- Composition of strongly measurable L² kernels stays in the actual product L² space. -/
theorem kernelComp_memLp {K L : α × α → ℂ}
    (hmK : StronglyMeasurable K) (hmL : StronglyMeasurable L)
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    MemLp (kernelComp μ K L) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_kernelComp hmK hmL).aestronglyMeasurable).mpr
  exact (hK.norm.integrable_sq.integral_prod_left.mul_prod
    hL.norm.integrable_sq.integral_prod_right).mono_nonneg
    ((stronglyMeasurable_kernelComp hmK hmL).aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (kernelComp_sq_le_ae hK hL)

/-- Fubini identifies the composed action on every L² row of the first kernel. -/
theorem kernelApply_kernelComp {K L : α × α → ℂ} {f : α → ℂ} {x : α}
    (hx : MemLp (fun y => K (x, y)) 2 μ)
    (hL : MemLp L 2 (μ.prod μ)) (hf : MemLp f 2 μ) :
    kernelApply μ (kernelComp μ K L) f x =
      kernelApply μ K (kernelApply μ L f) x := by
  have hi : Integrable (fun z : α × α => K (x, z.1) * L z * f z.2)
      (μ.prod μ) := by
    simpa [Pi.mul_def, mul_assoc, mul_comm, mul_left_comm] using hL.integrable_mul (memLp_tensor hx hf)
  simpa [kernelApply, kernelComp, ← integral_const_mul, ← integral_mul_const, mul_assoc] using
    (integral_integral_swap (f := fun y z => K (x, y) * L (y, z) * f z) hi).symm

/-- The integral-composed kernel represents the actual composition of bounded L² operators. -/
theorem kernelOperator_kernelComp {K L : α × α → ℂ}
    (hmK : StronglyMeasurable K) (hmL : StronglyMeasurable L)
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    kernelOperator (kernelComp_memLp hmK hmL hK hL) =
      (kernelOperator hK).comp (kernelOperator hL) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (kernelComp_memLp hmK hmL hK hL) f,
    kernelLp_coeFn hK (kernelOperator hL f), kernel_rows_memLp hK] with x hc hk hx
  rw [ContinuousLinearMap.comp_apply, kernelOperator_apply, hc, kernelOperator_apply, hk, kernelOperator_apply,
    kernelApply_congr_input K (kernelLp_coeFn hL f) x]
  exact kernelApply_kernelComp hx hL (Lp.memLp f)

end KdV.OperatorIdeals
