import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operators associated to square-integrable kernels

The kernel acts by an actual Lebesgue integral. Almost-everywhere representatives
are respected before bundling the operator on L². This is the bounded-operator
part of O05; the Hilbert–Schmidt norm and product trace require further proofs.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace KdV.OperatorIdeals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The L² norm agrees with the integral of the squared pointwise norm. -/
theorem l2_norm_sq (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  simp [← Complex.ofReal_pow]

/-- The same identity for an unbundled square-integrable representative. -/
theorem l2_norm_toLp_sq {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [l2_norm_sq]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z : ℂ => ‖z‖ ^ 2))

/-- The L² inner product can be computed from the chosen representatives. -/
theorem l2_inner_toLp {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

/-- Cauchy–Schwarz for the bilinear scalar kernel pairing. -/
theorem norm_integral_mul_sq_le {f g : α → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hid : (∫ x, f x * g x ∂μ) =
      inner ℂ (hf.star.toLp (star f)) (hg.toLp g) := by
    simpa using (l2_inner_toLp hf.star hg).symm
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (hf.star.toLp (star f)) (hg.toLp g)) 2
  rw [← hid, mul_pow, l2_norm_toLp_sq, l2_norm_toLp_sq] at h
  simpa using h

variable [SFinite μ]

/-- Almost every row of a square-integrable kernel is square-integrable. -/
theorem kernel_rows_memLp {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left,
    ((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK).prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- The integral action of a scalar kernel on a representative. -/
def kernelApply (μ : Measure α) (K : α × α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∫ y, K (x, y) * f y ∂μ

/-- Measurability of the integral action follows from product measurability. -/
theorem kernelApply_aestronglyMeasurable {K : α × α → ℂ} {f : α → ℂ}
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (kernelApply μ K f) μ := by
  exact (hK.mul hf.comp_snd).integral_prod_right'

/-- The pointwise square estimate holds on the full-measure set of L² rows. -/
theorem kernelApply_sq_le_ae {K : α × α → ℂ} {f : α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, ‖kernelApply μ K f x‖ ^ 2 ≤
      (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
  exact (kernel_rows_memLp hK).mono (fun _ hx => norm_integral_mul_sq_le hx hf)

/-- A square-integrable kernel sends each L² representative to another L² representative. -/
theorem kernelApply_memLp {K : α × α → ℂ} {f : α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hf : MemLp f 2 μ) :
    MemLp (kernelApply μ K f) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (kernelApply_aestronglyMeasurable hK.aestronglyMeasurable hf.aestronglyMeasurable)).mpr
  exact (((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK).integral_prod_left.mul_const
    (∫ y, ‖f y‖ ^ 2 ∂μ)).mono_nonneg
    ((kernelApply_aestronglyMeasurable hK.aestronglyMeasurable hf.aestronglyMeasurable).norm.pow 2)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (kernelApply_sq_le_ae hK hf)

/-- Fubini integrates the pointwise square estimate with the exact product-measure constant. -/
theorem integral_kernelApply_sq_le {K : α × α → ℂ} {f : α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hf : MemLp f 2 μ) :
    (∫ x, ‖kernelApply μ K f x‖ ^ 2 ∂μ) ≤
      (∫ z, ‖K z‖ ^ 2 ∂μ.prod μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  refine (integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (kernelApply_memLp hK hf).aestronglyMeasurable).mp
      (kernelApply_memLp hK hf))
    (hi.integral_prod_left.mul_const (∫ y, ‖f y‖ ^ 2 ∂μ))
    (kernelApply_sq_le_ae hK hf)).trans_eq ?_
  rw [integral_mul_const, ← integral_prod _ hi]

/-- The kernel action as an actual L² equivalence class. -/
def kernelLp {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    Lp ℂ 2 μ :=
  (kernelApply_memLp hK (Lp.memLp f)).toLp (kernelApply μ K f)

/-- The operator estimate uses the kernel's L² norm, without a finite-measure assumption. -/
theorem norm_kernelLp_le {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f : Lp ℂ 2 μ) : ‖kernelLp hK f‖ ≤ ‖hK.toLp K‖ * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [kernelLp, l2_norm_toLp_sq, mul_pow, l2_norm_toLp_sq, l2_norm_sq]
  exact integral_kernelApply_sq_le hK (Lp.memLp f)

omit [SFinite μ] in
/-- Changing an input representative on a null set leaves every row integral unchanged. -/
theorem kernelApply_congr_input (K : α × α → ℂ) {f g : α → ℂ}
    (hfg : f =ᵐ[μ] g) (x : α) : kernelApply μ K f x = kernelApply μ K g x := by
  exact integral_congr_ae (hfg.mono (fun y hy => congrArg (fun z => K (x, y) * z) hy))

/-- The constructed class has the integral action as an almost-everywhere representative. -/
theorem kernelLp_coeFn {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    (kernelLp hK f : α → ℂ) =ᵐ[μ] kernelApply μ K f := by
  exact (kernelApply_memLp hK (Lp.memLp f)).coeFn_toLp

/-- Additivity descends to the L² quotient using the integrable row products. -/
theorem kernelLp_add {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    kernelLp hK (f + g) = kernelLp hK f + kernelLp hK g := by
  apply Lp.ext
  filter_upwards [kernelLp_coeFn hK (f + g), kernelLp_coeFn hK f, kernelLp_coeFn hK g,
    Lp.coeFn_add (kernelLp hK f) (kernelLp hK g), kernel_rows_memLp hK]
    with x hsum hf hg hadd hx
  rw [hsum, hadd, Pi.add_apply, hf, hg, kernelApply_congr_input K (Lp.coeFn_add f g) x]
  simpa [kernelApply, mul_add] using
    integral_add (hx.integrable_mul (Lp.memLp f)) (hx.integrable_mul (Lp.memLp g))

/-- Complex scalar multiplication descends to the same L² quotient. -/
theorem kernelLp_smul {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (a : ℂ) (f : Lp ℂ 2 μ) : kernelLp hK (a • f) = a • kernelLp hK f := by
  apply Lp.ext
  filter_upwards [kernelLp_coeFn hK (a • f), kernelLp_coeFn hK f,
    Lp.coeFn_smul a (kernelLp hK f)] with x has hf hsmul
  rw [has, hsmul, Pi.smul_apply, hf, kernelApply_congr_input K (Lp.coeFn_smul a f) x]
  simp [kernelApply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- The continuous linear integral operator constructed from a square-integrable kernel. -/
def kernelOperator {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ({ toFun := kernelLp hK
     map_add' := kernelLp_add hK
     map_smul' := kernelLp_smul hK } : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).mkContinuous
    ‖hK.toLp K‖ (norm_kernelLp_le hK)

@[simp]
theorem kernelOperator_apply {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f : Lp ℂ 2 μ) : kernelOperator hK f = kernelLp hK f := rfl

/-- The bounded-operator norm is at most the L² norm of the kernel. -/
theorem norm_kernelOperator_le {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖kernelOperator hK‖ ≤ ‖hK.toLp K‖ := by
  exact (kernelOperator hK).opNorm_le_bound (norm_nonneg _) (norm_kernelLp_le hK)

/-- Product-a.e. equal kernels act equally almost everywhere on every input. -/
theorem kernelApply_congr_kernel {K L : α × α → ℂ} (hKL : K =ᵐ[μ.prod μ] L)
    (f : α → ℂ) : kernelApply μ K f =ᵐ[μ] kernelApply μ L f := by
  exact (Measure.ae_ae_of_ae_prod hKL).mono (fun _ hx =>
    integral_congr_ae (hx.mono (fun y hy => congrArg (fun z => z * f y) hy)))

/-- The constructed operator depends only on the L² class of its kernel. -/
theorem kernelOperator_congr {K L : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (hL : MemLp L 2 (μ.prod μ)) (hKL : K =ᵐ[μ.prod μ] L) :
    kernelOperator hK = kernelOperator hL := by
  exact ContinuousLinearMap.ext (fun f => Lp.ext ((kernelLp_coeFn hK f).trans
    ((kernelApply_congr_kernel hKL f).trans (kernelLp_coeFn hL f).symm)))

end KdV.OperatorIdeals
