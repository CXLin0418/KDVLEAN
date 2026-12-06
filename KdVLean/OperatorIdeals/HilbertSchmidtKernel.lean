import KdVLean.OperatorIdeals.L2Kernel
import KdVLean.OperatorIdeals.HilbertSchmidtSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Hilbert–Schmidt norm of an L² kernel

Countability is derived from separability of the actual L² space. Row Parseval
and dominated convergence justify the square-sum integral before the kernel
operator is placed in the concrete Hilbert–Schmidt column space.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ComplexConjugate

namespace KdV.OperatorIdeals

section CountableBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SeparableSpace H]

/-- A Hilbert basis of a separable complex Hilbert space has a countable index type. -/
theorem hilbertBasis_index_countable (b : HilbertBasis ι ℂ H) : Countable ι := by
  have hdist (i j : ι) (hij : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    simpa [dist_eq_norm, inner_sub_right, b.orthonormal.inner_eq_zero hij,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] using
      norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1 / 2))
      (Metric.ball (b j) (1 / 2))) := fun i j hij =>
    Metric.ball_disjoint_ball ((add_halves (1 : ℝ)).le.trans (hdist i j hij))
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))

end CountableBasis

variable {ι α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- On an L² row, kernel evaluation is the inner product with the conjugated row. -/
theorem kernelApply_eq_inner_row {K : α × α → ℂ} {x : α}
    (hx : MemLp (fun y => K (x, y)) 2 μ) (f : Lp ℂ 2 μ) :
    kernelApply μ K f x = inner ℂ (hx.star.toLp (star (fun y => K (x, y)))) f := by
  simpa [kernelApply] using (l2_inner_toLp hx.star (Lp.memLp f)).symm

/-- Parseval identifies the full square sum of the integral action along a single L² row. -/
theorem hasSum_kernelApply_sq (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} {x : α} (hx : MemLp (fun y => K (x, y)) 2 μ) :
    HasSum (fun i => ‖kernelApply μ K (b i) x‖ ^ 2) (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) := by
  have h := hasSum_norm_sq_inner b (hx.star.toLp (star (fun y => K (x, y))))
  rw [l2_norm_toLp_sq] at h
  simpa [kernelApply_eq_inner_row hx, norm_inner_symm] using h

variable [SFinite μ]

/-- Each constructed column has exactly the squared integral-action norm. -/
theorem norm_kernelOperator_apply_sq {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f : Lp ℂ 2 μ) :
    ‖kernelOperator hK f‖ ^ 2 = ∫ x, ‖kernelApply μ K f x‖ ^ 2 ∂μ := by
  rw [kernelOperator_apply, kernelLp, l2_norm_toLp_sq]

/-- The squared column norms sum to the squared kernel L² norm. -/
theorem hasSum_kernelOperator_norm_sq [IsSeparable μ]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    HasSum (fun i => ‖kernelOperator hK (b i)‖ ^ 2) (∫ z, ‖K z‖ ^ 2 ∂μ.prod μ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : Countable ι := hilbertBasis_index_countable b
  have hs : ∀ᵐ x ∂μ, HasSum (fun i => ‖kernelApply μ K (b i) x‖ ^ 2)
      (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) :=
    (kernel_rows_memLp hK).mono (fun _ hx => hasSum_kernelApply_sq b hx)
  have hi := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hbi : Integrable (fun x => ∑' i, ‖kernelApply μ K (b i) x‖ ^ 2) μ :=
    hi.integral_prod_left.congr (hs.mono (fun _ hx => hx.tsum_eq.symm))
  have hsum := hasSum_integral_of_dominated_convergence
    (fun i x => ‖kernelApply μ K (b i) x‖ ^ 2)
    (fun i => (kernelApply_aestronglyMeasurable hK.aestronglyMeasurable
      (Lp.aestronglyMeasurable (b i))).norm.pow 2)
    (fun _ => Filter.Eventually.of_forall (fun _ => by simp))
    (hs.mono (fun _ hx => hx.summable)) hbi hs
  simp_rw [norm_kernelOperator_apply_sq, integral_prod _ hi]
  exact hsum

/-- The actual bounded integral operator has square-summable basis columns. -/
theorem kernelOperator_isHilbertSchmidt [IsSeparable μ]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    IsHilbertSchmidt b (kernelOperator hK) := by
  simpa [IsHilbertSchmidt, Memℓp] using (hasSum_kernelOperator_norm_sq b hK).summable

/-- The actual integral operator packaged as square-summable basis columns. -/
def kernelColumns [IsSeparable μ] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) : HilbertSchmidtColumns ι (Lp ℂ 2 μ) :=
  ofOperator b (kernelOperator hK) (kernelOperator_isHilbertSchmidt b hK)

@[simp]
theorem toOperator_kernelColumns [IsSeparable μ] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    toOperator b (kernelColumns b hK) = kernelOperator hK := by
  exact toOperator_ofOperator b (kernelOperator hK) (kernelOperator_isHilbertSchmidt b hK)

/-- The Hilbert–Schmidt norm is exactly the kernel L² norm, in squared integral form. -/
theorem norm_kernelColumns_sq [IsSeparable μ] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖kernelColumns b hK‖ ^ 2 = ∫ z, ‖K z‖ ^ 2 ∂μ.prod μ := by
  exact (norm_columns_sq (kernelColumns b hK)).trans
    (hasSum_kernelOperator_norm_sq b hK).tsum_eq

/-- Taking the nonnegative square root gives exact equality of the two norms. -/
theorem norm_kernelColumns [IsSeparable μ] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖kernelColumns b hK‖ = ‖hK.toLp K‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_kernelColumns_sq b hK).trans (l2_norm_toLp_sq hK).symm)

end KdV.OperatorIdeals

namespace KdV

open OperatorIdeals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [IsSeparable μ]

/-- O05's Hilbert–Schmidt operator, constructed from the given L² kernel. -/
def hs_of_l2_kernel {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    HilbertSchmidt ℂ (Lp ℂ 2 μ) :=
  kernelColumns (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK

/-- The constructed HS element realizes the actual bounded integral operator. -/
@[simp]
theorem inclusion_hs_of_l2_kernel {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 μ) (hs_of_l2_kernel hK) = kernelOperator hK := by
  exact toOperator_kernelColumns (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK

/-- O05's exact kernel formula for the squared Hilbert–Schmidt norm. -/
theorem hsNorm_sq_kernel {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖hs_of_l2_kernel hK‖ ^ 2 = ∫ z, ‖K z‖ ^ 2 ∂μ.prod μ := by
  exact norm_kernelColumns_sq (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK

end KdV
