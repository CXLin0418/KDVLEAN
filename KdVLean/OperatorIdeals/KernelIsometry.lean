import KdVLean.OperatorIdeals.HilbertSchmidtKernel

/-!
# The kernel-to-Hilbert–Schmidt linear isometry

Linearity comes from the actual integral action. The exact kernel norm then
bundles the map as a complex linear isometry, including its inner-product formula.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace KdV.OperatorIdeals

variable {ι α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Adding kernels adds their actual bounded integral operators. -/
theorem kernelOperator_add_kernel {K L : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    kernelOperator (hK.add hL) = kernelOperator hK + kernelOperator hL := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (hK.add hL) f, kernelLp_coeFn hK f, kernelLp_coeFn hL f,
    Lp.coeFn_add (kernelLp hK f) (kernelLp hL f), kernel_rows_memLp hK, kernel_rows_memLp hL]
    with x hsum hk hl hadd hxK hxL
  simp only [add_apply, kernelOperator_apply, hsum, hadd, Pi.add_apply, hk, hl]
  simpa [kernelApply, add_mul] using
    integral_add (hxK.integrable_mul (Lp.memLp f)) (hxL.integrable_mul (Lp.memLp f))

/-- Complex scaling of a kernel scales the actual integral operator. -/
theorem kernelOperator_smul_kernel {K : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (a : ℂ) :
    kernelOperator (hK.const_smul a) = a • kernelOperator hK := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (hK.const_smul a) f, kernelLp_coeFn hK f,
    Lp.coeFn_smul a (kernelLp hK f)] with x has hk hsmul
  simp only [smul_apply, kernelOperator_apply, has, hsmul, Pi.smul_apply, hk]
  simp [kernelApply, smul_eq_mul, mul_assoc, integral_const_mul]

variable [IsSeparable μ]

/-- Equal kernel classes determine equal Hilbert–Schmidt elements. -/
theorem kernelColumns_congr (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K L : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ))
    (hKL : K =ᵐ[μ.prod μ] L) : kernelColumns b hK = kernelColumns b hL := by
  apply toOperator_injective b
  simpa using kernelOperator_congr hK hL hKL

/-- The Hilbert–Schmidt kernel construction preserves addition. -/
theorem kernelColumns_add (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K L : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    kernelColumns b (hK.add hL) = kernelColumns b hK + kernelColumns b hL := by
  apply toOperator_injective b
  simpa using kernelOperator_add_kernel hK hL

/-- The Hilbert–Schmidt kernel construction preserves complex scalar multiplication. -/
theorem kernelColumns_smul (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (a : ℂ) :
    kernelColumns b (hK.const_smul a) = a • kernelColumns b hK := by
  apply toOperator_injective b
  simpa using kernelOperator_smul_kernel hK a

/-- The actual kernel map, bundled as a complex linear isometry into HS columns. -/
def kernelToColumns (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] HilbertSchmidtColumns ι (Lp ℂ 2 μ) where
  toFun K := kernelColumns b (Lp.memLp K)
  map_add' K L :=
    (kernelColumns_congr b (Lp.memLp (K + L)) ((Lp.memLp K).add (Lp.memLp L))
      (Lp.coeFn_add K L)).trans (kernelColumns_add b (Lp.memLp K) (Lp.memLp L))
  map_smul' a K :=
    (kernelColumns_congr b (Lp.memLp (a • K)) ((Lp.memLp K).const_smul a)
      (Lp.coeFn_smul a K)).trans (kernelColumns_smul b (Lp.memLp K) a)
  norm_map' K := (norm_kernelColumns b (Lp.memLp K)).trans
    (congrArg norm (Lp.toLp_coeFn K (Lp.memLp K)))

@[simp]
theorem kernelToColumns_apply (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (K : Lp ℂ 2 (μ.prod μ)) :
    kernelToColumns b K = kernelColumns b (Lp.memLp K) := rfl

/-- Applying the quotient map to a representative recovers the original kernel construction. -/
@[simp]
theorem kernelToColumns_toLp (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    kernelToColumns b (hK.toLp K) = kernelColumns b hK := by
  exact kernelColumns_congr b (Lp.memLp (hK.toLp K)) hK hK.coeFn_toLp

/-- The HS inner product of kernel operators is the actual L² kernel pairing. -/
theorem inner_kernelColumns (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K L : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    inner ℂ (kernelColumns b hK) (kernelColumns b hL) =
      ∫ z, conj (K z) * L z ∂μ.prod μ := by
  rw [← kernelToColumns_toLp b hK, ← kernelToColumns_toLp b hL,
    (kernelToColumns b).inner_map_map, l2_inner_toLp]

end KdV.OperatorIdeals

namespace KdV

open OperatorIdeals

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] [IsSeparable μ]

/-- The continuous kernel-to-HS map, with the basis hidden by the existing HS type. -/
def kernelToHS : Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] HilbertSchmidt ℂ (Lp ℂ 2 μ) :=
  kernelToColumns (chosenHilbertBasis ℂ (Lp ℂ 2 μ))

variable {μ}

@[simp]
theorem kernelToHS_toLp {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    kernelToHS μ (hK.toLp K) = hs_of_l2_kernel hK := by
  exact kernelToColumns_toLp (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK

/-- The concrete HS inner product is the integral of the paired L² kernels. -/
theorem inner_hs_of_l2_kernel {K L : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    inner ℂ (hs_of_l2_kernel hK) (hs_of_l2_kernel hL) =
      ∫ z, conj (K z) * L z ∂μ.prod μ := by
  exact inner_kernelColumns (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK hL

end KdV
