import KdVLean.Stage4.FourierCycleCutoff
import KdVLean.Stage4.FourierCyclePowers
import KdVLean.Stage4.FourierKernelCycles

noncomputable section
open MeasureTheory Filter Set KdV.OperatorIdeals
open scoped Topology
namespace KdV.Stage4

private abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)
private abbrev basis := chosenHilbertBasis ℂ L2

/-- The TC power intertwines change of Hilbert coordinates before taking the trace. -/
theorem tracePow_unitary (U : L2 ≃ₗᵢ[ℂ] L2) (X : HilbertSchmidt ℂ L2) (n : ℕ) :
    tracePow basis n (HilbertSchmidt.conjugate U X) = tracePow basis n X := by
  unfold tracePow
  rw [← TraceClass.trace_unitary_conjugate U (tcPow basis X n)]
  congr 1
  apply TraceClass.inclusion_injective ℂ L2
  simp only [inclusion_tcPow, TraceClass.inclusion_leftMultiply, TraceClass.inclusion_rightMultiply]
  change (HilbertSchmidt.inclusion ℂ L2 (HilbertSchmidt.conjugate U X))^(n+2) = _
  rw [HilbertSchmidt.inclusion_conjugate]
  exact (map_pow U.toContinuousLinearEquiv.conjContinuousAlgEquiv (toOperator basis X) (n+2)).symm

theorem trace_sandwich_fourier (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    (T κ hκ q (n+2) q : ℂ) = tracePow basis n (kernelHS (sandwichFourierKernel_memLp κ hκ q)) := by
  rw [ofReal_T, TTraceClass, A_schwartz]
  exact tracePow_unitary angularFourierL2.symm _ n

def cutoffEnvelope (T : ℝ) := (spectralInterval T).indicator (fun _ : ℝ => (1:ℝ))

theorem integrable_cutoffEnvelope (T : ℝ) : Integrable (cutoffEnvelope T) := by
  exact (integrableOn_const (C:= (1:ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem cut_sandwich_bound (κ : ℝ) (hκ : 0 < κ) (q : Profile) (T : ℝ) (z : ℝ × ℝ) :
    ‖cutKernel T (sandwichFourierKernel κ hκ q) z‖ ≤
      (‖(Real.sqrt (2*Real.pi))⁻¹‖ * (‖sqrtR0Symbol κ hκ‖ *
        ‖(angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction‖ * ‖sqrtR0Symbol κ hκ‖)) *
        cutoffEnvelope T z.2 := by
  by_cases hx : z.1 ∈ spectralInterval T <;> by_cases hy : z.2 ∈ spectralInterval T
  all_goals simp only [cutKernel, cutoffEnvelope, indicator, mem_prod, hx, hy, and_self, false_and, and_false,
    ↓reduceIte, mul_zero, norm_zero, le_refl, mul_one]
  · simp only [sandwichFourierKernel, norm_smul, norm_mul]
    gcongr
    all_goals first | exact (sqrtR0Symbol κ hκ).norm_coe_le_norm _ | exact (angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction.norm_coe_le_norm _
  · positivity

/-- All identifications for the same two-sided compression of the actual Fourier sandwich. -/
theorem compressed_sandwich_trace (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    let K := sandwichFourierKernel κ hκ q
    let hK := sandwichFourierKernel_memLp κ hκ q
    (∀ T, kernelOperator (cutKernel_memLp T hK) =
      (spectralProjection T).comp ((kernelOperator hK).comp (spectralProjection T))) ∧
    (∀ T, tracePow basis n (kernelHS (cutKernel_memLp T hK)) =
      ∫ x : Fin (n+2) → ℝ, kernelCycle (cutKernel T K) x) ∧
    Tendsto (fun T : ℝ => tcPow basis (kernelHS (cutKernel_memLp T hK)) n)
      atTop (𝓝 (tcPow basis (kernelHS hK) n)) := by
  dsimp only
  let hK := sandwichFourierKernel_memLp κ hκ q
  refine ⟨fun T => kernelOperator_cutKernel T hK, fun T =>
    trace_kernelCycle ((continuous_sandwichFourierKernel κ hκ q).measurable.indicator
      (measurableSet_Icc.prod measurableSet_Icc)) (cutKernel_memLp T hK)
      (integrable_cutoffEnvelope T) (cut_sandwich_bound κ hκ q T) n, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cutKernelHS hK)
  refine squeeze_zero (fun T => norm_nonneg _) (fun T => norm_tcPow_sub_le basis _ _
    (norm_cutKernelHS_le T hK) n) ?_
  simpa using hc.const_mul ((n+2:ℕ) * ‖kernelHS hK‖^(n+1))

end KdV.Stage4
