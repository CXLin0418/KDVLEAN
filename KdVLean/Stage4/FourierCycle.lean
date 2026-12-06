import KdVLean.Stage4.FourierCycleCompression
import KdVLean.Stage4.FourierCycleIntegrals
import KdVLean.AlphaHighEnergyCycles

/-! The physical and Fourier cycles of the same degree-ℓ concrete trace. -/
noncomputable section
open KdV.Stage4 KdV.OperatorIdeals MeasureTheory Filter
open scoped Topology
namespace KdV

theorem stage4_fourier_cycle :
  ∀ (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile),
    (∀ ξ : Fin (n+1) → ℝ, Integrable (cycleWeight κ ξ) ∧
      0 < fourierJ κ ξ ∧ fourierJ κ ξ ≤ Real.pi/κ^(2*n+3)) ∧
    Integrable (frequencyProduct (d:=n+1) q) ∧
    (∫ ξ : Fin (n+1) → ℝ, ‖frequencyProduct q ξ‖) ≤
      ‖(angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction‖ *
        (∫ x : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) x‖)^(n+1) ∧
    Integrable (fun z : ℝ × (Fin (n+1) → ℝ) => (cycleWeight κ z.2 z.1 : ℂ)*frequencyProduct q z.2)
      (volume.prod volume) ∧
    Integrable (fun ξ : Fin (n+1) → ℝ => (fourierJ κ ξ : ℂ)*frequencyProduct q ξ) ∧
    (T κ hκ q (n+2) q : ℂ) =
      ((Real.sqrt (2*Real.pi))⁻¹ : ℝ)^(n+2) •
        ∫ ξ : Fin (n+1) → ℝ, (fourierJ κ ξ : ℂ)*frequencyProduct q ξ := by
  intro n κ hκ q
  refine ⟨fourierJ_bounds hκ, (frequencyProduct_integrals q).1, (frequencyProduct_integrals q).2,
    integrable_fourier_cycle_joint hκ q, integrable_fourierJ_product hκ q, ?_⟩
  obtain ⟨_, htrace, htc⟩ := compressed_sandwich_trace κ hκ q n
  have hlimit := ((TraceClass.trace ℂ _).continuous.tendsto _).comp htc
  change Tendsto (fun T : ℝ => tracePow _ n (kernelHS (cutKernel_memLp T (sandwichFourierKernel_memLp κ hκ q)))) atTop
    (𝓝 (tracePow _ n (kernelHS (sandwichFourierKernel_memLp κ hκ q)))) at hlimit
  simp_rw [htrace] at hlimit
  rw [trace_sandwich_fourier κ hκ q n]
  exact tendsto_nhds_unique hlimit (tendsto_integral_cut_sandwich κ hκ q (n+1))

theorem stage4_physical_fourier_cycle (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    (((∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*F y q κ⁻¹)/((2:ℝ)^(n+2)*κ^(2*n+3)) : ℝ) : ℂ) =
      ((Real.sqrt (2*Real.pi))⁻¹ : ℝ)^(n+2) •
        ∫ ξ : Fin (n+1) → ℝ, (fourierJ κ ξ : ℂ)*frequencyProduct q ξ := by
  rw [← (stage4_rescaled_cycle κ hκ q n).2]
  exact (stage4_fourier_cycle n κ hκ q).2.2.2.2.2

end KdV
