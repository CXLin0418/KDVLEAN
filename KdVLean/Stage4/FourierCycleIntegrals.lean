import KdVLean.Stage4.FourierCycleCoordinates
import KdVLean.Stage4.FourierCycleCutoff
import KdVLean.Stage4.FourierKernelCycles

/-! The Fourier cycle after the signed volume-preserving transformation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KdV.Stage4

private abbrev cFourier := (Real.sqrt (2*Real.pi))⁻¹

theorem frequencyVertices_change (d : ℕ) (f : (Fin (d+1) → ℝ) → ℂ) :
    (∫ x, f x) = ∫ z : ℝ × (Fin d → ℝ), f (frequencyVertices z.1 z.2) ∂volume.prod volume := by
  let e := frequencyEdgesEquiv d
  have hm : MeasurePreserving e := volume_preserving_frequencyEdges d
  have hs := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  rw [← hm.symm.integral_comp' f, ← hs.integral_comp' (fun x => f (e.symm x))]
  simp [e, frequencyEdgesEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards [] with z
  change f (frequencyVertices ((Fin.cons z.1 z.2 : Fin (d+1) → ℝ) 0) (Fin.tail (Fin.cons z.1 z.2 : Fin (d+1) → ℝ))) = _
  simp

theorem cycle_sandwich_vertices (κ : ℝ) (hκ : 0 < κ) (q : Profile) {d : ℕ}
    (p : ℝ) (ξ : Fin d → ℝ) :
    kernelCycle (sandwichFourierKernel κ hκ q) (frequencyVertices p ξ) =
      cFourier^(d+1) • ((cycleWeight κ ξ p : ℂ)*frequencyProduct q ξ) := by
  let x := frequencyVertices p ξ
  let a := sqrtR0Symbol κ hκ
  let f := angularFourierSchwartz (schwartzComplexify q)
  have hrot : (∏ i, a (x (finRotate (d+1) i))) = ∏ i, a (x i) :=
    Equiv.prod_comp (finRotate _) (fun i => a (x i))
  have hs : (∏ i, a (x i)) * (∏ i, a (x i)) = (cycleWeight κ ξ p : ℂ) := by
    rw [← Finset.prod_mul_distrib, cycleWeight, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [a, sqrtR0Symbol_apply, ← sq, ← Complex.ofReal_pow, inv_pow, x, frequencyVertices,
      Real.sq_sqrt (by positivity : 0 ≤ (p-Fin.partialSum ξ i)^2+κ^2)]
  have hfreq : (∏ i, f (x i - x (finRotate (d+1) i))) = frequencyProduct q ξ := by
    rw [Fin.prod_univ_castSucc, finRotate_last, frequencyProduct]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      have hrot' : finRotate (d+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simp [hrot', x, frequencyVertices, Fin.partialSum_succ, f]
    · exact congrArg f (frequencyVertices_closing_edge p ξ)
  change (∏ i, (cFourier : ℂ)*(a (x i)*f (x i-x (finRotate (d+1) i))*a (x (finRotate (d+1) i)))) = _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrot,
    hfreq, Complex.real_smul, Complex.ofReal_pow]
  rw [← hs]
  ring

theorem kernelCycle_cut_norm_le (K : ℝ × ℝ → ℂ) (T : ℝ) {d : ℕ} (x : Fin d → ℝ) :
    ‖kernelCycle (cutKernel T K) x‖ ≤ ‖kernelCycle K x‖ := by
  simp only [kernelCycle,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  by_cases hz : (x i,x (finRotate d i)) ∈ spectralSquare T <;>
    simp only [cutKernel, indicator, hz, ↓reduceIte] <;> simp

theorem eventually_cycle_uncut (K : ℝ × ℝ → ℂ) {d : ℕ} (x : Fin d → ℝ) :
    ∀ᶠ T : ℝ in atTop, kernelCycle (cutKernel T K) x = kernelCycle K x := by
  have hi (i : Fin d) : ∀ᶠ T : ℝ in atTop, x i ∈ spectralInterval T := by
    filter_upwards [eventually_ge_atTop |x i|] with T hT
    exact ⟨by linarith [(abs_le.mp hT).1], (abs_le.mp hT).2⟩
  filter_upwards [eventually_all.mpr hi] with T hT
  exact Finset.prod_congr rfl fun i _ => indicator_of_mem (s:=spectralSquare T)
    ⟨hT i,hT (finRotate d i)⟩ _

theorem tendsto_integral_cut_sandwich (κ : ℝ) (hκ : 0 < κ) (q : Profile) (d : ℕ) :
    Tendsto (fun T : ℝ => ∫ x : Fin (d+1) → ℝ, kernelCycle (cutKernel T (sandwichFourierKernel κ hκ q)) x)
      atTop (𝓝 (cFourier^(d+1) • ∫ ξ : Fin d → ℝ, (fourierJ κ ξ : ℂ)*frequencyProduct q ξ)) := by
  let K := sandwichFourierKernel κ hκ q
  let X (z : ℝ × (Fin d → ℝ)) := frequencyVertices z.1 z.2
  have hm : Measurable X :=
    (continuous_pi fun j => continuous_fst.sub ((continuous_partialSum j).comp continuous_snd)).measurable
  let μ : Measure (ℝ × (Fin d → ℝ)) := volume.prod volume
  have hi : Integrable (fun z => kernelCycle K (X z)) μ := by
    simpa only [X,K,μ,cycle_sandwich_vertices,Complex.real_smul] using
      (integrable_fourier_cycle_joint (d:=d) hκ q).const_mul ((cFourier^(d+1):ℝ):ℂ)
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=atTop (α:=ℝ))
    (F:=fun T z => kernelCycle (cutKernel T K) (X z)) (f:=fun z => kernelCycle K (X z))
    (fun z => ‖kernelCycle K (X z)‖)
    (.of_forall fun T => ((measurable_kernelCycle ((continuous_sandwichFourierKernel κ hκ q).measurable.indicator
      (measurableSet_Icc.prod measurableSet_Icc)) _).comp hm).aestronglyMeasurable)
    (.of_forall fun T => ae_of_all _ fun z => kernelCycle_cut_norm_le K T (X z)) hi.norm
    (ae_of_all _ fun z => tendsto_const_nhds.congr' ((eventually_cycle_uncut K (X z)).mono (fun _ h => h.symm)))
  simp_rw [frequencyVertices_change d (kernelCycle (cutKernel _ _))]
  convert hh using 2
  simp only [μ,X,K,cycle_sandwich_vertices, integral_smul]
  rw [integral_prod_symm _ (integrable_fourier_cycle_joint hκ q)]
  simp only [integral_mul_const, integral_complex_ofReal, fourierJ]

end KdV.Stage4
