import KdVLean.Stage4.FourierCycleWeights
import KdVLean.OperatorIdeals.KernelIsometry

/-! Two-sided spectral cutoffs and their convergence in Hilbert–Schmidt norm. -/
noncomputable section
open MeasureTheory Filter Set KdV.OperatorIdeals
open scoped Topology
namespace KdV.Stage4

abbrev spectralInterval (T : ℝ) := Icc (-T) T
abbrev spectralSquare (T : ℝ) := (spectralInterval T) ×ˢ (spectralInterval T)
private theorem square_meas (T : ℝ) : MeasurableSet (spectralSquare T) :=
  measurableSet_Icc.prod measurableSet_Icc

def projectInterval (T : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.memLp f).indicator measurableSet_Icc).toLp ((spectralInterval T).indicator f)

theorem projectInterval_ae (T : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(projectInterval T f) =ᵐ[volume] (spectralInterval T).indicator f :=
  MemLp.coeFn_toLp _

def spectralProjection (T : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := projectInterval T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [projectInterval_ae T (f+g), projectInterval_ae T f, projectInterval_ae T g,
          Lp.coeFn_add f g, Lp.coeFn_add (projectInterval T f) (projectInterval T g)] with x h a b c e
        by_cases hx : x ∈ spectralInterval T <;> simp_all [Set.indicator, Pi.add_apply]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [projectInterval_ae T (c • f), projectInterval_ae T f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (projectInterval T f)] with x h a b e
        by_cases hx : x ∈ spectralInterval T <;> simp_all [Set.indicator, Pi.smul_apply] }
    1 (fun f => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [projectInterval_ae T f] with x h
      change ‖projectInterval T f x‖ ≤ _
      rw [h]
      by_cases hx : x ∈ spectralInterval T <;> simp [Set.indicator, hx])

def cutKernel (T : ℝ) (K : ℝ × ℝ → ℂ) := (spectralSquare T).indicator K

theorem cutKernel_memLp (T : ℝ) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :
    MemLp (cutKernel T K) 2 (volume.prod volume) := hK.indicator (square_meas T)

theorem kernelOperator_cutKernel (T : ℝ) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :
    kernelOperator (cutKernel_memLp T hK) =
      (spectralProjection T).comp ((kernelOperator hK).comp (spectralProjection T)) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (cutKernel_memLp T hK) f,
    projectInterval_ae T (kernelLp hK (spectralProjection T f)),
    kernelLp_coeFn hK (spectralProjection T f)] with x hcut hout hwhole
  change kernelLp (cutKernel_memLp T hK) f x = projectInterval T (kernelLp hK (spectralProjection T f)) x
  rw [hcut, hout]
  by_cases hx : x ∈ spectralInterval T
  · rw [indicator_of_mem hx, hwhole]
    change _ = kernelApply volume K (projectInterval T f) x
    rw [kernelApply_congr_input K (projectInterval_ae T f) x]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ spectralInterval T <;> simp only [cutKernel, indicator, mem_prod, hx, hy, true_and, ↓reduceIte]
    simp
  · rw [indicator_of_notMem hx]
    simp only [kernelApply, cutKernel, indicator, mem_prod, hx, false_and, ↓reduceIte, zero_mul, integral_zero]

def kernelHS {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :=
  hs_of_l2_kernel hK

theorem norm_cutKernelHS_le (T : ℝ) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :
    ‖kernelHS (cutKernel_memLp T hK)‖ ≤ ‖kernelHS hK‖ := by
  simp only [kernelHS, ← kernelToHS_toLp, LinearIsometry.norm_map]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(cutKernel_memLp T hK).coeFn_toLp, hK.coeFn_toLp] with z ha hb
  rw [ha,hb]
  by_cases hz : z ∈ spectralSquare T <;> simp only [cutKernel, indicator, hz, ↓reduceIte] <;> simp

theorem norm_cutKernelHS_sub_sq (T : ℝ) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :
    ‖kernelHS (cutKernel_memLp T hK) - kernelHS hK‖^2 =
      ∫ z in (spectralSquare T)ᶜ, ‖K z‖^2 ∂volume.prod volume := by
  rw [kernelHS, kernelHS, ← kernelToHS_toLp, ← kernelToHS_toLp, ← map_sub,
    LinearIsometry.norm_map, ← MemLp.toLp_sub, l2_norm_toLp_sq, ← integral_indicator (square_meas T).compl]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ spectralSquare T <;> simp only [Pi.sub_apply, cutKernel, indicator, mem_compl_iff, hz, ↓reduceIte, not_false_eq_true, not_true_eq_false] <;> simp

theorem tendsto_cutKernelHS {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume)) :
    Tendsto (fun T : ℝ => kernelHS (cutKernel_memLp T hK)) atTop (𝓝 (kernelHS hK)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume.prod volume)
    (l:=atTop (α:=ℝ)) (F:=fun T => (spectralSquare T)ᶜ.indicator (fun z => ‖K z‖^2))
    (f:=fun _ => (0:ℝ)) (fun z => ‖K z‖^2)
    (.of_forall fun T => hi.aestronglyMeasurable.indicator (square_meas T).compl)
    (.of_forall fun T => ae_of_all _ fun z => by
      by_cases hz : z ∈ spectralSquare T <;> simp only [indicator, mem_compl_iff, hz, ↓reduceIte, not_false_eq_true, not_true_eq_false] <;> simp) hi
    (ae_of_all _ fun z => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (max |z.1| |z.2|)] with T hT
      have hz : z ∈ spectralSquare T := by
        exact ⟨⟨by linarith [(abs_le.mp ((le_max_left _ _).trans hT)).1],
                 (abs_le.mp ((le_max_left _ _).trans hT)).2⟩,
               ⟨by linarith [(abs_le.mp ((le_max_right _ _).trans hT)).1],
                 (abs_le.mp ((le_max_right _ _).trans hT)).2⟩⟩
      simp only [indicator, mem_compl_iff, hz, ↓reduceIte, not_true_eq_false]))
  simp only [integral_zero, integral_indicator (square_meas _).compl, ← norm_cutKernelHS_sub_sq _ hK] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h

end KdV.Stage4
