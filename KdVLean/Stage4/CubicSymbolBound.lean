import KdVLean.Stage4.CubicSymbol
import KdVLean.Stage4.ScalarCubic

noncomputable section
open KdV MeasureTheory Set Filter Real
open scoped Topology
namespace KdV.Stage4

private def deltaScalar (κ u : ℝ) := κ^7*((κ^2+u)^(-(5:ℝ)/2)-(κ^5)⁻¹)

private theorem scalar_control {κ u : ℝ} (hk : 0<κ) (hu : 0≤u) :
    ‖deltaScalar κ u‖ ≤ 5/2*u := by
  rw [deltaScalar,cubic_scalar_identity hk hu,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (cubic_average_bounds (κ:=κ) hu).1,abs_mul,abs_of_nonneg hu]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (cubic_average_bounds (κ:=κ) hu).2 hu]

private theorem delta_integral {κ : ℝ} (hk : 0<κ) (ξ : Fin 2 → ℝ) :
    κ^7*(fourierJ κ ξ-3*π/(8*κ^5)) = (3*π/4)* ∫ t in cubicSimplex, deltaScalar κ (cycleVariance ξ t) := by
  have hC (f : ℝ×ℝ → ℝ) (hc : ContinuousOn f cubicSimplex) : IntegrableOn f cubicSimplex :=
    hc.integrableOn_compact compact_cubicSimplex
  have hF := hC (fun t => (κ^2+cycleVariance ξ t)^(-(5:ℝ)/2)) (by
    apply ContinuousOn.rpow_const
    · unfold cycleVariance; fun_prop
    · intro t ht; exact Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (variance_nonneg ξ ht)).ne')
  have hc : (∫ _ in cubicSimplex, (κ^5)⁻¹) = (κ^5)⁻¹/2 := by
    have hh := integral_const_mul (μ:=volume.restrict cubicSimplex) ((κ^5)⁻¹) (fun _ : ℝ×ℝ => (1:ℝ))
    simpa [cubic_simplex_moments.1,div_eq_mul_inv] using hh
  unfold deltaScalar
  rw [cubic_symbol_formula hk,integral_const_mul,integral_sub hF (hC (fun _ => (κ^5)⁻¹) continuousOn_const),hc]
  field_simp
  ring

theorem cubic_symbol_difference {κ : ℝ} (hk : 0<κ) (ξ : Fin 2 → ℝ) :
    |fourierJ κ ξ-3*π/(8*κ^5)| ≤ 5*π/(64*κ^7)*((ξ 0)^2+(ξ 1)^2+(ξ 0+ξ 1)^2) := by
  have hI : IntegrableOn (fun t => 5/2*cycleVariance ξ t) cubicSimplex :=
    (show Continuous (fun t => 5/2*cycleVariance ξ t) by unfold cycleVariance;fun_prop).continuousOn.integrableOn_compact compact_cubicSimplex
  have h := norm_integral_le_of_norm_le hI
    ((ae_restrict_mem (μ:=volume) closed_cubicSimplex.measurableSet).mono fun t ht => scalar_control hk (variance_nonneg ξ ht))
  rw [integral_const_mul,variance_integral] at h
  have he := congrArg abs (delta_integral hk ξ)
  simp only [abs_mul,abs_of_pos (pow_pos hk 7),abs_of_pos (by positivity : 0 < 3*π/4)] at he
  rw [Real.norm_eq_abs] at h
  calc
    _ = (3*π/4)*|∫ t in cubicSimplex, deltaScalar κ (cycleVariance ξ t)| / κ^7 := by
      apply (eq_div_iff (pow_ne_zero _ hk.ne')).2; linarith
    _ ≤ _ := by
      apply (div_le_iff₀ (pow_pos hk 7)).2
      calc
        _ ≤ (3*π/4)*(5/2*(((ξ 0)^2+(ξ 1)^2+(ξ 0+ξ 1)^2)/24)) := by gcongr
        _ = _ := by field_simp;ring

theorem cubic_symbol_signed_limit (ξ : Fin 2 → ℝ) :
    Tendsto (fun κ : ℝ => κ^7*(fourierJ κ ξ-3*π/(8*κ^5))) atTop
      (𝓝 (-(5*π/64)*((ξ 0)^2+(ξ 1)^2+(ξ 0+ξ 1)^2))) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict cubicSimplex) (l:=atTop (α:=ℝ))
    (F:=fun κ t => deltaScalar κ (cycleVariance ξ t)) (f:=fun t => -(5:ℝ)/2*cycleVariance ξ t) (fun t => 5/2*cycleVariance ξ t)
    (Eventually.of_forall fun κ => (show Measurable (fun t => deltaScalar κ (cycleVariance ξ t)) by
      unfold deltaScalar cycleVariance; fun_prop).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun κ hk => (ae_restrict_mem (μ:=volume) closed_cubicSimplex.measurableSet).mono
      fun t ht => scalar_control hk (variance_nonneg ξ ht))
    ((show Continuous (fun t => 5/2*cycleVariance ξ t) by unfold cycleVariance;fun_prop).continuousOn.integrableOn_compact compact_cubicSimplex)
    ((ae_restrict_mem (μ:=volume) closed_cubicSimplex.measurableSet).mono fun t ht => by
      have hu := variance_nonneg ξ ht
      have hh := (cubic_average_tendsto hu).const_mul (-(5:ℝ)/2*cycleVariance ξ t)
      simp only [mul_one] at hh
      exact hh.congr' ((eventually_gt_atTop (0:ℝ)).mono fun κ hk => (cubic_scalar_identity hk hu).symm))
  have hh := h.const_mul (3*π/4)
  rw [integral_const_mul,variance_integral] at hh
  convert hh.congr' ((eventually_gt_atTop (0:ℝ)).mono fun κ hk => (delta_integral hk ξ).symm) using 1 <;> congr 1 <;> ring

end KdV.Stage4
