import KdVLean.Stage4.FourierCycle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open KdV MeasureTheory Set Real Filter
open scoped Topology
namespace KdV.Stage4

theorem unit_resolvent_cos (n : ℕ) :
    (∫ z : ℝ, ((1+z^2)⁻¹)^(n+1)) = ∫ t in -(π/2)..π/2, cos t^(2*n) := by
  let D := Ioo (-(π/2)) (π/2)
  have h := integral_image_eq_integral_abs_deriv_smul (s:=D) measurableSet_Ioo
    (fun x hx => (hasDerivAt_tan_of_mem_Ioo hx).hasDerivWithinAt) strictMonoOn_tan.injOn
    (fun z => ((1+z^2)⁻¹)^(n+1))
  rw [show tan '' D = univ from image_tan_Ioo, setIntegral_univ] at h
  rw [h, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:= -(π/2)) (b:=π/2))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hc := cos_pos_of_mem_Ioo hx
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 1 / cos x^2), smul_eq_mul, inv_one_add_tan_sq hc.ne', pow_succ, pow_mul]
  field_simp
  ring

theorem unit_resolvent_moments :
    (∫ z : ℝ, ((1+z^2)⁻¹)^3) = 3*π/8 ∧ (∫ z : ℝ, ((1+z^2)⁻¹)^4) = 5*π/16 := by
  have h4 := integral_cos_pow (a:= -(π/2)) (b:=π/2) 2
  have h6 := integral_cos_pow (a:= -(π/2)) (b:=π/2) 4
  norm_num [integral_cos_sq] at h4 h6
  constructor
  · rw [unit_resolvent_cos 2]; linarith
  · rw [unit_resolvent_cos 3]; linarith

def rescaledQuartic (κ : ℝ) (ξ : Fin 3 → ℝ) (z : ℝ) :=
  ∏ j : Fin 4, (1+(z-Fin.partialSum ξ j/κ)^2)⁻¹

theorem rescaledQuartic_eq (κ : ℝ) (hκ : 0 < κ) (ξ : Fin 3 → ℝ) :
    κ^7*fourierJ κ ξ = ∫ z : ℝ, rescaledQuartic κ ξ z := by
  have hscale := Measure.integral_comp_mul_left (cycleWeight κ ξ) κ
  rw [abs_of_pos (inv_pos.mpr hκ), smul_eq_mul] at hscale
  calc
    _ = κ^8 * ∫ z : ℝ, cycleWeight κ ξ (κ*z) := by rw [hscale,fourierJ]; field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      have hfac (j : Fin 4) : (1+(z-Fin.partialSum ξ j/κ)^2)⁻¹ =
          κ^2 * (((κ*z-Fin.partialSum ξ j)^2+κ^2)⁻¹) := by
        rw [← inv_inv (κ^2), ← mul_inv]
        congr 1
        field_simp
        ring
      simp only [rescaledQuartic,hfac,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        cycleWeight,← pow_mul]

theorem quartic_symbol_tendsto (ξ : Fin 3 → ℝ) :
    Tendsto (fun κ : ℝ => κ^7*fourierJ κ ξ) atTop (𝓝 (5*π/16)) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop (α:=ℝ))
    (F:=fun κ => rescaledQuartic κ ξ) (f:=fun z => ((1+z^2)⁻¹)^4) (fun z => (z^2+1)⁻¹)
    (Eventually.of_forall (fun κ => (show Continuous (rescaledQuartic κ ξ) by
      refine continuous_finsetProd _ (fun _ _ => ?_)
      exact ((continuous_const (y:=(1:ℝ))).add ((continuous_id.sub continuous_const).pow 2)).inv₀ (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).aestronglyMeasurable))
    (Eventually.of_forall fun κ => ae_of_all _ fun z => by
      have hb (j : Fin 4) : (1+(z-Fin.partialSum ξ j/κ)^2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
      have hn : 0 ≤ rescaledQuartic κ ξ z := Finset.prod_nonneg fun _ _ => by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hn, rescaledQuartic, Fin.prod_univ_succ]
      simp only [Fin.partialSum_zero, zero_div, sub_zero]
      rw [add_comm (z^2) 1]
      apply mul_le_of_le_one_right (by positivity)
      calc
        _ ≤ ∏ _i : Fin 3, (1:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hb i.succ)
        _ = 1 := by simp)
    (by simpa using integrable_resolvent_weight (κ:=1) zero_lt_one)
    (ae_of_all _ fun z => by
      have hp (j : Fin 4) : Tendsto (fun κ : ℝ => (1+(z-Fin.partialSum ξ j/κ)^2)⁻¹)
          atTop (𝓝 ((1+z^2)⁻¹)) := by
        have ha := (tendsto_const_nhds (x:=z)).sub (tendsto_const_nhds.div_atTop (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id) (a:=Fin.partialSum ξ j))
        simpa [Function.comp_def] using ((tendsto_const_nhds (x:=(1:ℝ))).add (ha.pow 2)).inv₀ (by positivity : (1+(z-0)^2) ≠ 0)
      simpa [rescaledQuartic] using tendsto_finsetProd Finset.univ (fun i _ => hp i))
  rw [unit_resolvent_moments.2] at hh
  exact hh.congr' ((eventually_gt_atTop (0:ℝ)).mono fun κ hκ => (rescaledQuartic_eq κ hκ ξ).symm)

end KdV.Stage4
