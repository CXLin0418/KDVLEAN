import KdVLean.Stage4.CubicSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KdV.Stage4

def cubicAverage (κ u : ℝ) := ∫ θ in (0:ℝ)..1, (1+θ*(u/κ^2))^(-(7:ℝ)/2)

theorem cubic_average_bounds {κ u : ℝ} (hu : 0≤u) : 0 ≤ cubicAverage κ u ∧ cubicAverage κ u ≤ 1 := by
  have h (θ : ℝ) (ht : 0≤θ) : 1 ≤ 1+θ*(u/κ^2) := by
    exact le_add_of_nonneg_right (mul_nonneg ht (div_nonneg hu (sq_nonneg _)))
  have hic : IntervalIntegrable (fun θ : ℝ => (1+θ*(u/κ^2))^(-(7:ℝ)/2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    exact Or.inl (lt_of_lt_of_le zero_lt_one (h x ((uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)) ▸ hx).1)).ne'
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun θ ht => rpow_nonneg (zero_le_one.trans (h θ ht.1)) _)
  · have hh := intervalIntegral.integral_mono_on zero_le_one hic (intervalIntegrable_const (b:=1) (c:=(1:ℝ))) (fun θ ht =>
        rpow_le_one_of_one_le_of_nonpos (h θ ht.1) (by norm_num : -(7:ℝ)/2 ≤ 0))
    simpa [cubicAverage] using hh

theorem cubic_scalar_identity {κ u : ℝ} (hκ : 0<κ) (hu : 0≤u) :
    κ^7*((κ^2+u)^(-(5:ℝ)/2) - (κ^5)⁻¹) = -(5:ℝ)/2*u*cubicAverage κ u := by
  let v := u/κ^2
  have hv : 0≤v := div_nonneg hu (sq_nonneg _)
  have hpos (x : ℝ) (hx : x∈uIcc (0:ℝ) 1) : 0<1+x*v :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ((uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)) ▸ hx).1 hv)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (f:=fun θ : ℝ => (1+θ*v)^(-(5:ℝ)/2)) (f':=fun θ => (-(5:ℝ)/2*v)*(1+θ*v)^(-(7:ℝ)/2))
    (fun x hx => by
      have hd := (((hasDerivAt_id x).mul_const v).const_add (1:ℝ)).rpow_const (p:= -(5:ℝ)/2) (.inl (hpos x hx).ne')
      simpa only [id_eq, one_mul, show -(5:ℝ)/2-1 = -7/2 by norm_num, mul_comm v (-(5:ℝ)/2)] using hd)
    (by
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.mul ((show ContinuousOn (fun x : ℝ => 1+x*v) (uIcc 0 1) by fun_prop).rpow_const
        (fun x hx => Or.inl (hpos x hx).ne')))
  rw [intervalIntegral.integral_const_mul] at hh
  simp only [one_mul,zero_mul,add_zero,one_rpow] at hh
  have hfac : κ^2+u = κ^2*(1+v) := by dsimp [v]; field_simp <;> ring
  have hp : (κ^2)^(-(5:ℝ)/2) = (κ^5)⁻¹ := by
    rw [← Real.rpow_natCast κ 2,← Real.rpow_mul hκ.le]; norm_num [Real.rpow_neg hκ.le]
  rw [hfac,Real.mul_rpow (sq_nonneg _) (by positivity : 0≤1+v),hp]
  change κ^7 * ((κ^5)⁻¹ * (1+v)^(-(5:ℝ)/2) - (κ^5)⁻¹) = _
  change (-(5:ℝ)/2*v)*cubicAverage κ u = _ at hh
  have ht : κ^7*((κ^5)⁻¹*(1+v)^(-(5:ℝ)/2)-(κ^5)⁻¹) = κ^2*((1+v)^(-(5:ℝ)/2)-1) := by field_simp <;> ring
  rw [ht,← hh]
  dsimp [v]
  field_simp <;> ring

theorem cubic_average_tendsto {u : ℝ} (hu : 0≤u) :
    Tendsto (fun κ : ℝ => cubicAverage κ u) atTop (𝓝 1) := by
  let D := Ioc (0:ℝ) 1
  have hD : IsFiniteMeasure (volume.restrict D) := ⟨by simp [D]⟩
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict D) (l:=atTop (α:=ℝ))
    (F:=fun κ θ => (1+θ*(u/κ^2))^(-(7:ℝ)/2)) (f:=fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall (fun κ => (by fun_prop : Measurable (fun θ : ℝ => (1+θ*(u/κ^2))^(-(7:ℝ)/2))).aestronglyMeasurable))
    (Eventually.of_forall (fun κ => by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=D) measurableSet_Ioc] with θ hθ
      have h : 1≤1+θ*(u/κ^2) := le_add_of_nonneg_right (mul_nonneg hθ.1.le (div_nonneg hu (sq_nonneg _)))
      rw [Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans h) _)]
      exact rpow_le_one_of_one_le_of_nonpos h (by norm_num))) (integrable_const _)
    (ae_of_all _ fun θ => by
      have hv := tendsto_const_nhds.div_atTop (a:=u) (tendsto_pow_atTop (by decide : 2≠0))
      have hx := (tendsto_const_nhds (x:=(1:ℝ))).add (hv.const_mul θ)
      simpa [Function.comp_def] using (continuousAt_rpow_const (1+θ*0) (-(7:ℝ)/2) (.inl (by norm_num))).tendsto.comp hx)
  simpa [cubicAverage,intervalIntegral.integral_of_le zero_le_one,D] using hh

end KdV.Stage4
