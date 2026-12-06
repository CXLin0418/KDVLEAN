import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Field.Periodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! The first-derivative estimate for smooth real functions of period one. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval

namespace KdV.Stage5

/-- Pointwise periodic first-derivative bound, with the constant mode included. -/
theorem periodic_first_derivative_bound (q : ℝ → ℝ) (_hsmooth : ContDiff ℝ ∞ q)
    (_hperiod : Function.Periodic q 1) (x : ℝ) :
    (q x) ^ 2 ≤ (∫ y in (0 : ℝ)..1, (q y) ^ 2) +
      2 * Real.sqrt (∫ y in (0 : ℝ)..1, (q y) ^ 2) *
        Real.sqrt (∫ y in (0 : ℝ)..1, (deriv q y) ^ 2) := by
  obtain ⟨z, hz, hx⟩ := _hperiod.exists_mem_Ico₀ zero_lt_one x
  have hq := _hsmooth.continuous
  have hd := _hsmooth.continuous_deriv (by simp)
  have hq2 := hq.pow 2
  obtain ⟨y, hy, havg⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := (0 : ℝ)) (b := 1) (μ := volume) (f := fun t => q t ^ 2)
    hq2.continuousOn (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun _ _ => zero_le_one)
  simp only [Set.uIcc_of_le zero_le_one, mul_one, intervalIntegral.integral_const,
    sub_zero, one_smul] at hy havg
  have hder (t : ℝ) : HasDerivAt (fun u => q u ^ 2) (2 * q t * deriv q t) t := by
    simpa using ((_hsmooth.differentiable (by simp) t).hasDerivAt.fun_pow 2)
  have hp : Continuous (fun t => 2 * q t * deriv q t) := (continuous_const.mul hq).mul hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := y) (b := z) (fun t _ => hder t) (hp.intervalIntegrable y z)
  have hsub : Ι y z ⊆ Ioc (0 : ℝ) 1 :=
    Ioc_subset_Ioc (le_min hy.1 hz.1) (max_le hy.2 hz.2.le)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ := volume) (a := y) (b := z) (f := fun t => 2 * q t * deriv q t)
  have hmono := setIntegral_mono_set (μ := volume) (hp.norm.intervalIntegrable (0 : ℝ) 1).1
    (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE
  have hLp (f : ℝ → ℝ) (hf : Continuous f) :
      MemLp (fun t => |f t|) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hf.abs.aestronglyMeasurable).2
      ((hf.abs.pow 2).intervalIntegrable 0 1).1
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ fun t => abs_nonneg (q t))
    (ae_of_all _ fun t => abs_nonneg (deriv q t)) (by simpa using hLp q hq)
    (by simpa using hLp (deriv q) hd)
  have hdiff := hnorm.trans hmono
  rw [hftc] at hdiff
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
    mul_assoc, integral_const_mul] at hdiff
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
  rw [← havg] at hdiff
  simp only [hx, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hdiff ⊢
  linarith only [(le_abs_self _).trans hdiff, hcs]

end KdV.Stage5
