import KdVLean.Stage4.FourierCycle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Filter
namespace KdV.Stage4

def cubicSimplex : Set (ℝ×ℝ) := {t | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1+t.2 ≤ 1}
theorem closed_cubicSimplex : IsClosed cubicSimplex :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem compact_cubicSimplex : IsCompact cubicSimplex := by
  apply (isCompact_Icc (a:=((0,0):ℝ×ℝ)) (b:=(1,1))).of_isClosed_subset closed_cubicSimplex
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x+y ≤ 1 at hxy
  exact ⟨⟨hx,hy⟩,⟨show x≤1 by linarith,show y≤1 by linarith⟩⟩

theorem simplex_integral (f : ℝ×ℝ → ℝ) (hi : IntegrableOn f cubicSimplex) :
    (∫ z in cubicSimplex, f z) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), f (x,y) := by
  have hm := closed_cubicSimplex.measurableSet
  have hF := hi.integrable_indicator hm
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _ hF]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with y
    have he : (x,y) ∈ cubicSimplex ↔ y ∈ Icc 0 (1-x) := by
      change (0≤x ∧ 0≤y ∧ x+y≤1) ↔ (0≤y ∧ y≤1-x)
      constructor <;> rintro h <;> exact ⟨by grind [hx.1],by grind [hx.1]⟩
    by_cases hy : y ∈ Icc 0 (1-x) <;> simp only [indicator, he, hy, ↓reduceIte]
  · rw [indicator_of_notMem hx]
    have he (y : ℝ) : (x,y) ∉ cubicSimplex := by
      rintro ⟨h₁,h₂,h₃⟩
      change 0 ≤ y at h₂
      change x+y ≤ 1 at h₃
      exact hx ⟨h₁,by linarith⟩
    simp only [indicator_of_notMem (he _),integral_zero]

private theorem moments_using (f : ℝ×ℝ → ℝ) (hf : Continuous f) :
    (∫ z in cubicSimplex, f z) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), f (x,y) :=
  simplex_integral f (hf.continuousOn.integrableOn_compact compact_cubicSimplex)

theorem cubic_simplex_moments :
    (∫ _ in cubicSimplex, (1:ℝ)) = 1/2 ∧
    (∫ t in cubicSimplex, (1-t.1-t.2)*t.1) = 1/24 ∧
    (∫ t in cubicSimplex, t.1*t.2) = 1/24 ∧
    (∫ t in cubicSimplex, (1-t.1-t.2)*t.2) = 1/24 := by
  have h0 := moments_using (fun _ => (1:ℝ)) continuous_const
  have h01 := moments_using (fun t => (1-t.1-t.2)*t.1) (by fun_prop)
  have h12 := moments_using (fun t => t.1*t.2) (by fun_prop)
  have h02 := moments_using (fun t => (1-t.1-t.2)*t.2) (by fun_prop)
  have intPoly (n : ℕ) : (∫ x in (0:ℝ)..1, x^n) = 1/(n+1:ℕ) := by simp [integral_pow]
  rw [h0,h01,h12,h02]
  have hfirst (x : ℝ) : (∫ y in (0:ℝ)..(1-x), (1-x-y)*x) = (x-2*x^2+x^3)/2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f:=fun _ : ℝ => 1-x) (g:=fun t : ℝ => t) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]; ring
  have hmid (x : ℝ) : (∫ y in (0:ℝ)..(1-x), x*y) = (x-2*x^2+x^3)/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]; ring
  have hlast (x : ℝ) : (∫ y in (0:ℝ)..(1-x), (1-x-y)*y) = (1-3*x+3*x^2-x^3)/6 := by
    rw [show (fun y : ℝ => (1-x-y)*y) = (fun y => (1-x)*y-y^2) by funext y; ring]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,integral_id,integral_pow]
    ring
  simp only [hfirst,hmid,hlast,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  have hi (f : ℝ→ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hA : (∫ x in (0:ℝ)..1, 1-x) = 1/2 := by
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => 1) (g:=fun t : ℝ => t) intervalIntegrable_const (hi _ continuous_id),
      intervalIntegral.integral_const,integral_id]; norm_num
  have hB : (∫ x in (0:ℝ)..1, (x-2*x^2+x^3)/2) = 1/24 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hi (fun x => x-2*x^2) (by fun_prop)) (hi (fun x => x^3) (by fun_prop)),
      intervalIntegral.integral_sub (hi (fun x => x) continuous_id) (hi (fun x => 2*x^2) (by fun_prop)),intervalIntegral.integral_const_mul,integral_id,intPoly,intPoly]; norm_num
  have hC : (∫ x in (0:ℝ)..1, (1-3*x+3*x^2-x^3)/6) = 1/24 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hi (fun x => 1-3*x+3*x^2) (by fun_prop)) (hi (fun x => x^3) (by fun_prop)),
      intervalIntegral.integral_add (hi (fun x => 1-3*x) (by fun_prop)) (hi (fun x => 3*x^2) (by fun_prop)),
      intervalIntegral.integral_sub (f:=fun _ : ℝ => 1) intervalIntegrable_const (hi (fun x => 3*x) (by fun_prop)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,intPoly,intPoly,intervalIntegral.integral_const]; norm_num
  exact ⟨hA,hB,hB,hC⟩

end KdV.Stage4
