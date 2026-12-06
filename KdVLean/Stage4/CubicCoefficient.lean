import KdVLean.Stage4.TracePolynomials
import KdVLean.Stage4.CycleMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! First nonlinear coefficient of the direct trace expansion from the six spatial chambers. -/
noncomputable section
open MeasureTheory Set Real
namespace KdV
open Stage4

private def cubicKernel (y z : ℝ) := Real.exp (-|y|-|y-z|-|z|)

private theorem cubicKernel_integrable (y : ℝ) : Integrable (cubicKernel y) := by
  have he := stage4_laplace_abs_integrable (c := (1:ℝ)) zero_lt_one 0
  simp only [pow_zero,one_mul] at he
  apply he.mono_nonneg (show Continuous (cubicKernel y) by unfold cubicKernel; fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun z => (Real.exp_pos _).le))
  exact ae_of_all _ fun z => Real.exp_le_exp.mpr (by linarith [abs_nonneg y,abs_nonneg (y-z)])

private theorem cubicKernel_pos_inner {y : ℝ} (hy : 0 ≤ y) :
    (∫ z : ℝ, cubicKernel y z) = (y+1)*Real.exp (-2*y) := by
  have hg := cubicKernel_integrable y
  have left : (∫ z in Iic (0:ℝ), cubicKernel y z) = Real.exp (-2*y)/2 := by
    calc
      _ = ∫ z in Iic (0:ℝ), Real.exp (-2*y)*Real.exp (2*z) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro z hz
        change z ≤ 0 at hz
        change cubicKernel y z = Real.exp (-2*y) * Real.exp (2*z)
        rw [cubicKernel,← Real.exp_add,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0 ≤ y-z),abs_of_nonpos hz]
        congr 1; ring
      _ = _ := by rw [integral_const_mul,integral_exp_mul_Iic (by norm_num : (0:ℝ)<2)]; norm_num; ring
  have mid : (∫ z in (0:ℝ)..y, cubicKernel y z) = y*Real.exp (-2*y) := by
    rw [intervalIntegral.integral_of_le hy]
    calc
      _ = ∫ _z in Ioc (0:ℝ) y, Real.exp (-2*y) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        rw [cubicKernel,abs_of_nonneg hy,abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg hz.1.le]
        congr 1; ring
      _ = _ := by simp [hy,smul_eq_mul]
  have right : (∫ z in Ioi y, cubicKernel y z) = Real.exp (-2*y)/2 := by
    calc
      _ = ∫ z in Ioi y, Real.exp (-2*z) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        change y < z at hz
        rw [cubicKernel,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr hz.le),abs_of_nonneg (hy.trans hz.le)]
        congr 1; ring
      _ = _ := by rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn,
    ← intervalIntegral.integral_interval_add_Ioi (b := y) hg.integrableOn hg.integrableOn,
    left,mid,right]
  ring

private theorem cubicKernel_inner (y : ℝ) :
    (∫ z : ℝ, cubicKernel y z) = (|y|+1)*Real.exp (-2*|y|) := by
  rcases le_total 0 y with hy | hy
  · simpa [abs_of_nonneg hy] using cubicKernel_pos_inner hy
  · rw [abs_of_nonpos hy]
    have h := cubicKernel_pos_inner (neg_nonneg.mpr hy)
    rw [← integral_neg_eq_self (cubicKernel (-y))] at h
    have hreflect (z : ℝ) : cubicKernel (-y) (-z) = cubicKernel y z := by
      simp only [cubicKernel, show -y - -z = -(y-z) by ring, abs_neg]
    simpa only [hreflect] using h


/-- For positive y, the outer and middle z-chambers each have mass a quarter.
Reflection gives the other three orderings of 0, y, z. -/
theorem stage4_cubic_chamber_masses :
    (∫ y : ℝ in Ioi 0, (1/2:ℝ) * Real.exp (-(2*y))) = 1/4 ∧
    (∫ y : ℝ in Ioi 0, y * Real.exp (-(2*y))) = 1/4 := by
  have h0 := stage4_laplace_abs_moment (c := (2:ℝ)) (by norm_num) 0
  have h1 := stage4_laplace_abs_moment (c := (2:ℝ)) (by norm_num) 1
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  rw [integral_comp_abs (f := fun t => Real.exp (-(2*t)))] at h0
  rw [integral_comp_abs (f := fun t => t * Real.exp (-(2*t)))] at h1
  norm_num at h0 h1
  rw [integral_const_mul]
  constructor <;> linarith

/-- The mass of the cubic cycle. Reflection pairs the six orderings of 0,y,z. -/
theorem stage4_cubic_cycle_mass : moment 3 0 = 3/2 := by
  let f := fun y : Fin 2 → ℝ => Real.exp (-L y)
  have hf : Integrable f := by
    simpa only [f,pow_zero,mul_one] using (stage4_cycle_moments 2 0 (by decide)).2.2.1
  change (∫ y : Fin 2 → ℝ, f y * (∑ i, |y i|)^0) = _
  simp only [pow_zero,mul_one]
  rw [integral_fin_insertNth_real 1 0 f hf]
  have hi (y : ℝ) : (∫ v : Fin 1 → ℝ, f (Fin.insertNth 0 y v)) =
      (|y|+1)*Real.exp (-(2*|y|)) := by
    rw [← neg_mul,← cubicKernel_inner]
    have hm := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
    rw [← hm.integral_comp' (fun v : Fin 1 → ℝ => f (Fin.insertNth 0 y v))]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp [f,L,vertex,Finset.sum_range_succ,cubicKernel,Fin.cons,
      MeasurableEquiv.piUnique]
    ring_nf
    change -|z| - |y-z| - |y| = -|y| - |y-z| - |z|
    ring
  simp_rw [hi,add_mul,one_mul]
  have h1 := stage4_laplace_abs_integrable (c := (2:ℝ)) (by norm_num) 1
  have h0 := stage4_laplace_abs_integrable (c := (2:ℝ)) (by norm_num) 0
  simp only [pow_one] at h1
  simp only [pow_zero,one_mul] at h0
  rw [integral_add h1 h0]
  obtain ⟨outer, middle⟩ := stage4_cubic_chamber_masses
  rw [integral_const_mul] at outer
  rw [integral_comp_abs (f := fun t => t * Real.exp (-(2*t))),
    integral_comp_abs (f := fun t => Real.exp (-(2*t)))]
  linarith

theorem stage4_C_three_zero (q : Profile) :
    C 3 0 q = (3/16 : ℝ) * ∫ x : ℝ, q x^3 := by
  have F0 (y : Fin (3-1) → ℝ) : F y q 0 = ∫ x : ℝ, q x ^ 3 := by
    simp only [F, zero_mul, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by norm_num; ring
  have hC : C 3 0 q = (moment 3 0 * ∫ x : ℝ, q x^3)/8 := by
    simp only [C,Nat.mul_zero,iteratedDeriv_zero,F0,integral_mul_const,
      moment,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one]
    norm_num
  rw [hC, stage4_cubic_cycle_mass]
  ring

/-- The cubic correction at the first nontrivial Hamiltonian order. -/
theorem stage4_P_one : ∀ q : Profile, P 1 q = 2 * ∫ x : ℝ, q x ^ 3 := by
  intro q
  have h := stage4_P_normalized 1 q
  norm_num [Finset.Icc_self] at h
  rw [stage4_C_three_zero] at h
  linarith

theorem stage4_H_one (q : Profile) : H 1 q = 2 * hamiltonian (schwartzToHOne q) := by
  have hs : Integrable (fun x : ℝ => (deriv (q : ℝ → ℝ) x)^2) := by
    simpa only [sq, schwartz_deriv_apply, schwartz_mul_apply] using
      schwartz_mul_integrable (schwartz_deriv q) (schwartz_deriv q)
  have hc : Integrable (fun x : ℝ => q x ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul, schwartz_mul_apply] using
      schwartz_mul_integrable (schwartz_mul q q) q
  rw [H, stage4_P_one, hamiltonian_schwartz, integral_add (hs.const_mul _) hc, integral_const_mul]
  simp only [Q, iteratedDeriv_one]
  ring

theorem stage4_order_one_coefficients :
  moment 3 0 = 3/2 ∧ ∀ q : Profile,
    C 3 0 q = (3/16 : ℝ) * (∫ x : ℝ, q x ^ 3) ∧
    H 1 q = 2 * hamiltonian (schwartzToHOne q) :=
  ⟨stage4_cubic_cycle_mass, fun q => ⟨stage4_C_three_zero q, stage4_H_one q⟩⟩

end KdV
