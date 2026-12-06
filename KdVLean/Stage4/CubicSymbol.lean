import KdVLean.Stage4.LaplaceParameters
import KdVLean.Stage4.QuarticSymbolLimit

noncomputable section
open KdV MeasureTheory Set Real
namespace KdV.Stage4

def cycleVariance (ξ : Fin 2 → ℝ) (t : ℝ×ℝ) : ℝ :=
  (1-t.1-t.2)*t.1*(ξ 0)^2 + t.1*t.2*(ξ 1)^2 + (1-t.1-t.2)*t.2*(ξ 0+ξ 1)^2

theorem variance_nonneg (ξ : Fin 2 → ℝ) {t : ℝ×ℝ} (ht : t∈cubicSimplex) :
    0 ≤ cycleVariance ξ t := by
  obtain ⟨hx,hy,hs⟩ := ht
  have h : 0≤1-t.1-t.2 := by linarith
  unfold cycleVariance
  positivity

theorem variance_integral (ξ : Fin 2 → ℝ) :
    (∫ t in cubicSimplex, cycleVariance ξ t) = ((ξ 0)^2+(ξ 1)^2+(ξ 0+ξ 1)^2)/24 := by
  have hi (f : ℝ×ℝ → ℝ) (hf : Continuous f) : IntegrableOn f cubicSimplex :=
    hf.continuousOn.integrableOn_compact compact_cubicSimplex
  unfold cycleVariance
  rw [integral_add (hi (fun t => (1-t.1-t.2)*t.1*(ξ 0)^2+t.1*t.2*(ξ 1)^2) (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi (fun t => (1-t.1-t.2)*t.1*(ξ 0)^2) (by fun_prop)) (hi _ (by fun_prop)),
    integral_mul_const,integral_mul_const,integral_mul_const,cubic_simplex_moments.2.1,cubic_simplex_moments.2.2.1,
      cubic_simplex_moments.2.2.2]
  ring

theorem cubic_cauchy_integral {A : ℝ} (hA : 0<A) (s : ℝ) :
    (∫ p : ℝ, (((p-s)^2+A)^3)⁻¹) = (3*π/8)*A^(-(5:ℝ)/2) := by
  rw [integral_sub_right_eq_self (f:=fun p : ℝ => ((p^2+A)^3)⁻¹)]
  let b := sqrt A
  have hb : 0<b := sqrt_pos.mpr hA
  have hsq : b^2=A := sq_sqrt hA.le
  have hscale := Measure.integral_comp_mul_left (fun p : ℝ => ((p^2+A)^3)⁻¹) b
  rw [abs_of_pos (inv_pos.mpr hb),smul_eq_mul] at hscale
  have hfac (z : ℝ) : ((((b*z)^2+A)^3)⁻¹) = (b^6)⁻¹*((1+z^2)⁻¹)^3 := by
    rw [← hsq, inv_pow, ← mul_inv]
    congr 1
    ring
  simp_rw [hfac] at hscale
  rw [integral_const_mul,unit_resolvent_moments.1] at hscale
  have hpow : A^(-(5:ℝ)/2) = (b^5)⁻¹ := by
    rw [show -(5:ℝ)/2 = -(1/2*5) by ring,Real.rpow_neg hA.le,Real.rpow_mul hA.le,← sqrt_eq_rpow]
    norm_cast
  rw [hpow]
  field_simp at hscale ⊢
  nlinarith

private def cubicF (κ : ℝ) (ξ : Fin 2 → ℝ) (z : ℝ×(ℝ×ℝ)) :=
  ((baryWeight (z.1^2+κ^2) ((z.1-ξ 0)^2+κ^2) ((z.1-(ξ 0+ξ 1))^2+κ^2) z.2)^3)⁻¹

theorem cubic_symbol_formula {κ : ℝ} (hκ : 0<κ) (ξ : Fin 2 → ℝ) :
    fourierJ κ ξ = (3*π/4)*∫ t in cubicSimplex, (κ^2+cycleVariance ξ t)^(-(5:ℝ)/2) := by
  let F := cubicF κ ξ
  have he (p : ℝ) : cycleWeight κ ξ p = 2*∫ t in cubicSimplex, F (p,t) := by
    have hp := feynman_parameters (a:=p^2+κ^2) (b:=(p-ξ 0)^2+κ^2) (c:=(p-(ξ 0+ξ 1))^2+κ^2)
      (by positivity) (by positivity) (by positivity)
    dsimp only [F,cubicF]
    rw [← hp]
    simp [cycleWeight,Fin.prod_univ_succ,Fin.partialSum_succ,Fin.partialSum_zero,mul_assoc]
  have hpos (p : ℝ) (t : ℝ×ℝ) (ht : t ∈ cubicSimplex) : 0 < F (p,t) := by
    unfold F cubicF
    exact inv_pos.mpr (pow_pos (baryWeight_pos (by positivity) (by positivity) (by positivity) ht) _)
  have hpoint (p : ℝ) : IntegrableOn (fun t => F (p,t)) cubicSimplex := by
    apply ContinuousOn.integrableOn_compact compact_cubicSimplex
    apply ContinuousOn.inv₀
    · unfold baryWeight; fun_prop
    · intro t ht; exact (pow_pos (baryWeight_pos (by positivity) (by positivity) (by positivity) ht) _).ne'
  have hmeas : Measurable F := by unfold F cubicF baryWeight; fun_prop
  have hi : Integrable F (volume.prod (volume.restrict cubicSimplex)) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ hpoint,?_⟩
    apply ((fourierJ_bounds hκ ξ).1.div_const 2).congr
    filter_upwards [] with p
    rw [he]
    have hnorm : (∫ t in cubicSimplex, ‖F (p,t)‖) = ∫ t in cubicSimplex, F (p,t) :=
      setIntegral_congr_fun closed_cubicSimplex.measurableSet fun t ht => Real.norm_of_nonneg (hpos p t ht).le
    rw [hnorm]; ring
  have hinner (t : ℝ×ℝ) (ht : t∈cubicSimplex) :
      (∫ p : ℝ, F (p,t)) = (3*π/8)*(κ^2+cycleVariance ξ t)^(-(5:ℝ)/2) := by
    rw [← cubic_cauchy_integral (add_pos_of_pos_of_nonneg (sq_pos_of_pos hκ) (variance_nonneg ξ ht))
      (t.1*ξ 0+t.2*(ξ 0+ξ 1))]
    congr 1; funext p
    unfold F cubicF baryWeight cycleVariance
    congr 2 <;> ring
  calc
    _ = 2* ∫ p : ℝ, ∫ t in cubicSimplex, F (p,t) := by
      unfold fourierJ; simp_rw [he]; rw [integral_const_mul]
    _ = 2* ∫ t in cubicSimplex, ∫ p : ℝ, F (p,t) := by
      rw [← integral_prod _ hi,integral_prod_symm _ hi]
    _ = _ := by rw [setIntegral_congr_fun closed_cubicSimplex.measurableSet hinner,integral_const_mul]; ring

end KdV.Stage4
