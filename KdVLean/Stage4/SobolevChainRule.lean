import KdVLean.Stage4.SobolevPolynomialExtensions
import KdVLean.AlphaHighEnergyDifferential

/-! Conservation by the actual Sobolev chain rule under the additional time derivative. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace KdV
open Stage4

theorem stage4_H_conserved_of_higher_derivative :
  ∀ (m : ℕ) (u : ℝ → Profile), IsSchwartzSolution univ u →
    (∀ t : ℝ, HasDerivAt (fun r : ℝ => schwartzToSobolevReal (m:ℝ) (u r))
      (schwartzToSobolevReal (m:ℝ) (schwartzKdVVelocity (u t))) t) →
    ∀ t : ℝ, H m (u t) = H m (u 0) := by
  intro m u _hu htime t
  obtain ⟨_,_,_,_,hH,hsmooth⟩ := stage4_sobolev_polynomial_extensions
  obtain ⟨terms,agree⟩ := hH m
  let F := evalSobTerms terms
  let e := schwartzToSobolevReal (m:ℝ)
  have hF : Differentiable ℝ F := (hsmooth _ terms).differentiable (by simp)
  have zero (q : Profile) : fderiv ℝ F (e q) (e (schwartzKdVVelocity q)) = 0 := by
    let v := schwartzKdVVelocity q
    have line : HasDerivAt (fun a : ℝ => e (q+a • v)) (e v) 0 := by
      simp only [map_add,map_smul]
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e v)).const_add (e q)
    have outer : HasFDerivAt F (fderiv ℝ F (e q)) (e (q+(0:ℝ) • v)) := by simpa using (hF (e q)).hasFDerivAt
    have comp := hasDerivAt_functional_along_curve line outer
    have he (a : ℝ) : F (e (q+a • v)) = H m (q+a • v) := agree _
    simp_rw [he] at comp
    exact comp.unique (stage4_profile_bracket m q)
  have h := conserved_of_differential_vanishes (I:=univ) isOpen_univ isPreconnected_univ
    (q:=fun r => e (u r)) (qdot:=fun r => e (schwartzKdVVelocity (u r)))
    (F:=F) (DF:=fderiv ℝ F) (fun r _ => htime r) (fun r _ => (hF _).hasFDerivAt)
    (fun r _ => zero (u r)) (t:=t) (mem_univ _) (mem_univ _)
  exact (agree (u t)).symm.trans (h.trans (agree (u 0)))

end KdV
