import KdVLean.Stage4.CubicFrequencyBound
import KdVLean.Stage4.CubicSecondCoefficient
import KdVLean.SchwartzFourier

noncomputable section
open MeasureTheory Real
namespace KdV.Stage4
private abbrev cF := (sqrt (2*π))⁻¹

theorem cubic_mixed_inversion (a b c : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, a x*b x*c x) = cF • ∫ z : ℝ×ℝ,
      tri (angularFourierSchwartz a) (angularFourierSchwartz b) (angularFourierSchwartz c) z := by
  let prod (u v : SchwartzMap ℝ ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u v
  let f := angularFourierSchwartz a
  let g := angularFourierSchwartz b
  let h := angularFourierSchwartz c
  have hi := tri_integrable (f:=f) (g:=g) (h:=h) f.integrable g.integrable f.continuous g.continuous h.continuous
    h.toBoundedContinuousFunction.norm_coe_le_norm
  have hh := angularFourierSchwartz_mul (prod c b) a 0
  rw [angularFourierSchwartz_eq_integral] at hh
  have hpoint (x : ℝ) : angularFourierSchwartz (prod c b) (0-x) * angularFourierSchwartz a x =
      cF • ∫ y : ℝ, tri f g h (x,y) := by
    rw [angularFourierSchwartz_mul,smul_mul_assoc, ← integral_mul_const]
    congr 1
    congr 1; funext y
    change h (0-x-y)*g y*f x = f x*g y*h (-(x+y))
    rw [show 0-x-y = -(x+y) by ring];ring
  simp_rw [hpoint] at hh
  simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,integral_smul] at hh
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  apply (smul_right_injective ℂ (by positivity : cF≠0))
  convert hh using 2
  congr 1;funext x
  change a x*b x*c x = c x*b x*a x
  ring

theorem cubic_signed_moment (q : Profile) :
    cF • (∫ ξ : Fin 2 → ℝ, (cubicSquares ξ : ℂ)*frequencyProduct q ξ) =
      (6:ℂ)*(∫ x : ℝ, q x*(deriv (q:ℝ→ℝ) x)^2 : ℝ) := by
  let a := schwartzComplexify q
  let b := -(SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ a))
  let f := angularFourierSchwartz a
  let g := angularFourierSchwartz b
  have hg (x : ℝ) : g x = (x:ℂ)^2*f x := by
    change angularFourierSchwartz (-(SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ a))) x = _
    simp only [map_neg,SchwartzMap.neg_apply,angularFourierSchwartz_deriv]
    calc
      -(Complex.I*(x:ℂ)*(Complex.I*x*f x)) = -(Complex.I^2)*(x:ℂ)^2*f x := by ring
      _ = _ := by simp
  have hi (u v w : SchwartzMap ℝ ℂ) : Integrable (tri (u : ℝ→ℂ) v w) :=
    tri_integrable u.integrable v.integrable u.continuous v.continuous w.continuous w.toBoundedContinuousFunction.norm_coe_le_norm
  let E : (ℝ×ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have he : MeasurePreserving E := (volume_preserving_finTwoArrow ℝ).symm
  have hsplit : (∫ ξ : Fin 2 → ℝ, (cubicSquares ξ : ℂ)*frequencyProduct q ξ) =
      3*(∫ z,tri f f g z) := by
    rw [← he.integral_comp' (fun ξ => (cubicSquares ξ : ℂ)*frequencyProduct q ξ)]
    have hx (z : ℝ×ℝ) : (cubicSquares (E z) : ℂ)*frequencyProduct q (E z) =
        tri g f f z + tri f g f z + tri f f g z := by
      change _ = g z.1*f z.2*f (-(z.1+z.2)) + f z.1*g z.2*f (-(z.1+z.2)) + f z.1*f z.2*g (-(z.1+z.2))
      simp only [hg,E,cubicSquares,frequencyProduct,Fin.prod_univ_two,Fin.sum_univ_two]
      change (((z.1^2+z.2^2+(z.1+z.2)^2:ℝ):ℂ)*(f z.1*f z.2*f (-(z.1+z.2)))) = _
      push_cast;ring
    simp_rw [hx]
    rw [integral_add (f:=fun z => tri g f f z+tri f g f z) ((hi g f f).add (hi f g f)) (hi f f g),integral_add (hi g f f) (hi f g f),
      tri_swap12 g f f,tri_swap23 f g f];ring
  have hsp (x : ℝ) : b x = -((iteratedDeriv 2 (q:ℝ→ℝ) x : ℝ) : ℂ) := by
    change -(SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (schwartzComplexify q)) x) = _
    rw [← schwartzComplexify_deriv,← schwartzComplexify_deriv,show 2 = 1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one]
    rfl
  have hh := cubic_mixed_inversion a a b
  change (∫ x : ℝ,(q x:ℂ)*q x*b x) = cF • ∫ z,tri f f g z at hh
  simp_rw [hsp] at hh
  rw [hsplit,← mul_smul_comm,← hh]
  calc
    (3:ℂ)*(∫ x : ℝ, (q x:ℂ)*q x*(-((iteratedDeriv 2 (q:ℝ→ℝ) x : ℝ) : ℂ))) =
        3*(∫ x : ℝ, ((-((q x)^2*iteratedDeriv 2 (q:ℝ→ℝ) x) : ℝ):ℂ)) := by
      congr 1; congr 1; funext x;push_cast;ring
    _ = _ := by rw [integral_complex_ofReal,integral_neg,cubic_spatial_ibp];push_cast;ring

end KdV.Stage4
