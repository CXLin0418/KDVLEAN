import KdVLean.Stage4.CubicSignedMoment
import KdVLean.Stage4.CubicTraceDifference

noncomputable section
open MeasureTheory Filter Real KdV.Stage4
open scoped Topology
namespace KdV

/-- The signed degree-three coefficient, obtained by dominated convergence on the frequency plane. -/
theorem stage4_cubic_signed_limit (q : Profile) :
    Tendsto (fun κ : ℝ => if hκ : 0<κ then
      κ^7*(T κ hκ q 3 q - 3*(∫ x : ℝ,q x^3)/(16*κ^5)) else 0)
      atTop (𝓝 (C 3 1 q)) := by
  let f := frequencyProduct (d:=2) q
  let K := 5*π/64
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop (α:=ℝ))
    (F:=fun κ ξ => ((κ^7:ℝ):ℂ)*cubicDelta κ q ξ)
    (f:=fun ξ => (-K:ℂ)*((cubicSquares ξ:ℂ)*f ξ))
    (fun ξ => K*(cubicSquares ξ*‖f ξ‖))
    ((eventually_gt_atTop (0:ℝ)).mono fun κ hk => ((cubic_delta_integrable hk q).const_mul _).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun κ hk => ae_of_all _ fun ξ => by
      rw [norm_mul,cubicDelta,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos hk 7)]
      change κ^7*(|fourierJ κ ξ-3*π/(8*κ^5)| * ‖f ξ‖) ≤ _
      have h0 := cubic_symbol_difference hk ξ
      calc
        _ ≤ κ^7*((5*π/(64*κ^7)*cubicSquares ξ)*‖f ξ‖) := by gcongr;exact h0
        _ = _ := by dsimp [K];field_simp <;> ring)
    ((cubic_frequency_bound q).1.const_mul K)
    (ae_of_all _ fun ξ => by
      have hs := (Complex.continuous_ofReal.continuousAt.tendsto.comp (cubic_symbol_signed_limit ξ)).mul_const (f ξ)
      simpa [K,cubicDelta,f,cubicSquares,Complex.ofReal_mul,mul_assoc,Function.comp_def] using hs)
  have hz := hh.const_mul ((cubicFourierConstant^3:ℝ):ℂ)
  let F (κ : ℝ) : ℝ := if hκ : 0<κ then κ^7*(T κ hκ q 3 q - 3*(∫ x : ℝ,q x^3)/(16*κ^5)) else 0
  have h := hz.congr' (f₂:=fun κ => (F κ:ℂ)) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hk
    simp only [F,dif_pos hk,Complex.ofReal_mul,integral_const_mul]
    rw [cubic_trace_difference hk q, Complex.real_smul]
    ring)
  have hmoment := cubic_signed_moment q
  change (cubicFourierConstant:ℂ)*(∫ ξ : Fin 2 → ℝ, (cubicSquares ξ:ℂ)*f ξ) = _ at hmoment
  rw [integral_const_mul] at h
  have hconst : ((cubicFourierConstant^3:ℝ):ℂ)*((-K:ℂ)*∫ ξ : Fin 2 → ℝ,(cubicSquares ξ:ℂ)*f ξ) = (C 3 1 q:ℂ) := by
    rw [stage4_C_three_one]
    calc
      _ = ((cubicFourierConstant^2:ℝ):ℂ)*(-K:ℂ)*((cubicFourierConstant:ℂ)*∫ ξ : Fin 2 → ℝ,(cubicSquares ξ:ℂ)*f ξ) := by push_cast;ring
      _ = _ := by rw [hmoment,cubic_constant_sq];dsimp [K];push_cast;field_simp [pi_ne_zero] <;> ring
  rw [hconst] at h
  exact_mod_cast (Complex.continuous_re.tendsto _).comp h

end KdV
