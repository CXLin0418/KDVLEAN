import KdVLean.AlphaHighEnergyCycles
import KdVLean.AlphaPartialSumLimit
import KdVLean.OperatorIdeals.TracePolynomial

/-! Real affine differentiation of each legal, finite trace polynomial. -/
noncomputable section
open MeasureTheory
namespace KdV
open Stage4 OperatorIdeals

theorem stage4_trace_line_hasDerivAt (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (n : ℕ) :
    HasDerivAt (fun e : ℝ => T κ hκ (q+e • v) (n+2) (q+e • v))
      (((n+2:ℕ):ℝ)*T κ hκ q (n+2) v) 0 := by
  let a := schwartzToHMinusOne q
  let b := schwartzToHMinusOne v
  have line : HasDerivAt (fun e : ℝ => a + e • b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  have hd := (alphaTerm_hasFDerivAt κ hκ n (a+(0:ℝ) • b)).comp_hasDerivAt 0 line
  simp only [zero_smul,add_zero] at hd
  have hs : HasDerivAt (fun e : ℝ => alphaTerm κ hκ n (schwartzToHMinusOne (q+e • v)))
      ((-1:ℝ)^(n+2)*T κ hκ q (n+2) v) 0 := by
    simpa only [a,b,map_add,map_smul,Function.comp_def,alphaTermDifferential_schwartz] using hd
  let L : ℝ := ((n+2:ℕ):ℝ)
  let sign := (-1:ℝ)^(n+2)
  have hv (p : Profile) : alphaTerm κ hκ n (schwartzToHMinusOne p) =
      (sign/L)*T κ hκ p (n+2) p := rfl
  have hsign : sign ≠ 0 := pow_ne_zero _ (by norm_num)
  have hL : L ≠ 0 := by dsimp [L]; positivity
  have scaled := hs.const_mul (L/sign)
  simp_rw [hv] at scaled
  convert scaled using 1
  · funext e
    change _ = L/sign*((sign/L)*_)
    field_simp
  · change L*_ = L/sign*(sign*_)
    field_simp

end KdV
