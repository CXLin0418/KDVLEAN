import KdVLean.Stage4.MixedTraceLine
import KdVLean.Stage4.MixedCycleSpatial

open MeasureTheory Finset Set
open scoped ContDiff
noncomputable section
namespace KdV
open Stage4

/-- Differentiate the rescaled cycle on the real Schwartz profile line. -/
theorem stage4_profile_mixed_cycle (n : ℕ) (q v : Profile) (κ : ℝ) (hκ : 0 < κ) :
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y)*mixedF y q v κ⁻¹) ∧
    ((n+2:ℕ):ℝ)*T κ hκ q (n+2) v =
      (∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*mixedF y q v κ⁻¹) /
        ((2:ℝ)^(n+2)*κ^(2*n+3)) := by
  have hw := weighted_profile_line (Nat.succ_pos n) q v 0 κ⁻¹
  simp only [iteratedDeriv_zero] at hw
  have hs := hw.div_const ((2:ℝ)^(n+2)*κ^(2*n+3))
  have he (e : ℝ) := (stage4_rescaled_cycle κ hκ (q+e • v) n).2
  have hol := stage4_trace_line_hasDerivAt κ hκ q v n
  simp_rw [he] at hol
  exact ⟨by simpa only [iteratedDeriv_zero] using mixed_weighted_integrable (Nat.succ_pos n) q v 0 κ⁻¹,
    hol.unique hs⟩

theorem mixed_pointwise {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (κ : ℝ) (J : ℕ) :
    mixedF y q v κ⁻¹ = (∑ j ∈ Finset.range (2*J+2), iteratedDeriv j (mixedF y q v) 0 /
      ((j.factorial:ℝ)*κ^j)) + mixedTaylorR y q v κ J :=
  stage4_scalar_taylor_integral (mixedF y q v) (mixed_smooth y q v) κ (2*J+1)

private theorem unit_taylor_weight (m : ℕ) :
    (∫ θ in (0:ℝ)..1, (1-θ)^m) = ((m:ℝ)+1)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m) 1]
  simp [integral_pow, one_div]

/-- Bound the explicit integral remainder before integrating the exponential in y. -/
theorem mixed_pointwise_error {d : ℕ} (y : Fin d → ℝ) (q v : Profile)
    (κ : ℝ) (hκ : 0 < κ) (J : ℕ) :
    |mixedTaylorR y q v κ J| ≤
      mixedV (d+1) (2*J+2) q v * (∑ i, |y i|)^(2*J+2) /
        (((2*J+2).factorial:ℝ)*κ^(2*J+2)) := by
  let m := 2*J+1
  let D := mixedV (d+1) (m+1) q v*(∑ i, |y i|)^(m+1)
  let g := fun θ : ℝ => (1-θ)^m * iteratedDeriv (m+1) (mixedF y q v) (θ/κ)
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
    (((contDiff_infty.mp (mixed_smooth y q v) (m+1)).continuous_iteratedDeriv' (m+1)).comp
      (continuous_id.div_const κ))
  have hw : Continuous (fun θ : ℝ => (1-θ)^m*D) := by fun_prop
  have hab : |∫ θ in (0:ℝ)..1, g θ| ≤ (m+1:ℝ)⁻¹ * D := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..1, |g θ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, (1-θ)^m*D := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable ..) (hw.intervalIntegrable ..)
        intro θ hθ
        rw [show |g θ| = (1-θ)^m * |iteratedDeriv (m+1) (mixedF y q v) (θ/κ)| by
          dsimp only [g]; rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ.2) _)]]
        exact mul_le_mul_of_nonneg_left (abs_mixed_jet y q v (m+1) (θ/κ))
          (pow_nonneg (sub_nonneg.mpr hθ.2) _)
      _ = _ := by rw [intervalIntegral.integral_mul_const,unit_taylor_weight]
  change |κ⁻¹^(m+1)/(m.factorial:ℝ)*(∫ θ in (0:ℝ)..1,g θ)| ≤ D / _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))).trans_eq
  change _ = D/(((m+1).factorial:ℝ)*κ^(m+1))
  have factorial_scale (j : ℕ) (X : ℝ) : κ⁻¹^(j+1)/(j.factorial:ℝ)*(((j:ℝ)+1)⁻¹*X) =
      X / (((j+1).factorial:ℝ)*κ^(j+1)) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  exact factorial_scale m D
end KdV

open MeasureTheory Finset
open scoped ContDiff
namespace KdV
open Stage4

private theorem sum_even_cycle_orders (v : ℕ → ℝ) (hv : ∀ i, v (2*i+1) = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), v j) = ∑ r ∈ Finset.range m, v (2*r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,sum_range_succ,sum_range_succ,hv,ih,sum_range_succ,add_zero]

private theorem mixed_integrated_remainder (n J : ℕ) (q v : Profile) (κ : ℝ) (hκ : 0 < κ) :
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y) * mixedTaylorR y q v κ J) ∧
    ((((n+2:ℕ):ℝ)*T κ hκ q (n+2) v) - (∑ r ∈ Finset.range (J+1), deriv (fun e : ℝ => C (n+2) r (q+e • v)) 0 / κ^(2*n+3+2*r)) =
      (∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * mixedTaylorR y q v κ J) /
        ((2:ℝ)^(n+2)*κ^(2*n+3))) := by
  let d := n+1
  let m := J+1
  let a := fun (j : ℕ) (y : Fin d → ℝ) => (Real.exp (-L y) * iteratedDeriv j (mixedF y q v) 0) /
    ((j.factorial:ℝ)*κ^j)
  let r := fun y : Fin d → ℝ => Real.exp (-L y)*mixedTaylorR y q v κ J
  let w := fun j => ∫ y : Fin d → ℝ, a j y
  let f := fun y : Fin d → ℝ => Real.exp (-L y)*mixedF y q v κ⁻¹
  let den := (2:ℝ)^(n+2)*κ^(2*n+3)
  have ha (j : ℕ) : Integrable (a j) := (mixed_weighted_integrable (Nat.succ_pos n) q v j 0).div_const _
  have hs := integrable_finsetSum (Finset.range (2*m)) (fun j _ => ha j)
  have res := stage4_profile_mixed_cycle n q v κ hκ
  have hf : Integrable f := res.1
  have hj (y : Fin d → ℝ) : f y = (∑ j ∈ Finset.range (2*m), a j y) + r y := by
    unfold f
    rw [mixed_pointwise y q v κ J,mul_add,mul_sum]
    congr 1
    rw [show 2*m=2*J+2 by dsimp [m]; omega]
    apply sum_congr rfl
    intro j _
    dsimp [a]; ring
  have hr : Integrable r := (hf.sub hs).congr (ae_of_all _ fun y => by
    change f y - _ = r y; rw [hj]; ring)
  refine ⟨hr,?_⟩
  have hval : (∫ y, f y) = (∑ j ∈ Finset.range (2*m), w j) + ∫ y, r y := by
    simp_rw [hj]
    rw [integral_add hs hr,integral_finsetSum _ (fun j _ => ha j)]
  have hodd (i : ℕ) : w (2*i+1) = 0 := by
    dsimp only [w,a]
    rw [integral_div,mixed_odd_integral (Nat.succ_pos n) q v _ ⟨i,by omega⟩,zero_div]
  have hev (i : ℕ) : w (2*i)/den = deriv (fun e : ℝ => C (n+2) i (q+e • v)) 0 / κ^(2*n+3+2*i) := by
    rw [(C_line n i q v).deriv]
    dsimp only [w,a,den]
    rw [integral_div]
    let V := ∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv (2*i) (mixedF y q v) 0
    change V/(((2*i).factorial:ℝ)*κ^(2*i))/((2:ℝ)^(n+2)*κ^(2*n+3)) =
      V/((2:ℝ)^(n+2)*((2*i).factorial:ℝ))/κ^(2*n+3+2*i)
    rw [pow_add κ (2*n+3)]
    ring
  change (((n+2:ℕ):ℝ)*T κ hκ q (n+2) v) - _ = (∫ y, r y)/den
  rw [res.2]
  change (∫ y, f y)/den - _ = _
  rw [hval, sum_even_cycle_orders w hodd m,add_div,sum_div]
  simp_rw [hev]
  ring

private lemma mixed_integrated_error (n J : ℕ) (q v : Profile) (κ : ℝ) (hκ : 0 < κ) :
    |(∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * mixedTaylorR y q v κ J) /
      ((2:ℝ)^(n+2)*κ^(2*n+3))| ≤
      mixedV (n+2) (2*J+2) q v * moment (n+2) (2*J+2) /
        ((2:ℝ)^(n+2) * ((2*J+2).factorial : ℝ) * κ^(2*n+3+(2*J+2))) := by
  let k := 2*J+2
  let D := mixedV (n+2) k q v
  let E := D/((k.factorial:ℝ)*κ^k)
  let g := fun y : Fin (n+1) → ℝ => Real.exp (-L y) * (∑ i, |y i|)^k
  let r := fun y : Fin (n+1) → ℝ => Real.exp (-L y)*mixedTaylorR y q v κ J
  have hg : Integrable g := (stage4_cycle_moments (n+1) k (by omega)).2.2.1
  have hr : Integrable r := (mixed_integrated_remainder n J q v κ hκ).1
  have hb (y : Fin (n+1) → ℝ) : ‖r y‖ ≤ E * g y := by
    rw [Real.norm_eq_abs,show |r y| = Real.exp (-L y)*|mixedTaylorR y q v κ J| by
      dsimp only [r]; rw [abs_mul,abs_of_pos (Real.exp_pos _)]]
    apply (mul_le_mul_of_nonneg_left (mixed_pointwise_error y q v κ hκ J) (Real.exp_nonneg _)).trans_eq
    dsimp only [g,E,D,k]
    ring
  have h := (norm_integral_le_integral_norm r).trans (integral_mono hr.norm (hg.const_mul E) hb)
  rw [integral_const_mul,Real.norm_eq_abs] at h
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(n+2)*κ^(2*n+3))]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(n+2)*κ^(2*n+3))).trans_eq
  change (D/((k.factorial:ℝ)*κ^k) * moment (n+2) k) / _ = D*moment (n+2) k / _
  rw [pow_add κ (2*n+3)]
  ring

theorem stage4_mixed_cycle_taylor :
  ∀ (n J : ℕ) (q v : Profile) (κ : ℝ) (hκ : 0 < κ),
    let ℓ := n+2
    let k := 2*J+2
    let dT := (ℓ:ℝ)*T κ hκ q ℓ v
    HasDerivAt (fun e : ℝ => T κ hκ (q+e • v) ℓ (q+e • v)) dT 0 ∧
    (Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y)*mixedF y q v κ⁻¹) ∧
      dT = (∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*mixedF y q v κ⁻¹) /
        ((2:ℝ)^ℓ*κ^(2*n+3))) ∧
    (∀ (y : Fin (n+1) → ℝ) (z : ℝ),
      HasDerivAt (fun e : ℝ => F y (q+e • v) z) (mixedF y q v z) 0 ∧
      ContDiff ℝ ∞ (mixedF y q v) ∧ ∀ i : ℕ,
        |iteratedDeriv i (mixedF y q v) z| ≤ mixedV ℓ i q v*(∑ a, |y a|)^i) ∧
    (∀ i : ℕ, Integrable (fun y : Fin (n+1) → ℝ =>
      Real.exp (-L y)*iteratedDeriv i (mixedF y q v) 0)) ∧
    (∀ r : ℕ, (∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*iteratedDeriv (2*r+1)
      (mixedF y q v) 0) = 0) ∧
    (∀ r : ℕ, HasDerivAt (fun e : ℝ => C ℓ r (q+e • v))
      ((∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*iteratedDeriv (2*r) (mixedF y q v) 0) /
        ((2:ℝ)^ℓ*((2*r).factorial:ℝ))) 0) ∧
    (∀ y : Fin (n+1) → ℝ, mixedF y q v κ⁻¹ =
      (∑ i ∈ range k, iteratedDeriv i (mixedF y q v) 0/((i.factorial:ℝ)*κ^i)) +
        mixedTaylorR y q v κ J) ∧
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y)*mixedTaylorR y q v κ J) ∧
    let err := dT - ∑ r ∈ range (J+1),
      deriv (fun e : ℝ => C ℓ r (q+e • v)) 0 / κ^(2*n+3+2*r)
    err = (∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*mixedTaylorR y q v κ J) /
        ((2:ℝ)^ℓ*κ^(2*n+3)) ∧
      |err| ≤ mixedV ℓ k q v * moment ℓ k / ((2:ℝ)^ℓ*(k.factorial:ℝ)*κ^(2*n+3+k)) := by
  intro n J q v κ hκ
  dsimp only
  obtain ⟨hr, he⟩ := mixed_integrated_remainder n J q v κ hκ
  refine ⟨stage4_trace_line_hasDerivAt κ hκ q v n, stage4_profile_mixed_cycle n q v κ hκ,
    fun y z => ⟨mixedF_line y q v z, mixed_smooth y q v, fun i => abs_mixed_jet y q v i z⟩,
    fun i => mixed_weighted_integrable (Nat.succ_pos n) q v i 0,
    fun r => mixed_odd_integral (Nat.succ_pos n) q v _ ⟨r, by omega⟩,
    fun r => C_line n r q v, fun y => mixed_pointwise y q v κ J, hr, he, ?_⟩
  rw [he]
  exact mixed_integrated_error n J q v κ hκ

end KdV
