import KdVLean.Stage4.SharpCubic
import KdVLean.Stage4.OrbitalComparison

noncomputable section
open MeasureTheory Finset KdV.Stage4 KdV.OperatorIdeals
namespace KdV

theorem stage4_H_one_components (q : Profile) : norm4 1 q^2 =
    4*‖q.toLp 2 (volume : Measure ℝ)‖^2 + Q 1 q := by
  have h0 : Q 0 q = ‖q.toLp 2 (volume : Measure ℝ)‖^2 := by
    rw [schwartz_real_norm_toL2_sq,Q];simp
  simpa [sum_range_succ,h0] using stage4_integer_norm_binomial 1 q

theorem stage4_degree_four_tail {κ : ℝ} (hκ : 0<κ) (q : Profile)
    (hs : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    |∑' k : ℕ, alphaTerm κ hκ (k+2) (schwartzToHMinusOne q)| ≤
      3/(32*κ^7)*‖q.toLp 2 (volume : Measure ℝ)‖^2*‖q.toBoundedContinuousFunction‖^2 := by
  let r := ‖sandwichSchwartz κ hκ q‖
  have hr : 0≤r := norm_nonneg _
  have hop : r ≤ 1/3 := (show r ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ by
    dsimp [r];rw [← A_eq_sandwich_schwartz];exact norm_toOperator_le _ _).trans hs
  have ht := stage4_value_degree_tail κ hκ q 2 (hop.trans_lt (by norm_num))
  have hsum : Summable (fun k : ℕ => ‖alphaTerm κ hκ (k+2) (schwartzToHMinusOne q)‖) := by
    simpa only [alphaTraceTerm_eq_ofReal, Complex.norm_real] using ht.1
  have htail : |∑' k : ℕ, alphaTerm κ hκ (k+2) (schwartzToHMinusOne q)| ≤
      ‖A κ hκ (schwartzToHMinusOne q)‖^2*r^2/(4*(1-r)) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum).trans (by norm_num [alphaTraceTerm_eq_ofReal, Complex.norm_real,r] at ht ⊢;exact ht.2)
  apply htail.trans
  calc
    _ ≤ (‖q.toLp 2 (volume : Measure ℝ)‖^2/(4*κ^3)*(‖q.toBoundedContinuousFunction‖/κ^2)^2)/(4*(1-1/3)) := by
      apply div_le_div₀
      · positivity
      · exact mul_le_mul (stage4_hs_sq_le_mass κ hκ q) (pow_le_pow_left₀ hr (stage4_op_le_sup κ hκ q) 2)
          (sq_nonneg _) (by positivity)
      · positivity
      · exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ = _ := by field_simp;ring

theorem stage4_second_remainder_split {κ : ℝ} (hκ : 0<κ) (q : Profile)
    (hs : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    mathcalN κ hκ 2 q = -(T κ hκ q 3 q/3 - (∫ x : ℝ,q x^3)/(16*κ^5)) +
      ∑' k : ℕ, alphaTerm κ hκ (k+2) (schwartzToHMinusOne q) := by
  have ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ := hs.trans_lt (by norm_num)
  have hsum : Summable (fun k : ℕ => alphaTerm κ hκ (k+1) (schwartzToHMinusOne q)) :=
    (summable_nat_add_iff 1).mpr (alphaTerm_summable κ hκ _ ha)
  have he : N κ hκ q = (-1:ℝ)^3/3*T κ hκ q 3 q + ∑' k : ℕ, alphaTerm κ hκ (k+2) (schwartzToHMinusOne q) := by
    rw [N,← hsum.sum_add_tsum_nat_add 1,sum_range_one]
    rfl
  rw [mathcalN,he,show Ico 1 2 = {1} by decide,sum_singleton,stage4_P_one]
  norm_num
  ring

theorem stage4_second_profile {B κ : ℝ} (hB : 0≤B) (hκ : 0<κ) (q : Profile)
    (hq : norm4 1 q ≤ B) (hs : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    |mathcalN κ hκ 2 q| ≤ (5*B^3/128+3*B^4/512)/κ^7 := by
  have hq0 : 0≤Q 1 q := integral_nonneg fun _ => sq_nonneg _
  have hnorm := stage4_H_one_components q
  have hq2 : norm4 1 q^2 ≤ B^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
  have hQ : Q 1 q ≤ B^2 := by nlinarith only [hq2,hnorm,sq_nonneg ‖q.toLp 2 (volume : Measure ℝ)‖]
  have hm : ‖q.toLp 2 (volume : Measure ℝ)‖^2 ≤ (B/2)^2 := by nlinarith only [hq2,hnorm,hq0]
  have hsup : ‖q.toBoundedContinuousFunction‖ ≤ B/2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change |q x| ≤ B/2
    have he := stage4_derivative_pointwise_le 0 1 (by decide) q x
    simp only [iteratedDeriv_zero,Nat.cast_one] at he
    exact he.trans (div_le_div_of_nonneg_right hq (by norm_num))
  rw [stage4_second_remainder_split hκ q hs]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  calc
    _ ≤ 5/(128*κ^7)*norm4 1 q*Q 1 q +
        3/(32*κ^7)*‖q.toLp 2 (volume : Measure ℝ)‖^2*‖q.toBoundedContinuousFunction‖^2 :=
      add_le_add (stage4_cubic_sharp κ hκ q) (stage4_degree_four_tail hκ q hs)
    _ ≤ 5/(128*κ^7)*B*B^2 + 3/(32*κ^7)*(B/2)^2*(B/2)^2 := by
      gcongr
    _ = _ := by ring

/-- The manuscript's sufficient HS condition from the shifted H¹ ball alone. -/
theorem stage4_second_hs_threshold {B κ : ℝ} (hB : 0≤B) (hκ : 0<κ) (q : Profile)
    (hq : norm4 1 q ≤ B) (hsmall : B/(4*κ^(3/2:ℝ)) ≤ 1/3) :
    ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3 := by
  have hn := stage4_H_one_components q
  have hq2 : norm4 1 q^2 ≤ B^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
  have hQ : 0≤Q 1 q := integral_nonneg fun _ => sq_nonneg _
  have hm : ‖q.toLp 2 (volume : Measure ℝ)‖^2 ≤ (B/2)^2 := by nlinarith only [hq2,hn,hQ]
  have hp : (κ^(3/2:ℝ))^2 = κ^3 := by rw [← Real.rpow_mul_natCast hκ.le]; norm_num
  apply le_trans _ hsmall
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤B/(4*κ^(3/2:ℝ)))).mp
  calc
    _ ≤ (B/2)^2/(4*κ^3) := (stage4_hs_sq_le_mass κ hκ q).trans (div_le_div_of_nonneg_right hm (by positivity))
    _ = _ := by rw [div_pow,div_pow,mul_pow,hp];ring

/-- At n=2 the energy term in the exact subtraction is the physical KdV Hamiltonian. -/
theorem stage4_second_energy_identity {κ : ℝ} (hκ : 0<κ) (q : Profile)
    (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    mathcalN κ hκ 2 q = alpha κ hκ (schwartzToHMinusOne q) - Q 0 q/(8*κ^3) +
      hamiltonian (schwartzToHOne q)/(16*κ^5) - I 2 κ q/(32*κ^5) := by
  have h := stage4_exact_I_profile 2 (by decide) κ hκ q ha
  have h0 : H 0 q=Q 0 q := by rw [H,stage4_P_zero,add_zero]
  norm_num [sum_range_succ,h0,stage4_H_one] at h
  rw [h];field_simp <;> ring

end KdV
