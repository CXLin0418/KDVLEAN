import KdVLean.Stage4.DifferentialDegreeTail
import KdVLean.Stage4.CoefficientComparison
import KdVLean.AlphaBracket

/-! Differentiate the retained cycles on real profile lines and extract the KdV bracket. -/
noncomputable section
open MeasureTheory Filter Finset
namespace KdV
open Stage4

private abbrev lineD (G : Profile → ℝ) (q v : Profile) :=
  deriv (fun e : ℝ => G (q+e • v)) 0

theorem stage4_Q_line_differentiable (j : ℕ) (q v : Profile) :
    DifferentiableAt ℝ (fun e : ℝ => Q j (q+e • v)) 0 := by
  have unscale (e : ℝ) : Q j (q+e • v) =
      ((2:ℝ)^(2*j+2)/(-1:ℝ)^j)*C 2 j (q+e • v) := by
    rw [stage4_cycle_quadratic_coefficient]
    field_simp
  simp_rw [unscale]
  exact (C_line 0 j q v).differentiableAt.const_mul _

private theorem P_line_diff (j : ℕ) (q v : Profile) :
    DifferentiableAt ℝ (fun e : ℝ => P j (q+e • v)) 0 := by
  obtain ⟨D,h⟩ := (stage4_P_polynomial j).2 q
  exact (h v).differentiableAt

private theorem H_line_diff (j : ℕ) (q v : Profile) :
    DifferentiableAt ℝ (fun e : ℝ => H j (q+e • v)) 0 :=
  (stage4_Q_line_differentiable j q v).add (P_line_diff j q v)

private lemma quadratic_coefficient_line (j : ℕ) (q v : Profile) :
    lineD (C 2 j) q v = (-1:ℝ)^j*lineD (Q j) q v/(2:ℝ)^(2*j+2) := by
  unfold lineD
  simp_rw [stage4_cycle_quadratic_coefficient]
  exact (((stage4_Q_line_differentiable j q v).hasDerivAt.const_mul ((-1:ℝ)^j)).div_const _).deriv

private def retainedD (m ℓ : ℕ) (q v : Profile) (κ : ℝ) : ℝ :=
  ∑ r ∈ range (m+3-ℓ), (-1:ℝ)^ℓ/(ℓ:ℝ)*lineD (C ℓ r) q v / κ^(2*ℓ-1+2*r)

private def mixedErrorConstant (m i : ℕ) (q v : Profile) : ℝ :=
  let k := 2*(m-i)+2
  |(-1:ℝ)^(i+2)/((i+2:ℕ):ℝ)| *
    |mixedV (i+2) k q v * moment (i+2) k / ((2:ℝ)^(i+2)*(k.factorial:ℝ))|

private theorem mixed_retained_error (m i : ℕ) (hi : i ≤ m) (q v : Profile) (κ : ℝ) (hκ : 0 < κ) :
    |(-1:ℝ)^(i+2)*T κ hκ q (i+2) v - retainedD m (i+2) q v κ| ≤
      mixedErrorConstant m i q v / κ^(2*m+5) := by
  let J := m-i
  let w := (-1:ℝ)^(i+2)/((i+2:ℕ):ℝ)
  obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := stage4_mixed_cycle_taylor i J q v κ hκ
  have he : retainedD m (i+2) q v κ =
      w*∑ r ∈ range (J+1), lineD (C (i+2) r) q v / κ^(2*i+3+2*r) := by
    rw [retainedD,show m+3-(i+2)=J+1 by dsimp [J]; omega,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [show 2*(i+2)-1+2*r=2*i+3+2*r by omega]
    dsimp [w]; ring
  have hw : (-1:ℝ)^(i+2)*T κ hκ q (i+2) v = w*(((i+2:ℕ):ℝ)*T κ hκ q (i+2) v) := by
    dsimp [w]; field_simp
  rw [he, hw, ← mul_sub,abs_mul]
  rw [show 2*i+3+(2*J+2)=2*m+5 by dsimp [J]; omega, ← div_div] at hb
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg w)).trans
  dsimp only [mixedErrorConstant]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg w)) (by positivity)

private theorem retained_quadratic (m : ℕ) (q v : Profile) (κ : ℝ) :
    retainedD m 2 q v κ = ∑ j ∈ range (m+1), (-1:ℝ)^j*lineD (Q j) q v/(2*κ)^(2*j+3) := by
  rw [retainedD,show m+3-2=m+1 by omega]
  apply sum_congr rfl
  intro j _
  rw [quadratic_coefficient_line,mul_pow]
  norm_num
  rw [show 3+2*j=2*j+3 by omega,pow_succ (2:ℝ) (2*j+2)]
  ring

private theorem retained_nonlinear (m : ℕ) (q v : Profile) (κ : ℝ) :
    (∑ ℓ ∈ Icc 3 (m+2), retainedD m ℓ q v κ) =
      ∑ j ∈ Icc 1 m, (-1:ℝ)^j*lineD (P j) q v/(2*κ)^(2*j+3) := by
  unfold retainedD
  rw [stage4_regroup_coefficients]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, ← div_div]
  have hn := stage4_P_directional_normalized j q v
  change (-1:ℝ)^j/(2:ℝ)^(2*j+3)*lineD (P j) q v = _ at hn
  rw [show (-1:ℝ)^j*lineD (P j) q v/(2:ℝ)^(2*j+3) =
    (-1:ℝ)^j/(2:ℝ)^(2*j+3)*lineD (P j) q v by ring,hn,sum_div]
  apply sum_congr rfl
  intro ℓ hl
  have h := mem_Icc.mp hl
  rw [show 2*ℓ-1+2*(j+2-ℓ)=2*j+3 by omega]

private lemma sum_shifted_degrees (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, f (i+3)) = ∑ ℓ ∈ Icc 3 (m+2), f ℓ := by
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,show m+2+1-3=m by omega]
  simp only [Nat.add_comm 3]

private theorem P_range (m : ℕ) (q v : Profile) (κ : ℝ) :
    (∑ j ∈ Icc 1 m, (-1:ℝ)^j*lineD (P j) q v/(2*κ)^(2*j+3)) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j*lineD (P j) q v/(2*κ)^(2*j+3) := by
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ']
  simp [lineD,stage4_P_zero,Nat.add_comm 1]

private theorem finite_differential_model (m : ℕ) (q v : Profile) (κ : ℝ) :
    (∑ i ∈ range (m+1), retainedD m (i+2) q v κ) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j*lineD (H j) q v/(2*κ)^(2*j+3) := by
  have dh (j : ℕ) : lineD (H j) q v = lineD (Q j) q v + lineD (P j) q v :=
    ((stage4_Q_line_differentiable j q v).hasDerivAt.fun_add (P_line_diff j q v).hasDerivAt).deriv
  simp_rw [dh,mul_add,add_div]
  rw [sum_add_distrib, ← P_range, ← retained_nonlinear, ← retained_quadratic]
  rw [sum_range_succ']
  change (∑ i ∈ range m, retainedD m (i+3) q v κ) + _ = _
  rw [sum_shifted_degrees (fun ℓ => retainedD m ℓ q v κ)]
  exact add_comm _ _


theorem stage4_alpha_differential_expansion :
  ∀ (m : ℕ) (q v : Profile),
    (∀ j : ℕ, j ≤ m → DifferentiableAt ℝ (fun e : ℝ => H j (q + e • v)) 0) ∧
    ∃ K C₀ : ℝ, 1 ≤ K ∧ 0 ≤ C₀ ∧ ∀ (κ : ℝ) (hκ : 0 < κ), K ≤ κ →
      schwartzToHMinusOne q ∈ alphaDomain κ hκ ∧
      |fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q) (schwartzToHMinusOne v) -
        ∑ j ∈ Finset.range (m+1), (-1:ℝ)^j *
          deriv (fun e : ℝ => H j (q + e • v)) 0 / (2*κ)^(2*j+3)| ≤ C₀/κ^(2*m+5) := by
  intro m q v
  refine ⟨fun j _ => H_line_diff j q v, ?_⟩
  let C₁ := ∑ i ∈ range (m+1), mixedErrorConstant m i q v
  let C₂ := ‖q.toLp 2 (volume : Measure ℝ)‖*‖v.toLp 2 (volume : Measure ℝ)‖*
    ‖q.toBoundedContinuousFunction‖^(m+1)/2
  have h₁ : 0 ≤ C₁ := sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((stage4_eventual_admissibility q).and (stage4_signed_differential_tail_fixed q v m))
  refine ⟨max 1 K,C₁+C₂,le_max_left _ _,add_nonneg h₁ h₂,?_⟩
  intro κ hκ hk
  obtain ⟨ha,ht⟩ := hK κ ((le_max_right _ _).trans hk)
  refine ⟨ha hκ,?_⟩
  let f := fun i => (-1:ℝ)^(i+2)*T κ hκ q (i+2) v
  let g := fun i => retainedD m (i+2) q v κ
  let tail := ∑' k : ℕ, f (k+(m+1))
  have finite : |(∑ i ∈ range (m+1), f i) - ∑ i ∈ range (m+1), g i| ≤ C₁/κ^(2*m+5) := by
    rw [← sum_sub_distrib,show C₁/κ^(2*m+5) = ∑ i ∈ range (m+1), mixedErrorConstant m i q v/κ^(2*m+5)
      from sum_div ..]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      mixed_retained_error m i (by simpa using mem_range.mp hi) q v κ hκ)
  have tailBound : |tail| ≤ C₂/κ^(2*m+5) := by simpa only [tail,f,C₂,div_div] using ht hκ
  rw [stage4_fderiv_degree_split κ hκ q v (m+1) (ha hκ), ← finite_differential_model]
  change |(∑ i ∈ range (m+1), f i)+tail-(∑ i ∈ range (m+1), g i)| ≤ _
  rw [show (∑ i ∈ range (m+1), f i)+tail-(∑ i ∈ range (m+1), g i) =
    ((∑ i ∈ range (m+1), f i)-(∑ i ∈ range (m+1), g i))+tail by ring,add_div]
  exact (abs_add_le _ _).trans (add_le_add finite tailBound)

theorem stage4_profile_bracket :
  ∀ (m : ℕ) (q : Profile), HasDerivAt (fun e : ℝ => H m (q + e • schwartzKdVVelocity q)) 0 0 := by
  intro m q
  let v := schwartzKdVVelocity q
  obtain ⟨hd,K,C,hK,hC,hexp⟩ := stage4_alpha_differential_expansion m q v
  have hz : lineD (H m) q v = 0 := by
    apply stage4_scaled_coefficients_agree m (fun j => lineD (H j) q v) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) K 1 K C 0 hK le_rfl hC le_rfl _ _ _ m le_rfl
    · intro κ hk
      have hκ : 0 < κ := zero_lt_one.trans_le (hK.trans hk)
      obtain ⟨ha,he⟩ := hexp κ hκ hk
      rw [show fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q) (schwartzToHMinusOne v) = 0
        from alpha_fderiv_kdv_eq_zero κ hκ q ha] at he
      exact he
    · intro κ _; simp
    · intro κ _; rfl
  have hder : HasDerivAt (fun e : ℝ => H m (q+e • v)) (lineD (H m) q v) 0 := (hd m le_rfl).hasDerivAt
  rw [hz] at hder
  exact hder

/-- The directional correction separately cancels the quadratic Poisson bracket. -/
theorem stage4_P_bracket_cancels (m : ℕ) (q : Profile) :
    HasDerivAt (fun e : ℝ => P m (q+e • schwartzKdVVelocity q))
      (-(deriv (fun e : ℝ => Q m (q+e • schwartzKdVVelocity q)) 0)) 0 := by
  let v := schwartzKdVVelocity q
  have Qd := (stage4_Q_line_differentiable m q v).hasDerivAt
  have Pd := (P_line_diff m q v).hasDerivAt
  have hz := (Qd.fun_add Pd).unique (stage4_profile_bracket m q)
  have he : lineD (P m) q v = -lineD (Q m) q v := by
    change lineD (Q m) q v + lineD (P m) q v = 0 at hz
    linarith
  exact he ▸ Pd

end KdV
