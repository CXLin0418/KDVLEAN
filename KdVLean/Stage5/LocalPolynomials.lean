import KdVLean.Stage5.CycleTaylor
import KdVLean.Stage4.QuarticCoefficients

/-! The periodic local corrections and their low-order normalizations. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

/-- Finite nonlinear correction in the mth conserved coefficient. -/
def P (m : ℕ) (q : Profile) : ℝ :=
  (2 : ℝ) ^ (2 * m + 3) * ∑ ℓ ∈ Icc 3 (m + 2),
    (-1 : ℝ) ^ (m + ℓ) / (ℓ : ℝ) * localC ℓ (m + 2 - ℓ) q

/-- The mth Hamiltonian coefficient with quadratic part Q_m. -/
def H (m : ℕ) (q : Profile) : ℝ := momentQ m q + P m q

theorem P_zero : ∀ q : Profile, P 0 q = 0 := by
  intro q
  simp [P]

private lemma cycle_sign (j ℓ : ℕ) : (-1:ℝ)^j * (-1:ℝ)^(j+ℓ) = (-1:ℝ)^ℓ := by
  rw [pow_add,← mul_assoc,← pow_add,← two_mul, pow_mul]
  norm_num

private theorem P_normalized (j : ℕ) (q : Profile) :
    (-1:ℝ)^j * P j q / (2:ℝ)^(2*j+3) =
      ∑ ℓ ∈ Icc 3 (j+2), (-1:ℝ)^ℓ / (ℓ:ℝ) * localC ℓ (j+2-ℓ) q := by
  have hpow : (2:ℝ)^(2*j+3) ≠ 0 := by positivity
  unfold P
  rw [mul_left_comm, mul_div_cancel_left₀ _ hpow, mul_sum]
  apply sum_congr rfl
  intro ℓ _
  rw [← cycle_sign j ℓ]
  ring

/-- The signed regrouping uses the previously proved bijection of the two triangles. -/
private theorem regroup_trace_values (m : ℕ) (κ : ℝ) (q : Profile) :
    (∑ ℓ ∈ Icc 3 (m+2), ∑ r ∈ range (m+3-ℓ),
      (-1:ℝ)^ℓ/(ℓ:ℝ)*localC ℓ r q / κ^(2*ℓ-1+2*r)) =
      ∑ j ∈ Icc 1 m, (-1:ℝ)^j * P j q / ((2:ℝ)^(2*j+3)*κ^(2*j+3)) := by
  rw [stage4_regroup_coefficients]
  apply sum_congr rfl
  intro j _
  rw [← div_div, P_normalized, sum_div]
  apply sum_congr rfl
  intro ℓ hℓ
  have h := mem_Icc.mp hℓ
  rw [show 2*ℓ-1+2*(j+2-ℓ)=2*j+3 by omega]

theorem regroup_local_coefficients : ∀ (m : ℕ) (q : Profile) (κ : ℝ),
    (∑ ℓ ∈ Icc 3 (m + 2), ∑ r ∈ range (m + 3 - ℓ),
      (-1 : ℝ) ^ ℓ * localC ℓ r q / ((ℓ : ℝ) * κ ^ (2 * ℓ - 1 + 2 * r))) =
      ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ j * P j q / (2 * κ) ^ (2 * j + 3) := by
  intro m q κ
  convert regroup_trace_values m κ q using 1
  · apply sum_congr rfl; intro ℓ _
    apply sum_congr rfl; intro r _
    ring
  · simp only [mul_pow]

private lemma quartic_mass : Stage4.moment 4 0 = 5 / 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let p : Stage4.Profile := b.hasCompactSupport.toSchwartzMap b.contDiff
  have h0 : p 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hi : 0 < ∫ x : ℝ, (p x) ^ 4 := by
    have hc : Continuous (fun x : ℝ => p x ^ 4) := p.continuous.pow 4
    have hs : HasCompactSupport (fun x : ℝ => p x ^ 4) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 4) (by norm_num)
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) hc (hc.integrable_of_hasCompactSupport hs)
    · exact fun x => (by decide : Even 4).pow_nonneg (p x)
    · simpa only [h0, one_pow] using (one_ne_zero : (1 : ℝ) ≠ 0)
  have hf (y : Fin 3 → ℝ) : Stage4.F y p 0 = ∫ x : ℝ, p x ^ 4 := by
    simp only [Stage4.F, zero_mul, add_zero, prod_const, card_univ, Fintype.card_fin]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  have hc := stage4_C_four_zero p
  change (∫ y : Fin 3 → ℝ, Real.exp (-Stage4.L y) * Stage4.F y p 0) /
    ((2 : ℝ) ^ 4 * (0).factorial) = _ at hc
  simp only [hf, integral_mul_const, Nat.factorial_zero, Nat.cast_one, mul_one] at hc
  have hm : Stage4.moment 4 0 = ∫ y : Fin 3 → ℝ, Real.exp (-Stage4.L y) := by
    simp [Stage4.moment]
  rw [hm]
  apply mul_right_cancel₀ hi.ne'
  linarith

private lemma degree_zero_term (d : ℕ) (q : Profile) :
    localC (d + 1) 0 q = Stage4.moment (d + 1) 0 * (∫ x in (0 : ℝ)..1, q.pullback x ^ (d + 1)) /
      (2 : ℝ) ^ (d + 1) := by
  have hf (y : Fin d → ℝ) : periodicF q.toContinuousMap y 0 = ∫ x in (0 : ℝ)..1, q.pullback x ^ (d + 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
    simp only [periodicF, zero_mul, add_zero, prod_const, card_univ, Fintype.card_fin, Profile.pullback, pow_succ']
  simp only [localC, Stage4.moment, Nat.mul_zero, iteratedDeriv_zero, hf, integral_mul_const,
    pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]

private lemma cubic_zero (q : Profile) :
    localC 3 0 q = (3 / 16 : ℝ) * ∫ x in (0 : ℝ)..1, q.pullback x ^ 3 := by
  have h := degree_zero_term 2 q
  rw [stage4_cubic_cycle_mass] at h
  convert h using 1
  ring

private lemma quartic_zero (q : Profile) :
    localC 4 0 q = (5 / 32 : ℝ) * ∫ x in (0 : ℝ)..1, q.pullback x ^ 4 := by
  have h := degree_zero_term 3 q
  rw [quartic_mass] at h
  convert h using 1
  ring

theorem P_one : ∀ q : Profile, P 1 q = 2 * ∫ x in (0 : ℝ)..1, q.pullback x ^ 3 := by
  intro q
  have h := P_normalized 1 q
  norm_num [Finset.Icc_self] at h
  rw [cubic_zero] at h
  linarith

private lemma one_period (f : ℝ → ℝ) :
    (∫ x in Set.Ico (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma cubic_parts (q : Profile) :
    (∫ x in Set.Ico (0 : ℝ) 1, q.pullback x ^ 2 * iteratedDeriv 2 q.pullback x) =
      -2 * ∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * (deriv q.pullback x) ^ 2 := by
  let f := q.pullback
  let g := deriv f
  let g' := iteratedDeriv 2 f
  have hf (x : ℝ) : HasDerivAt f (g x) x := (q.smooth.differentiable (by simp) _).hasDerivAt
  have hgp (x : ℝ) : HasDerivAt g (g' x) x := by
    change HasDerivAt (deriv f) (iteratedDeriv (1 + 1) f x) x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h : DifferentiableAt ℝ (iteratedDeriv 1 f) x := (q.spatialDeriv 1).smooth.differentiable (by simp) x
    rw [iteratedDeriv_one] at h
    exact h.hasDerivAt
  have hsq (x : ℝ) : HasDerivAt (fun t => f t ^ 2) (2 * f x * g x) x := by
    simpa using (hf x).fun_pow 2
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hgp x).continuousAt
  have hc' : Continuous g' := (q.spatialDeriv 2).smooth.continuous
  have hf' : Continuous (fun x => 2 * f x * g x) := (continuous_const.mul q.smooth.continuous).mul hc
  have hp (p : Profile) : p.pullback 1 = p.pullback 0 := by simp [Profile.pullback, AddCircle.coe_period]
  have hp₁ : g 1 = g 0 := by
    have h := hp (q.spatialDeriv 1)
    change iteratedDeriv 1 f 1 = iteratedDeriv 1 f 0 at h
    simpa only [iteratedDeriv_one] using h
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun t _ => hsq t) (fun t _ => hgp t) (hf'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)
  rw [show f 1 = f 0 from hp q, hp₁, sub_self, zero_sub] at h
  rw [one_period, one_period]
  change (∫ x in (0 : ℝ)..1, f x ^ 2 * g' x) = -2 * ∫ x in (0 : ℝ)..1, f x * g x ^ 2
  rw [h, neg_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

private theorem orderTwo_indices : piAntidiag (univ : Finset (Fin 2)) 2 =
    {![2,0], ![1,1], ![0,2]} := by
  ext a
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Fin.sum_univ_two,
    mem_insert, mem_singleton]
  constructor
  · intro h
    have he (i j : ℕ) (h₀ : a 0 = i) (h₁ : a 1 = j) : a = ![i,j] := by
      funext k; fin_cases k <;> assumption
    have : a 0 = 2 ∨ a 0 = 1 ∨ a 0 = 0 := by omega
    rcases this with h0|h0|h0
    · exact Or.inl (he 2 0 h0 (by omega))
    · exact Or.inr (Or.inl (he 1 1 h0 (by omega)))
    · exact Or.inr (Or.inr (he 0 2 h0 (by omega)))
  · rintro (rfl|rfl|rfl) <;> decide

private theorem cubic_one (q : Profile) :
    localC 3 1 q = -(15:ℝ)/64 * ∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * (deriv q.pullback x)^2 := by
  let D := fun x : ℝ => deriv q.pullback x
  let U := ∫ x in Set.Ico (0 : ℝ) 1, q.pullback x*(D x)^2
  let V := ∫ x in Set.Ico (0 : ℝ) 1, (q.pullback x)^2*iteratedDeriv 2 q.pullback x
  have hV : V = -2*U := cubic_parts q
  let term (a : Fin 2 → ℕ) := ((∫ y : Fin 2 → ℝ, Real.exp (-Stage4.L y)*∏ i, (y i)^(a i)) /
      ∏ i, ((a i).factorial : ℝ)) * shiftedSpatialTerm (0 : Fin 2 → ℝ) q 0 a
  have hs : localC 3 1 q = (∑ a ∈ ({![2,0], ![1,1], ![0,2]} : Finset (Fin 2 → ℕ)), term a)/8 := by
    have h := local_coefficient_formula 1 1 q
    change localC 3 1 q = (∑ a ∈ piAntidiag (univ : Finset (Fin 2)) 2, term a)/(2:ℝ)^3 at h
    norm_num1 at h
    rwa [orderTwo_indices] at h
  have mval (i j : ℕ) : (∫ y : Fin 2 → ℝ, Real.exp (-Stage4.L y)*∏ k, (y k)^(![i,j] k)) = Stage4.cubicMoment i j := by
    simp [Stage4.cubicMoment,Fin.prod_univ_two,mul_assoc]
  have t20 : term ![2,0] = (5/4:ℝ)/2*V := by
    unfold term
    rw [mval 2 0, Stage4.cubic_second_moments.1]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have t02 : term ![0,2] = (5/4:ℝ)/2*V := by
    unfold term
    rw [mval 0 2, Stage4.cubic_second_moments.2.1]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have t11 : term ![1,1] = (5/8:ℝ)*U := by
    unfold term
    rw [mval 1 1, Stage4.cubic_second_moments.2.2]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have n₁ : (![2,0] : Fin 2 → ℕ) ≠ ![1,1] := by decide
  have n₂ : (![2,0] : Fin 2 → ℕ) ≠ ![0,2] := by decide
  have n₃ : (![1,1] : Fin 2 → ℕ) ≠ ![0,2] := by decide
  rw [hs]
  simp [n₁,n₂,n₃,t20,t02,t11,hV]
  change _ = -(15:ℝ)/64*U
  ring

theorem P_two : ∀ q : Profile,
  P 2 q = 10 * (∫ x in (0 : ℝ)..1, q.pullback x * (deriv q.pullback x) ^ 2) +
    5 * ∫ x in (0 : ℝ)..1, q.pullback x ^ 4 := by
  intro q
  have h := P_normalized 2 q
  have hI : Icc 3 4 = ({3,4} : Finset ℕ) := by decide
  norm_num [hI, cubic_one, quartic_zero] at h
  rw [one_period] at h
  linarith

end KdV.Stage5
