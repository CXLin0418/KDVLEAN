import KdVLean.Stage4.LowerPolynomial
import KdVLean.Stage4.CubicCoefficient
import KdVLean.Stage4.HamiltonianConservation
import KdVLean.HigherSobolevBaseBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.MeanInequalities

/-! The manuscript radii for nonnegative integer Sobolev orders on supplied Schwartz KdV orbits. -/
noncomputable section
open KdV KdV.Stage4 Set
namespace KdV.Stage4
def cubicYoungConstant : ℝ := (3/4:ℝ) * (2:ℝ)^(5/3:ℝ)

def integerRadius (M : ℝ) : ℕ → ℝ
  | 0 => M
  | 1 => Real.sqrt (7*M^2 + 4*cubicYoungConstant*M^(10/3:ℝ))
  | m+2 =>
    let B := integerRadius M (m+1)
    Real.sqrt (M^2 + lowerPolynomial (m+2) M + lowerPolynomial (m+2) B + 4*((m+2:ℕ):ℝ)*B^2)

end KdV.Stage4

open MeasureTheory Filter Set Finset
namespace KdV
open Stage4

private lemma profile_abs_cauchy (f g : Profile) :
    (∫ y : ℝ, |f y| * |g y|) ≤ ‖f.toLp 2 (volume : Measure ℝ)‖ * ‖g.toLp 2 volume‖ := by
  have hf : MemLp (fun y => |f y|) 2 volume := (f.memLp 2 volume).norm
  have hg : MemLp (fun y => |g y|) 2 volume := (g.memLp 2 volume).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := fun y => |f y|)
    (g := fun y => |g y|) (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, ← schwartz_real_norm_toL2_sq,
    Real.sqrt_sq (norm_nonneg _)] using h

/-- Integrate the derivative of q² from negative infinity and apply physical L² Cauchy–Schwarz. -/
theorem stage4_pointwise_mass_derivative (q : Profile) (x : ℝ) :
    (q x)^2 ≤ 2 * ‖q.toLp 2 (volume : Measure ℝ)‖ * ‖(schwartz_deriv q).toLp 2 volume‖ := by
  let f := fun y : ℝ => q y * schwartz_deriv q y
  have hi : Integrable f := schwartz_mul_integrable q (schwartz_deriv q)
  have hder (y : ℝ) : HasDerivAt (fun z : ℝ => (q z)^2) (2*f y) y := by
    convert (q.hasDerivAt y).pow 2 using 1; simp [f, schwartz_deriv_apply]; ring
  have hz : Tendsto (fun y : ℝ => (q y)^2) atBot (nhds 0) := by
    simpa using (q.tendsto_cocompact.mono_left atBot_le_cocompact).pow 2
  have ht := integral_Iic_of_hasDerivAt_of_tendsto (a := x) (f := fun y : ℝ => (q y)^2)
    (f' := fun y => 2*f y) (q.continuous.pow 2).continuousWithinAt (fun t _ => hder t)
    (hi.const_mul 2).integrableOn hz
  rw [sub_zero, integral_const_mul] at ht
  have habs : (∫ y in Set.Iic x, f y) ≤ ∫ y : ℝ, |f y| :=
    (integral_mono hi.integrableOn hi.abs.integrableOn (fun y => le_abs_self (f y))).trans
      (setIntegral_le_integral hi.abs (ae_of_all _ fun y => abs_nonneg (f y)))
  have hcs := profile_abs_cauchy q (schwartz_deriv q)
  simp only [f, abs_mul] at habs
  linarith

/-- The physical Sobolev inequality, with the concrete supremum norm. -/
theorem stage4_sup_mass_derivative (q : Profile) :
    ‖q.toBoundedContinuousFunction‖^2 ≤
      2 * ‖q.toLp 2 (volume : Measure ℝ)‖ * ‖(schwartz_deriv q).toLp 2 volume‖ := by
  let Z := 2 * ‖q.toLp 2 (volume : Measure ℝ)‖ * ‖(schwartz_deriv q).toLp 2 volume‖
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have h : ‖q.toBoundedContinuousFunction‖ ≤ Real.sqrt Z := by
    apply (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg Z)).2
    intro x
    change |q x| ≤ Real.sqrt Z
    exact (Real.le_sqrt (abs_nonneg _) hZ).2 (by simpa only [sq_abs] using stage4_pointwise_mass_derivative q x)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h).trans_eq (Real.sq_sqrt hZ)

private lemma Q_one_norm (q : Profile) :
    Q 1 q = ‖(schwartz_deriv q).toLp 2 (volume : Measure ℝ)‖^2 := by
  rw [schwartz_real_norm_toL2_sq, Q, iteratedDeriv_one]
  rfl

private lemma cubic_integral_bound (q : Profile) :
    |P 1 q| ≤ 2 * Real.sqrt (2*‖q.toLp 2 (volume : Measure ℝ)‖*Real.sqrt (Q 1 q)) *
      ‖q.toLp 2 volume‖^2 := by
  let b := Real.sqrt (2*‖q.toLp 2 (volume : Measure ℝ)‖*Real.sqrt (Q 1 q))
  have hx (y : ℝ) : |q y| ≤ b := by
    dsimp [b]
    rw [Q_one_norm, Real.sqrt_sq (norm_nonneg _)]
    exact (q.toBoundedContinuousFunction.norm_coe_le_norm y).trans
      ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 (stage4_sup_mass_derivative q))
  have hi : Integrable (fun y : ℝ => q y ^ 3) := by
    simpa only [pow_succ,pow_zero,one_mul,schwartz_mul_apply] using schwartz_mul_integrable (schwartz_mul q q) q
  have hi2 : Integrable (fun y : ℝ => q y ^ 2) := by simpa only [sq] using schwartz_mul_integrable q q
  have hcube : |∫ y : ℝ, q y ^ 3| ≤ b * ‖q.toLp 2 (volume : Measure ℝ)‖^2 := calc
    _ ≤ ∫ y : ℝ, |q y ^ 3| := by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : ℝ => q y ^ 3)
    _ ≤ ∫ y : ℝ, b * (q y)^2 := by
      apply integral_mono hi.abs (hi2.const_mul b)
      intro y
      change |q y ^ 3| ≤ b*(q y)^2
      rw [abs_pow, pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hx y) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, schwartz_real_norm_toL2_sq]
  rw [stage4_P_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hcube (by norm_num)

private theorem cubic_young {X Z : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    2 * Real.sqrt (2*Z*Real.sqrt X) * Z^2 ≤ X/2 + cubicYoungConstant * Z^(10/3:ℝ) := by
  let a := (2*X)^(1/4:ℝ)
  let b := (2:ℝ)^(5/4:ℝ) * Z^(5/2:ℝ)
  have hy := Real.young_inequality_of_nonneg (a := a) (b := b) (p := 4) (q := 4/3)
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) (by norm_num [Real.holderConjugate_iff])
  have ha : a^(4:ℝ)=2*X := by
    rw [show a=(2*X)^(1/4:ℝ) from rfl, ← Real.rpow_mul (by positivity : 0 ≤ 2*X)]
    norm_num
  have hb : b^(4/3:ℝ) = (2:ℝ)^(5/3:ℝ)*Z^(10/3:ℝ) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_mul hZ]
    norm_num
  have heq : 2 * Real.sqrt (2*Z*Real.sqrt X) * Z^2 = a*b := by
    simp only [a,b,Real.sqrt_eq_rpow]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num : (0:ℝ)≤2) hZ,
      ← Real.rpow_mul hX, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX]
    have hz : Z^(1/2:ℝ)*Z^2=Z^(5/2:ℝ) := by
      rw [← Real.rpow_natCast Z 2, ← Real.rpow_add_of_nonneg hZ (by norm_num) (by norm_num)]
      norm_num
    have htwo : (2:ℝ)*(2:ℝ)^(1/2:ℝ) = (2:ℝ)^(1/4:ℝ) * (2:ℝ)^(5/4:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [show (1/2:ℝ)*(1/2)=1/4 by norm_num]
    linear_combination (X^(1/4:ℝ) * (Z^(1/2:ℝ)*Z^2)) * htwo +
      ((2:ℝ)^(1/4:ℝ) * (2:ℝ)^(5/4:ℝ)* X^(1/4:ℝ)) * hz
  rw [ha,hb] at hy
  rw [heq]
  dsimp only [cubicYoungConstant]
  linarith only [hy]

/-- The cubic term is absorbable with the constant of the source's order-one estimate. -/
theorem stage4_cubic_absorption (q : Profile) :
    |P 1 q| ≤ Q 1 q/2 + cubicYoungConstant*‖q.toLp 2 (volume : Measure ℝ)‖^(10/3:ℝ) := by
  exact (cubic_integral_bound q).trans (cubic_young (by rw [Q_one_norm]; positivity) (norm_nonneg _))

private def density (q : Profile) (ξ : ℝ) := ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2

private lemma norm_sq_integral (m : ℕ) (q : Profile) :
    norm4 (m:ℝ) q ^ 2 = ∫ ξ : ℝ, (ξ^2+4)^m * density q ξ := by
  rw [norm4, shiftedSobolevIntegral, Real.sq_sqrt (integral_nonneg (shiftedSobolevDensity_nonneg _ _ _))]
  simp only [shiftedSobolevDensity, Real.rpow_natCast, density,
    show (2:ℝ)^2=4 by norm_num]

private lemma integer_integrable (m : ℕ) (q : Profile) :
    Integrable (fun ξ : ℝ => (ξ^2+4)^m * density q ξ) := by
  have h := WeightConversion.integrable (m:ℝ) q
  change Integrable (fun ξ : ℝ => (ξ^2+(2:ℝ)^2)^(m:ℝ)*density q ξ) at h
  simpa only [Real.rpow_natCast,show (2:ℝ)^2=4 by norm_num] using h

/-- Exact binomial relation in the shifted Fourier convention. -/
theorem stage4_integer_norm_binomial (m : ℕ) (q : Profile) :
    norm4 (m:ℝ) q ^ 2 = ∑ j ∈ range (m+1), (m.choose j : ℝ) * 4^(m-j) * Q j q := by
  rw [norm_sq_integral]
  let coeff := fun j : ℕ => (m.choose j : ℝ)*4^(m-j)
  have hbin (ξ : ℝ) : (ξ^2+4)^m * density q ξ =
      ∑ j ∈ range (m+1), coeff j * (ξ^(2*j)*density q ξ) := by
    rw [add_pow, sum_mul]
    apply sum_congr rfl
    intro j _
    dsimp [coeff]
    rw [pow_mul]
    ring
  simp_rw [hbin]
  have hi (j : ℕ) : Integrable (fun ξ : ℝ => coeff j*(ξ^(2*j)*density q ξ)) :=
    (stage4_moment_plancherel j q).1.const_mul (coeff j)
  rw [integral_finsetSum (range (m+1)) (fun j _ => hi j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul, Q, (stage4_moment_plancherel j q).2]
  rfl

private lemma Q_zero_norm (q : Profile) :
    Q 0 q = ‖q.toLp 2 (volume : Measure ℝ)‖^2 := by
  rw [schwartz_real_norm_toL2_sq, Q]
  simp

private lemma norm_sq_one (q : Profile) : norm4 1 q ^ 2 =
    4*‖q.toLp 2 (volume : Measure ℝ)‖^2 + Q 1 q := by
  simpa [sum_range_succ, Q_zero_norm] using stage4_integer_norm_binomial 1 q

private lemma weight_successor (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x+4)^(m+1) ≤ x^(m+1) + 4*((m+1:ℕ):ℝ)*(x+4)^m := by
  have hs : (∑ j ∈ range (m+1), (x+4)^j * x^(m+1-1-j)) ≤
      ∑ _j ∈ range (m+1), (x+4)^m := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith : x ≤ x+4) _) (by positivity)).trans_eq
    rw [← pow_add, show j+(m+1-1-j)=m by omega]
  simp only [sum_const,card_range,nsmul_eq_mul] at hs
  have he := geom_sum₂_mul (x+4) x (m+1)
  rw [show x+4-x=4 by ring] at he
  linarith

/-- The derivative of order m+1 and the previous norm control the full inhomogeneous norm. -/
theorem stage4_norm_integer_successor (m : ℕ) (q : Profile) :
    norm4 ((m+1:ℕ):ℝ) q ^ 2 ≤ Q (m+1) q + 4*((m+1:ℕ):ℝ) * norm4 (m:ℝ) q ^ 2 := by
  rw [norm_sq_integral, norm_sq_integral, Q, (stage4_moment_plancherel (m+1) q).2, ← integral_const_mul]
  rw [← integral_add (stage4_moment_plancherel (m+1) q).1 ((integer_integrable m q).const_mul _)]
  apply integral_mono (integer_integrable (m+1) q) ((stage4_moment_plancherel (m+1) q).1.add
    ((integer_integrable m q).const_mul _))
  intro ξ
  change (ξ^2+4)^(m+1)*density q ξ ≤ ξ^(2*(m+1))*density q ξ +
    4*((m+1:ℕ):ℝ)*((ξ^2+4)^m*density q ξ)
  have h := mul_le_mul_of_nonneg_right (weight_successor m (ξ^2) (sq_nonneg ξ))
    (show 0 ≤ density q ξ from sq_nonneg _)
  simpa only [pow_mul, add_mul, mul_assoc] using h

private lemma family_mass (M : ℝ) (hM : 0 ≤ M) (S : Set Profile) (q : Family)
    (hs : ∀ p ∈ S, IsSchwartzSolution Set.univ (q p)) (hi : ∀ p ∈ S, q p 0 = p)
    (h0 : ∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ M) :
    ∀ p ∈ S, ∀ t : ℝ, ‖(q p t).toLp 2 (volume : Measure ℝ)‖ = ‖p.toLp 2 volume‖ := by
  have hk : 1 ≤ kappaStar M := le_max_left _ _
  intro p hp t
  exact (stage4_mass_admissibility M hM (kappaStar M) (zero_lt_one.trans_le hk) le_rfl
    S q hs hi h0 p hp t).1

private lemma first_energy_bound (M : ℝ) (hM : 0 ≤ M) (p v : Profile) (hinit : norm4 1 p ≤ M)
    (hmass : ‖v.toLp 2 (volume : Measure ℝ)‖ = ‖p.toLp 2 volume‖) (hH : H 1 v = H 1 p) :
    norm4 1 v ≤ integerRadius M 1 := by
  have hZ : ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ M := by
    rw [← stage4_norm4_zero]
    exact (stage4_norm4_mono (by norm_num : (0:ℝ) ≤ 1) p).trans hinit
  have hd : Q 1 p ≤ norm4 1 p ^ 2 := by
    simpa only [Q, Nat.cast_one] using stage4_derivative_sq_integral_le 1 1 le_rfl p
  have hQ : Q 1 p ≤ M^2 := hd.trans ((sq_le_sq₀ (Real.sqrt_nonneg _) hM).2 hinit)
  have hc : 0 ≤ cubicYoungConstant := by dsimp [cubicYoungConstant]; positivity
  have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hZ
    (by norm_num : (0:ℝ) ≤ 10/3)) hc
  have hP := stage4_cubic_absorption p
  have hV := stage4_cubic_absorption v
  rw [hmass] at hV
  change Q 1 v + P 1 v = Q 1 p + P 1 p at hH
  have htop : Q 1 v ≤ 3*M^2+4*cubicYoungConstant*M^(10/3:ℝ) := by
    linarith only [hQ,hP,hV,hH,hmono,le_abs_self (P 1 p),neg_le_abs (P 1 v)]
  have hfull : norm4 1 v ^ 2 ≤ 7*M^2+4*cubicYoungConstant*M^(10/3:ℝ) := by
    rw [norm_sq_one,hmass]
    linarith only [htop, (sq_le_sq₀ (norm_nonneg _) hM).2 hZ]
  exact (Real.le_sqrt (Real.sqrt_nonneg _) ((sq_nonneg _).trans hfull)).2 hfull

private lemma higher_energy_bound (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (p v : Profile)
    (hinit : norm4 ((k+2:ℕ):ℝ) p ≤ M) (hlow : norm4 ((k+1:ℕ):ℝ) v ≤ integerRadius M (k+1))
    (hH : H (k+2) v = H (k+2) p) :
    norm4 ((k+2:ℕ):ℝ) v ≤ integerRadius M (k+2) := by
  let B := integerRadius M (k+1)
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hlow
  have hp : norm4 ((k+1:ℕ):ℝ) p ≤ M :=
    (stage4_norm4_mono (by exact_mod_cast (show k+1 ≤ k+2 by omega)) p).trans hinit
  have hh := (stage4_polynomial_lower_bound (k+2) (by omega)).2.2.2
  have hi := (hh M p (by simpa using hp)).2
  have ht := (hh B v (by simpa [B] using hlow)).2
  have hQ : Q (k+2) p ≤ M^2 := (stage4_derivative_sq_integral_le (k+2) (k+2) le_rfl p).trans
    ((sq_le_sq₀ (Real.sqrt_nonneg _) hM).2 hinit)
  change Q (k+2) v + P (k+2) v = Q (k+2) p + P (k+2) p at hH
  have htop : Q (k+2) v ≤ M^2 + lowerPolynomial (k+2) M + lowerPolynomial (k+2) B := by
    linarith only [hH, hQ, hi, ht, le_abs_self (P (k+2) p), neg_le_abs (P (k+2) v)]
  have hnorm := stage4_norm_integer_successor (k+1) v
  have hfull : norm4 ((k+2:ℕ):ℝ) v ^ 2 ≤ M^2 + lowerPolynomial (k+2) M +
      lowerPolynomial (k+2) B + 4*((k+2:ℕ):ℝ)*B^2 := hnorm.trans
    (add_le_add htop (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hB).2 hlow) (by positivity)))
  exact (Real.le_sqrt (Real.sqrt_nonneg _) ((sq_nonneg _).trans hfull)).2 hfull

/-- One radius, fixed by the integer order and the initial bound, works for the whole orbit. -/
theorem stage4_integer_orbit_bound :
  ∀ (m : ℕ) (M : ℝ), 0 ≤ M →
    0 ≤ integerRadius M m ∧
    ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution Set.univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 (m:ℝ) p ≤ M) →
      ∀ p ∈ S, ∀ t : ℝ, norm4 (m:ℝ) (q p t) ≤ integerRadius M m := by
  intro m M hM
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      refine ⟨hM, ?_⟩
      intro S q hs hi h0 p hp t
      simp only [Nat.cast_zero, stage4_norm4_zero] at h0 ⊢
      rw [family_mass M hM S q hs hi h0 p hp t]
      exact h0 p hp
    | succ n =>
      cases n with
      | zero =>
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        intro S q hs hi h1 p hp t
        simp only [Nat.cast_succ, Nat.cast_zero, zero_add] at h1 ⊢
        have h0 (z : Profile) (hz : z ∈ S) : ‖z.toLp 2 (volume : Measure ℝ)‖ ≤ M := by
          rw [← stage4_norm4_zero]
          exact (stage4_norm4_mono (by norm_num : (0:ℝ) ≤ 1) z).trans (h1 z hz)
        apply first_energy_bound M hM p (q p t) (h1 p hp) (family_mass M hM S q hs hi h0 p hp t)
        simpa only [hi p hp] using stage4_H_conserved 1 (q p) (hs p hp) t
      | succ k =>
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        intro S q hs hi hinit p hp t
        have hprev := (ih (k+1) (by omega)).2 S q hs hi (fun z hz =>
          (stage4_norm4_mono (by exact_mod_cast (show k+1 ≤ k+2 by omega)) z).trans (hinit z hz)) p hp t
        apply higher_energy_bound k M hM p (q p t) (hinit p hp) hprev
        simpa only [hi p hp] using stage4_H_conserved (k+2) (q p) (hs p hp) t

end KdV
