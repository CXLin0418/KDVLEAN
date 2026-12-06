import KdVLean.Stage5.CycleDerivatives

/-! The even local coefficients, including the exact quadratic coefficient. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

/-- The integrated even Taylor coefficient at degree ℓ with all kernel factors. -/
def localC (ℓ r : ℕ) (q : Profile) : ℝ :=
  (∫ y : Fin (ℓ - 1) → ℝ, Real.exp (-Stage4.L y) * iteratedDeriv (2 * r) (periodicF q.toContinuousMap y) 0) /
    ((2 : ℝ) ^ ℓ * ((2 * r).factorial : ℝ))

private lemma cycle_weighted_jet {d : ℕ} (q : Profile) (k : ℕ) (y : Fin d → ℝ) :
    Real.exp (-Stage4.L y)*iteratedDeriv k (periodicF q.toContinuousMap y) 0 =
      ∑ a ∈ piAntidiag univ k, ((Nat.multinomial univ a : ℝ) *
        shiftedSpatialTerm (0 : Fin d → ℝ) q 0 a) * (Real.exp (-Stage4.L y) * ∏ i, (y i)^(a i)) := by
  rw [cycle_spatial_derivative,shiftedTaylorSum,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [shiftedSpatialTerm,zero_mul,add_zero]
  ring

theorem cycle_jet_integrable : ∀ (d : ℕ), 0 < d → ∀ (q : Profile) (k : ℕ),
    Integrable (fun y : Fin d → ℝ => Real.exp (-Stage4.L y) * iteratedDeriv k (periodicF q.toContinuousMap y) 0) := by
  intro d hd q k
  simp_rw [cycle_weighted_jet]
  exact integrable_finsetSum _ fun a _ =>
    ((stage4_cycle_moments d k hd).2.2.2.2 a).1.const_mul _

private lemma cycle_jet_integral {d : ℕ} (hd : 0 < d) (q : Profile) (k : ℕ) :
    (∫ y : Fin d → ℝ, Real.exp (-Stage4.L y)*iteratedDeriv k (periodicF q.toContinuousMap y) 0) =
      ∑ a ∈ piAntidiag univ k, ((Nat.multinomial univ a : ℝ) *
        shiftedSpatialTerm (0 : Fin d → ℝ) q 0 a) * (∫ y : Fin d → ℝ, Real.exp (-Stage4.L y) * ∏ i, (y i)^(a i)) := by
  simp_rw [cycle_weighted_jet]
  rw [integral_finsetSum _ (fun a _ => ((stage4_cycle_moments d k hd).2.2.2.2 a).1.const_mul _)]
  simp only [integral_const_mul]

theorem cycle_odd_integral : ∀ (d : ℕ), 0 < d → ∀ (q : Profile) (k : ℕ), Odd k →
    (∫ y : Fin d → ℝ, Real.exp (-Stage4.L y) * iteratedDeriv k (periodicF q.toContinuousMap y) 0) = 0 := by
  intro d hd q k hk
  rw [cycle_jet_integral hd]
  apply sum_eq_zero
  intro a ha
  rw [((stage4_cycle_moments d k hd).2.2.2.2 a).2 ((mem_piAntidiag.mp ha).1.symm ▸ hk),mul_zero]

theorem local_coefficient_formula : ∀ (n r : ℕ) (q : Profile),
    localC (n + 2) r q =
      (∑ a ∈ piAntidiag (univ : Finset (Fin (n + 1))) (2 * r),
        ((∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * ∏ i, (y i) ^ (a i)) /
          (∏ i, ((a i).factorial : ℝ))) * shiftedSpatialTerm (0 : Fin (n + 1) → ℝ) q 0 a) /
        (2 : ℝ) ^ (n + 2) := by
  intro n r q
  unfold localC
  change (∫ y : Fin (n+1) → ℝ, _) / _ = _
  rw [cycle_jet_integral (Nat.succ_pos _),mul_comm ((2:ℝ)^(n+2)) _,← div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro a ha
  have fact : (∏ i, ((a i).factorial : ℝ)) * (Nat.multinomial univ a : ℝ) = ((2*r).factorial : ℝ) := by
    exact_mod_cast ((Nat.multinomial_spec univ a).trans (congrArg Nat.factorial (mem_piAntidiag.mp ha).1))
  have hprod : (∏ i, ((a i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by positivity
  have hk : ((2*r).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (∫ y : Fin (n+1) → ℝ, Real.exp (-Stage4.L y) * ∏ i, (y i)^(a i)) *
    shiftedSpatialTerm (0 : Fin (n+1) → ℝ) q 0 a * fact

private lemma periodic_parts (q : Profile) (i j : ℕ) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv i q.pullback x * iteratedDeriv (j + 1) q.pullback x) =
      -(∫ x in (0 : ℝ)..1, iteratedDeriv (i + 1) q.pullback x * iteratedDeriv j q.pullback x) := by
  let D (k : ℕ) := iteratedDeriv k q.pullback
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (D k) (D (k + 1) x) x := by
    dsimp only [D]
    rw [iteratedDeriv_succ]
    exact (((q.spatialDeriv k).smooth.differentiable (by simp)) _).hasDerivAt
  have hc (k : ℕ) : Continuous (D k) := (q.spatialDeriv k).smooth.continuous
  have hp (k : ℕ) : D k 1 = D k 0 := by
    change (q.spatialDeriv k).pullback 1 = (q.spatialDeriv k).pullback 0
    simp [Profile.pullback, AddCircle.coe_period]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd i t) (fun t _ => hd j t) ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
  simpa only [hp, sub_self, zero_sub] using h

private theorem even_pair (q : Profile) (r i : ℕ) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv i q.pullback x * iteratedDeriv (i + 2 * r) q.pullback x) =
      (-1 : ℝ) ^ r * ∫ x in (0 : ℝ)..1, iteratedDeriv (i + r) q.pullback x ^ 2 := by
  induction r generalizing i with
  | zero => simp [pow_two]
  | succ r ih =>
    have h := periodic_parts q i (i + 1 + 2 * r)
    rw [show i + 2 * (r + 1) = i + 1 + 2 * r + 1 by omega, h, ih (i + 1),
      show i + 1 + r = i + (r + 1) by omega, pow_succ]
    ring

private lemma cycle_even_pairing (r : ℕ) (q : Profile) :
    (∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * iteratedDeriv (2 * r) q.pullback x) =
      (-1 : ℝ) ^ r * momentQ r q := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    show momentQ r q = _ from (momentQ_hasSum r q).tsum_eq]
  change _ = (-1 : ℝ) ^ r * ∫ x in (0 : ℝ)..1, iteratedDeriv r q.pullback x ^ 2
  simpa only [zero_add, iteratedDeriv_zero] using even_pair q r 0

private lemma cycle_length_two (y : Fin 1 → ℝ) : Stage4.L y = 2*|y 0| := by
  simp [Stage4.L,Stage4.vertex,sum_range_succ,two_mul]

private lemma cycle_moment_two (r : ℕ) :
    (∫ y : Fin 1 → ℝ, Real.exp (-Stage4.L y) * y 0 ^ (2*r)) =
      2 * ((2:ℝ)⁻¹)^(2*r+1) * (2*r).factorial := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp e.measurableEmbedding
    (fun t : ℝ => |t|^(2*r) * Real.exp (-(2*|t|)))
  change (∫ y : Fin 1 → ℝ, |y 0|^(2*r) * Real.exp (-(2*|y 0|))) = _ at hp
  calc
    _ = ∫ y : Fin 1 → ℝ, |y 0|^(2*r) * Real.exp (-(2*|y 0|)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [cycle_length_two, pow_abs_two_mul,mul_comm]
    _ = _ := hp.trans (stage4_laplace_abs_moment (by norm_num : (0:ℝ)<2) _)

theorem quadratic_local_coefficient : ∀ (r : ℕ) (q : Profile), localC 2 r q = (-1 : ℝ) ^ r * momentQ r q / (2 : ℝ) ^ (2 * r + 2) := by
  intro r q
  classical
  have hsingle : piAntidiag (univ : Finset (Fin 1)) (2*r) = {fun _ => 2*r} := by
    ext a
    rw [mem_piAntidiag,Finset.mem_singleton]
    simp only [Fintype.sum_unique]
    constructor
    · intro ha; funext i; simpa [Subsingleton.elim i default] using ha
    · intro ha; rw [ha]; simp
  have h := local_coefficient_formula 0 r q
  change localC 2 r q = _ at h
  rw [hsingle, sum_singleton] at h
  change localC 2 r q = ((∫ y : Fin 1 → ℝ, Real.exp (-Stage4.L y) * ∏ i, y i^(2*r)) /
    (∏ _ : Fin 1, ((2*r).factorial:ℝ))) *
    shiftedSpatialTerm (0 : Fin 1 → ℝ) q 0 (fun _ => 2*r) / (2:ℝ)^2 at h
  have hmon (y : Fin 1 → ℝ) : (∏ i, y i^(2*r)) = y 0^(2*r) := Fin.prod_univ_one _
  have hfac : (∏ _ : Fin 1, ((2*r).factorial:ℝ)) = ((2*r).factorial:ℝ) := Fin.prod_univ_one _
  simp_rw [hmon,hfac] at h
  have hsp : shiftedSpatialTerm (0 : Fin 1 → ℝ) q 0 (fun _ => 2*r) =
      (∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * iteratedDeriv (2*r) q.pullback x) := by
    simp only [shiftedSpatialTerm, Fintype.prod_unique, zero_mul,add_zero]
  rw [hsp,cycle_even_pairing,cycle_moment_two] at h
  rw [h]
  have hf : ((2*r).factorial:ℝ) ≠ 0 := by positivity
  rw [inv_pow]
  rw [pow_succ (2:ℝ) (2*r+1), pow_succ (2:ℝ) (2*r)]
  field_simp

end KdV.Stage5
