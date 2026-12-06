import KdVLean.Stage5.DegreeTail
import KdVLean.Stage4.CoefficientComparison
import KdVLean.Stage5.Bracket

/-! Fixed-profile expansion and conservation of the periodic Hamiltonian coefficients. -/

noncomputable section
open MeasureTheory Finset
namespace KdV.Stage5

private lemma shifted_degree_sum (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, f (j+3)) = ∑ ℓ ∈ Icc 3 (m+2), f ℓ := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show m+2+1-3=m by omega]
  simp only [Nat.add_comm 3]

private lemma coefficient_sum_range (m : ℕ) (κ : ℝ) (q : Profile) :
    (∑ j ∈ Icc 1 m, (-1:ℝ)^j*P j q / (2*κ)^(2*j+3)) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j*P j q / (2*κ)^(2*j+3) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ']
  simp [P_zero, Nat.add_comm 1]

private lemma quadratic_sum (m : ℕ) (q : Profile) (κ : ℝ) :
    (1 / 2 : ℝ) * cycleCoeffSum 0 m q κ = ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * momentQ j q / (2 * κ) ^ (2 * j + 3) := by
  rw [cycleCoeffSum, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [zero_add, Nat.mul_zero, quadratic_local_coefficient]
  rw [show 3 + 2 * j = 2 * j + 3 by omega, mul_pow, pow_succ (2 : ℝ) (2 * j + 2)]
  ring

theorem retained_local_sum : ∀ (m : ℕ) (q : Profile) (κ : ℝ),
    (∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 2) / ((i + 2 : ℕ) : ℝ) * cycleCoeffSum i (m - i) q κ) =
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * H j q / (2 * κ) ^ (2 * j + 3) := by
  intro m q κ
  let f := fun ℓ : ℕ => ∑ r ∈ range (m + 3 - ℓ),
    (-1 : ℝ) ^ ℓ * localC ℓ r q / ((ℓ : ℝ) * κ ^ (2 * ℓ - 1 + 2 * r))
  have hs (i : ℕ) (hi : i ∈ range m) : (-1 : ℝ) ^ ((i + 1) + 2) / (((i + 1) + 2 : ℕ) : ℝ) *
      cycleCoeffSum (i + 1) (m - (i + 1)) q κ = f (i + 3) := by
    have hm := mem_range.mp hi
    dsimp only [cycleCoeffSum, f]
    rw [show m - (i + 1) + 1 = m + 3 - (i + 3) by omega, mul_sum]
    apply sum_congr rfl
    intro r _
    rw [show 2 * (i + 1) + 3 + 2 * r = 2 * (i + 3) - 1 + 2 * r by omega]
    ring
  rw [sum_range_succ']
  simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_ofNat, neg_one_sq]
  rw [sum_congr rfl hs, shifted_degree_sum, quadratic_sum]
  change (∑ ℓ ∈ Icc 3 (m + 2), ∑ r ∈ range (m + 3 - ℓ), _) + _ = _
  rw [regroup_local_coefficients, coefficient_sum_range, add_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [H, mul_add, add_div]

private lemma retained_errors (m : ℕ) (q : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ) (hκ : 2 ≤ κ),
      |(∑ n ∈ range (m + 1), alphaTerm κ (by linarith) n (toSobolev (-1) q)) -
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * H j q / (2 * κ) ^ (2 * j + 3)| ≤ C / κ ^ (2 * m + 5) := by
  choose D hD hbound using fun n => trace_taylor_asymptotic n (m - n) q
  let w := fun n : ℕ => (-1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)
  refine ⟨∑ n ∈ range (m + 1), |w n| * D n, sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hD n)), ?_⟩
  intro κ hκ
  have hk : 0 < κ := by linarith
  rw [← retained_local_sum, ← sum_sub_distrib, sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n hn
  have hn' := mem_range.mp hn
  have h := hbound n κ hκ
  rw [show 2 * n + 2 * (m - n) + 5 = 2 * m + 5 by omega] at h
  let T := powerTrace κ hk n (toSobolev (-1) q)
  let R := cycleCoeffSum n (m - n) q κ
  have hr : |T.re - R| ≤ ‖T - (R : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (T - (R : ℂ))
  change |w n * T.re - w n * R| ≤ _
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hr.trans h) (abs_nonneg _)

theorem alpha_fixedProfile_expansion : ∀ (m : ℕ) (q : Profile), ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ) (hκ : 0 < κ),
    kappaStar ‖toSobolev 0 q‖ ≤ κ →
      |alpha κ hκ (toSobolev (-1) q) -
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * H j q / (2 * κ) ^ (2 * j + 3)| ≤ C / κ ^ (2 * m + 5) := by
  intro m q
  obtain ⟨C, hC, hret⟩ := retained_errors m q
  let D := (5 / 4 : ℝ) * ‖toSobolev 0 q‖ ^ 2 * ‖q.toContinuousMap‖ ^ (m + 1)
  refine ⟨C + D, add_nonneg hC (by dsimp [D]; positivity), ?_⟩
  intro κ hκ hk
  let f := fun n => alphaTerm κ hκ n (toSobolev (-1) q)
  let p := ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * H j q / (2 * κ) ^ (2 * j + 3)
  let tail := ∑' k, f (k + (m + 1))
  have hsmall := sandwich_hs_le_third _ (norm_nonneg _) κ hκ hk q le_rfl
  have hd : toSobolev (-1) q ∈ alphaDomain κ hκ := hsmall.trans_lt (by norm_num)
  have hf := alphaTerm_norm_summable κ hκ _ hd
  have hsum : alpha κ hκ (toSobolev (-1) q) = (∑ n ∈ range (m + 1), f n) + tail :=
    (hf.of_norm.sum_add_tsum_nat_add (m + 1)).symm
  have ht : |tail| ≤ D / κ ^ (2 * m + 5) := by
    have hnorm : Summable (fun k => ‖f (k + (m + 1))‖) := (summable_nat_add_iff (m + 1)).mpr hf
    change ‖∑' k, f (k + (m + 1))‖ ≤ _
    exact (norm_tsum_le_tsum_norm hnorm).trans (fixed_degree_tail q m κ hκ hk)
  have hk' : 2 ≤ κ := (le_max_left _ _).trans hk
  change |alpha κ hκ (toSobolev (-1) q) - p| ≤ _
  rw [hsum, add_sub_right_comm, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hret κ hk') ht)

private def alphaValue (q : Profile) (κ : ℝ) : ℝ :=
  if hκ : 0 < κ then alpha κ hκ (toSobolev (-1) q) else 0

theorem H_conserved : ∀ (m : ℕ) (q : ℝ → Profile), IsPeriodicSolution q →
    ∀ t : ℝ, H m (q t) = H m (q 0) := by
  intro m q hq t
  obtain ⟨C, hC, ht⟩ := alpha_fixedProfile_expansion m (q t)
  obtain ⟨D, hD, hzero⟩ := alpha_fixedProfile_expansion m (q 0)
  let K (p : Profile) := kappaStar ‖toSobolev 0 p‖
  have hK (p : Profile) : 1 ≤ K p := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  apply stage4_scaled_coefficients_agree m (fun j => H j (q t)) (fun j => H j (q 0))
    (alphaValue (q t)) (alphaValue (q 0)) (K (q t)) (K (q 0)) (K (q 0)) C D
    (hK _) (hK _) hC hD _ _ _ m le_rfl
  · intro κ hk
    have hκ : 0 < κ := zero_lt_one.trans_le ((hK _).trans hk)
    simpa only [alphaValue, dite_eq_left hκ] using ht κ hκ hk
  · intro κ hk
    have hκ : 0 < κ := zero_lt_one.trans_le ((hK _).trans hk)
    simpa only [alphaValue, dite_eq_left hκ] using hzero κ hκ hk
  · intro κ hk
    have hκ : 0 < κ := zero_lt_one.trans_le ((hK _).trans hk)
    have h := alpha_conserved_above_kappaStar _ (norm_nonneg _) κ hκ hk {q 0} (fun _ => q) (fun _ _ => hq)
      (fun _ h => (Set.mem_singleton_iff.mp h).symm) (fun _ h => (Set.mem_singleton_iff.mp h) ▸ le_rfl)
      (q 0) (Set.mem_singleton _) t
    simpa only [alphaValue, dite_eq_left hκ] using h

end KdV.Stage5
