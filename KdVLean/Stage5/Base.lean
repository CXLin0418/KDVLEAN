import KdVLean.Stage5.Negative

/-! Periodic first-moment transport and trace remainders in the nonnegative base range. -/

noncomputable section
open MeasureTheory Set KdV.OperatorIdeals
namespace KdV.Stage5

theorem spectralI_succ (n : ℕ) (κ : ℝ) : 0 < κ → ∀ q : Profile, spectralI (n + 1) κ q =
    momentQ n q - 4 * κ ^ 2 * spectralI n κ q := by
  intro hκ q
  have hs := ((momentQ_hasSum n q).summable.hasSum).sub ((spectralI_summable n κ q hκ).hasSum.mul_left (4 * κ ^ 2))
  apply HasSum.unique (spectralI_summable (n + 1) κ q hκ).hasSum
  convert hs using 1
  · funext j
    rw [Nat.mul_add, pow_add]
    field_simp [show frequency j ^ 2 + 4 * κ ^ 2 ≠ 0 by positivity]
    ring
  · rfl

private theorem op_majorant (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℕ) :
    let a := ‖sandwichHS κ hκ u‖
    let b := ‖toOperator (fourierBasis (T := (1 : ℝ))) (sandwichHS κ hκ u)‖
    ‖alphaTerm κ hκ (n + 1) u‖ ≤ b ^ n * (a ^ 2 * b / 3) := by
  dsimp only
  have hp := (RCLike.norm_re_le_norm (powerTrace κ hκ (n + 1) u)).trans (norm_powerTrace_le κ hκ (n + 1) u)
  simp only [alphaTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
    one_div, ← div_eq_inv_mul]
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity) (hp.trans_eq ?_) (by norm_num)
    (by exact_mod_cast (show 3 ≤ n + 1 + 2 by omega))
  ring

theorem nonlinear_op_bound : ∀ (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)), ‖sandwichHS κ hκ u‖ ≤ 1 / 3 →
    let a := ‖sandwichHS κ hκ u‖
    let b := ‖toOperator (fourierBasis (T := (1 : ℝ))) (sandwichHS κ hκ u)‖
    |nonlinearTrace κ hκ u| ≤ a ^ 2 * b / (3 * (1 - b)) ∧ a ^ 2 * b / (3 * (1 - b)) ≤ a ^ 2 * b / 2 := by
  intro κ hκ u hm a b
  have hb : b ≤ 1 / 3 := (norm_toOperator_le _ _).trans hm
  have h1 : b < 1 := hb.trans_lt (by norm_num)
  constructor
  · rw [nonlinearTrace, ← Real.norm_eq_abs]
    convert tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (show 0 ≤ b from norm_nonneg _) h1).mul_right
      (a ^ 2 * b / 3)) (op_majorant κ hκ u) using 1
    rw [div_mul_eq_div_div, div_eq_mul_inv, mul_comm]
  · apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (by norm_num)
    linarith

private theorem mass_bound (q : ℝ → Profile) (hq : IsPeriodicSolution q) (B : ℝ)
    (hB : ‖toSobolev 0 (q 0)‖ ≤ B) (t : ℝ) : ‖toSobolev 0 (q t)‖ ≤ B := by
  have h := mass_conserved q hq t
  rw [mass_eq_norm_zero_sq, mass_eq_norm_zero_sq] at h
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).le.trans hB

private theorem smooth_split (κ : ℝ) (hκ : 0 < κ) (q : Profile)
    (hm : ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ≤ 1 / 3) :
    alpha κ hκ (toSobolev (-1) q) = (1 / 2 : ℝ) * (quadraticFactor κ * spectralI 0 κ q +
      meanFactor κ * ‖q.coeff 0‖ ^ 2) + nonlinearTrace κ hκ (toSobolev (-1) q) := by
  rw [alpha_quadratic_split κ hκ _ (hm.trans_lt (by norm_num)), sandwich_hs_norm_sq,
    resolventMass_toSobolev, physicalCoeff_toSobolev]

theorem base_I_difference : ∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B ≤ κ →
    ∀ q : ℝ → Profile, IsPeriodicSolution q → ‖toSobolev 0 (q 0)‖ ≤ B → ∀ t : ℝ,
    spectralI 1 κ (q t) - spectralI 1 κ (q 0) =
      8 * κ ^ 3 * Real.tanh (κ / 2) *
        (nonlinearTrace κ hκ (toSobolev (-1) (q t)) - nonlinearTrace κ hκ (toSobolev (-1) (q 0))) := by
  intro B hB κ hκ hk q hq hb t
  have hm (s : ℝ) := sandwich_hs_le_third B hB κ hκ hk (q s) (mass_bound q hq B hb s)
  have hc := alpha_conserved_above_kappaStar B hB κ hκ hk {q 0} (fun _ => q) (fun _ _ => hq)
    (fun _ h => (mem_singleton_iff.mp h).symm) (fun _ h => (mem_singleton_iff.mp h) ▸ hb) (q 0) rfl t
  change alpha κ hκ (toSobolev (-1) (q t)) = alpha κ hκ (toSobolev (-1) (q 0)) at hc
  rw [smooth_split κ hκ _ (hm t), smooth_split κ hκ _ (hm 0), mean_conserved q hq t] at hc
  rw [spectralI_succ 0 κ hκ (q t), spectralI_succ 0 κ hκ (q 0), mass_conserved q hq t,
    Real.tanh_eq_sinh_div_cosh]
  have hs := Real.sinh_pos_iff.mpr (show 0 < κ / 2 by positivity)
  have hcos := Real.cosh_pos (κ / 2)
  unfold quadraticFactor at hc
  field_simp [hκ.ne', hs.ne', hcos.ne'] at hc ⊢
  linear_combination -4 * κ ^ 2 * hc

private theorem scaled_errors (B κ : ℝ) (hB : 0 ≤ B) (hk : 1 ≤ κ) (hκ : 0 < κ) (q : Profile)
    (hb : ‖toSobolev 0 q‖ ≤ B) (hs : ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ≤ 1 / 3) :
    8 * κ ^ 3 * |nonlinearTrace κ hκ (toSobolev (-1) q)| ≤ 10 * B ^ 3 * κ ^ (-3/2 : ℝ) ∧
    8 * κ ^ 3 * |nonlinearTrace κ hκ (toSobolev (-1) q)| ≤ 5 * B ^ 2 * ‖q.toContinuousMap‖ / κ ^ 2 := by
  let a := ‖sandwichHS κ hκ (toSobolev (-1) q)‖
  let b := ‖toOperator (fourierBasis (T := (1 : ℝ))) (sandwichHS κ hκ (toSobolev (-1) q))‖
  let d := κ ^ (3/2 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hκ _
  have hd2 : d ^ 2 = κ ^ 3 := by
    dsimp only [d]
    rw [← Real.rpow_mul_natCast hκ.le]
    norm_num
  have hm : (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) = ‖toSobolev 0 q‖ ^ 2 := by
    rw [← mass_eq_norm_zero_sq]
    simpa [momentQ] using (fourierCoeff_parseval q).tsum_eq.symm
  have hsq : a ^ 2 ≤ 5 * B ^ 2 / (4 * κ ^ 3) := by
    have h := sandwich_hs_l2_bound κ hk q
    rw [hm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by positivity : 0 ≤ 5 / (4 * κ ^ 3))).trans_eq (by ring))
  have hhs : a ≤ 2 * B / d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow, hd2, mul_pow]
    refine hsq.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg B) (pow_nonneg hκ.le 3)]
  have hN : |nonlinearTrace κ hκ (toSobolev (-1) q)| ≤ a ^ 2 * b / 2 :=
    (nonlinear_op_bound κ hκ _ hs).1.trans (nonlinear_op_bound κ hκ _ hs).2
  have hscale (D : ℝ) (hD : b ≤ D) :
      8 * κ ^ 3 * |nonlinearTrace κ hκ (toSobolev (-1) q)| ≤ 5 * B ^ 2 * D := by
    have hd' : 0 ≤ D := (norm_nonneg _).trans hD
    calc
      _ ≤ 8 * κ ^ 3 * (a ^ 2 * b / 2) := by gcongr
      _ ≤ 8 * κ ^ 3 * ((5 * B ^ 2 / (4 * κ ^ 3)) * D / 2) := by gcongr
      _ = _ := by field_simp; ring
  constructor
  · refine (hscale _ ((show b ≤ a from norm_toOperator_le _ _).trans hhs)).trans_eq ?_
    rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hκ.le]
    dsimp only [d]
    ring
  · have hop : b ≤ (κ ^ 2)⁻¹ * ‖q.toContinuousMap‖ := by
      dsimp only [b]
      rw [sandwichHS_toOperator_smooth]
      exact smoothSandwich_norm_le κ hκ q
    exact (hscale _ hop).trans_eq (by ring)

theorem base_I_errors : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 0 ≤ B → ∀ (κ : ℝ), kappaStar B ≤ κ →
    ∀ q : ℝ → Profile, IsPeriodicSolution q → ‖toSobolev 0 (q 0)‖ ≤ B →
    (∀ t : ℝ, |spectralI 1 κ (q t) - spectralI 1 κ (q 0)| ≤ C * B ^ 3 * κ ^ (-3/2 : ℝ)) ∧
    (∀ D : ℝ, 0 ≤ D → (∀ t : ℝ, ‖(q t).toContinuousMap‖ ≤ D) →
      ∀ t : ℝ, |spectralI 1 κ (q t) - spectralI 1 κ (q 0)| ≤ C * B ^ 2 * D / κ ^ 2) := by
  refine ⟨20, by norm_num, ?_⟩
  intro B hB κ hk q hq hb
  have hk₂ : 2 ≤ κ := (le_max_left _ _).trans hk
  have hκ : 0 < κ := by linarith
  let N := fun t : ℝ => nonlinearTrace κ hκ (toSobolev (-1) (q t))
  have hscale (s : ℝ) := scaled_errors B κ hB (by linarith) hκ (q s) (mass_bound q hq B hb s)
    (sandwich_hs_le_third B hB κ hκ hk _ (mass_bound q hq B hb s))
  have hdiff (t : ℝ) : |spectralI 1 κ (q t) - spectralI 1 κ (q 0)| ≤ 8 * κ ^ 3 * |N t| + 8 * κ ^ 3 * |N 0| := by
    rw [base_I_difference B hB κ hκ hk q hq hb t, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 8 * κ ^ 3), ← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans (abs_sub _ _)
  constructor
  · intro t
    linarith only [hdiff t, (hscale t).1, (hscale 0).1]
  · intro D hD hsup t
    have hup (s : ℝ) : 8 * κ ^ 3 * |N s| ≤ 5 * B ^ 2 * D / κ ^ 2 :=
      (hscale s).2.trans (by gcongr; exact hsup s)
    have hn : 0 ≤ B ^ 2 * D / κ ^ 2 := by positivity
    calc
      _ ≤ _ := (hdiff t).trans (add_le_add (hup t) (hup 0))
      _ = 10 * (B ^ 2 * D / κ ^ 2) := by ring
      _ ≤ 20 * (B ^ 2 * D / κ ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hn
      _ = _ := by ring

end KdV.Stage5
