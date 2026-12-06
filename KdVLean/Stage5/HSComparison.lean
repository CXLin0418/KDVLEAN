import KdVLean.Stage5.SandwichHS

/-! Parameter-uniform comparisons for the periodic Hilbert–Schmidt sandwich. -/

noncomputable section
namespace KdV.Stage5

/-- Keeping just the zeroth mode in the convergent nonnegative resolvent mass. -/
theorem resolventMass_mean_le (κ : ℝ) : 0 < κ → ∀ u : Sobolev (-1),
    ‖physicalCoeff (-1) 0 u.val‖ ^ 2 / (4 * κ ^ 2) ≤ resolventMass κ u := by
  intro hκ u
  calc
    _ = resolventWeight (2 * κ) 0 * ‖physicalCoeff (-1) 0 u.val‖ ^ 2 := by
      norm_num [resolventWeight, frequency, mul_pow, div_eq_mul_inv, mul_comm]
    _ ≤ _ := (resolventMass_hasSum κ hκ u).summable.le_tsum 0
      (fun j _ => by unfold resolventWeight; positivity)

/-- Uniform hyperbolic comparison at and above unit parameter. -/
theorem periodic_coth_comparison (κ : ℝ) : 1 ≤ κ →
    1 ≤ Real.cosh (κ / 2) / Real.sinh (κ / 2) ∧
    Real.cosh (κ / 2) / Real.sinh (κ / 2) + κ / (2 * Real.sinh (κ / 2) ^ 2) ≤ 5 := by
  intro hκ
  have hx : 0 < κ / 2 := by linarith
  have hs := Real.sinh_pos_iff.mpr hx
  have hlin := Real.self_le_sinh_iff.mpr hx.le
  have hdiff := Real.cosh_sub_sinh (κ / 2)
  have hexp : Real.exp (-(κ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · apply (le_div_iff₀ hs).mpr
    linarith [Real.exp_pos (-(κ / 2))]
  have hc : Real.cosh (κ / 2) / Real.sinh (κ / 2) ≤ 3 := (div_le_iff₀ hs).mpr (by linarith)
  have hsq := pow_le_pow_left₀ hx.le hlin 2
  have hm : κ / (2 * Real.sinh (κ / 2) ^ 2) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (by linarith : 0 ≤ κ)])
  linarith

/-- A periodic resolvent moment is bounded by its derivative mass divided by 4κ². -/
theorem spectralI_le_moment (n : ℕ) (κ : ℝ) : 0 < κ → ∀ q : Profile,
    spectralI n κ q ≤ momentQ n q / (4 * κ ^ 2) := by
  intro hκ q
  have h := (spectralI_summable n κ q hκ).tsum_le_tsum
    (fun j => div_le_div_of_nonneg_left (mul_nonneg ((even_two_mul n).pow_nonneg (frequency j)) (sq_nonneg ‖q.coeff j‖))
      (by positivity : 0 < 4 * κ ^ 2) (le_add_of_nonneg_left (sq_nonneg (frequency j))))
    ((momentQ_hasSum n q).summable.div_const (4 * κ ^ 2))
  simpa only [spectralI, momentQ, tsum_div_const] using h

private theorem parameter_pos (κ : ℝ) (hκ : 1 ≤ κ) : 0 < κ :=
  lt_of_lt_of_le zero_lt_one hκ

/-- Two-sided spectral comparison for the real H⁻¹ extension, with the uniform factor five. -/
theorem sandwich_hs_comparison : ∀ (κ : ℝ) (hκ : 1 ≤ κ) (u : Sobolev (-1)),
    resolventMass κ u / κ ≤ ‖sandwichHS κ (parameter_pos κ hκ) u‖ ^ 2 ∧
    ‖sandwichHS κ (parameter_pos κ hκ) u‖ ^ 2 ≤ 5 / κ * resolventMass κ u ∧
    5 / κ * resolventMass κ u ≤ 5 / κ * ‖u‖ ^ 2 := by
  intro κ hκ u
  have hk := lt_of_lt_of_le zero_lt_one hκ
  have hs := Real.sinh_pos_iff.mpr (show 0 < κ / 2 by positivity)
  obtain ⟨hlo, hhi⟩ := periodic_coth_comparison κ hκ
  have hI : 0 ≤ resolventMass κ u := tsum_nonneg fun j => by unfold resolventWeight; positivity
  have hm : 0 ≤ meanFactor κ := by unfold meanFactor; positivity
  rw [sandwich_hs_norm_sq]
  have hmean := (div_le_iff₀ (by positivity : 0 < 4 * κ ^ 2)).mp (resolventMass_mean_le κ hk u)
  have hcoef : quadraticFactor κ + meanFactor κ * (4 * κ ^ 2) ≤ 5 / κ := by
    apply (le_div_iff₀ hk).mpr
    convert hhi using 1
    unfold quadraticFactor meanFactor
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo hk.le) hI
    calc
      _ = (1 / κ) * resolventMass κ u := by ring
      _ ≤ quadraticFactor κ * resolventMass κ u := hl
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hm (sq_nonneg _))
  · calc
      _ ≤ quadraticFactor κ * resolventMass κ u + meanFactor κ * (resolventMass κ u * (4 * κ ^ 2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hmean hm) _
      _ = (quadraticFactor κ + meanFactor κ * (4 * κ ^ 2)) * resolventMass κ u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hI
  · have hw : (4 * κ ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by nlinarith [sq_nonneg (κ - 1)])
    exact mul_le_mul_of_nonneg_left (by simpa only [max_eq_left hw, one_mul] using resolventMass_le κ hk u)
      (by positivity)

/-- Uniform smooth L² bound with the unit-period mass and constant 5/(4κ³). -/
theorem sandwich_hs_l2_bound : ∀ (κ : ℝ) (hκ : 1 ≤ κ) (q : Profile),
    ‖sandwichHS κ (parameter_pos κ hκ) (toSobolev (-1) q)‖ ^ 2 ≤
      5 / (4 * κ ^ 3) * (∫ x in (0 : ℝ)..1, q.pullback x ^ 2) := by
  intro κ hκ q
  have hk := lt_of_lt_of_le zero_lt_one hκ
  have h := (sandwich_hs_comparison κ hκ (toSobolev (-1) q)).2.1
  rw [resolventMass_toSobolev] at h
  have hm : momentQ 0 q = ∫ x in (0 : ℝ)..1, q.pullback x ^ 2 := by
    simpa [momentQ] using (fourierCoeff_parseval q).tsum_eq
  have hi := spectralI_le_moment 0 κ hk q
  rw [hm] at hi
  exact h.trans ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 5 / κ)).trans_eq (by ring))

end KdV.Stage5
