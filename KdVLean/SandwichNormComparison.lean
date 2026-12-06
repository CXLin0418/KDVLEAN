import KdVLean.SandwichAdmissibility

/-!
# Two-sided HS/Sobolev comparison and a uniform initial threshold

Stage 2, S2-02. The rough Fourier representative is interpreted through the
existing weighted L² coordinate. All integrals use Lebesgue measure on the line.
-/

noncomputable section

open MeasureTheory KdV.OperatorIdeals

namespace KdV

/-- The H-minus-one Fourier density is the squared norm of its L² coordinate. -/
theorem hMinusOne_fourier_density_eq (q : HMinusOne) (ξ : ℝ) :
    ‖hMinusOneFourier q ξ‖ ^ 2 / (1 + ξ ^ 2) = ‖(q.val : ℝ → ℂ) ξ‖ ^ 2 := by
  rw [norm_hMinusOneFourier_sq, mul_div_cancel_left₀ _ (by positivity)]

/-- The source Fourier density is integrable for every real H-minus-one profile. -/
theorem integrable_hMinusOne_fourier_density (q : HMinusOne) :
    Integrable (fun ξ : ℝ => ‖hMinusOneFourier q ξ‖ ^ 2 / (1 + ξ ^ 2)) := by
  simpa only [hMinusOne_fourier_density_eq] using (Lp.memLp q.val).norm.integrable_sq

/-- The exact rough-profile H-minus-one norm formula in the angular Fourier convention. -/
theorem norm_hMinusOne_sq_eq_integral (q : HMinusOne) :
    ‖q‖ ^ 2 = ∫ ξ : ℝ, ‖hMinusOneFourier q ξ‖ ^ 2 / (1 + ξ ^ 2) := by
  simp_rw [hMinusOne_fourier_density_eq]
  exact l2_norm_sq q.val

/-- The pointwise lower comparison of the two integrable Fourier densities. -/
theorem hMinusOne_fourier_density_div_le (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (q : HMinusOne) (ξ : ℝ) :
    (‖hMinusOneFourier q ξ‖ ^ 2 / (1 + ξ ^ 2)) / (4 * κ ^ 2) ≤
      ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) := by
  rw [div_div]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  have hk2 : 1 ≤ κ ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr hk2)]

/-- Integrating the lower weight comparison is legitimate for rough profiles. -/
theorem hMinusOne_norm_sq_div_le_integral (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (q : HMinusOne) :
    ‖q‖ ^ 2 / (4 * κ ^ 2) ≤
      ∫ ξ : ℝ, ‖hMinusOneFourier q ξ‖ ^ 2 / (ξ ^ 2 + 4 * κ ^ 2) := by
  simpa only [integral_div, ← norm_hMinusOne_sq_eq_integral] using
    integral_mono ((integrable_hMinusOne_fourier_density q).div_const (4 * κ ^ 2))
      (integrable_hMinusOneFourier_resolvent_norm κ hκ q)
      (hMinusOne_fourier_density_div_le κ hκ hκ1 q)

/-- S2-02: the lower HS bound in the source normalization, without a smallness assumption. -/
theorem A_hsNorm_sq_lower (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ) (q : HMinusOne) :
    ‖q‖ ^ 2 / (4 * κ ^ 3) ≤ ‖A κ hκ q‖ ^ 2 := by
  rw [A_hsNorm_sq, inv_mul_eq_div, le_div_iff₀ hκ]
  convert hMinusOne_norm_sq_div_le_integral κ hκ hκ1 q using 1
  field_simp

/-- S2-02: both HS/Sobolev inequalities, with the sharper line-specific upper constant. -/
theorem A_hsNorm_sq_comparison (κ : ℝ) (hκ : 0 < κ) (hκ1 : 1 ≤ κ)
    (q : HMinusOne) :
    ‖q‖ ^ 2 / (4 * κ ^ 3) ≤ ‖A κ hκ q‖ ^ 2 ∧
      ‖A κ hκ q‖ ^ 2 ≤ ‖q‖ ^ 2 / κ :=
  ⟨A_hsNorm_sq_lower κ hκ hκ1 q, A_hsNorm_sq_le κ hκ hκ1 q⟩

/-- The common spectral threshold determined solely by an initial norm bound. -/
def initialKappa (M : ℝ) : ℝ := 1 + 90 * M ^ 2

/-- The common threshold is at least one, also for a zero bound. -/
theorem one_le_initialKappa (M : ℝ) : 1 ≤ initialKappa M :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg M))

/-- Positivity follows from the common threshold rather than an extra family hypothesis. -/
theorem initialKappa_pos (M : ℝ) : 0 < initialKappa M :=
  lt_of_lt_of_le zero_lt_one (one_le_initialKappa M)

/-- The strict numerical estimate at every parameter above the common threshold. -/
theorem normBound_sq_div_lt (M κ : ℝ) (hκ : 0 < κ) (hlarge : initialKappa M ≤ κ) :
    M ^ 2 / κ < 1 / 90 := by
  rw [div_lt_iff₀ hκ]
  nlinarith only [show 1 + 90 * M ^ 2 ≤ κ from hlarge]

/-- A norm bound gives the common initial HS bound for every sufficiently large parameter. -/
theorem A_hsNorm_sq_le_of_norm_le (M κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa M ≤ κ) (q : HMinusOne) (hq : ‖q‖ ≤ M) :
    ‖A κ hκ q‖ ^ 2 ≤ M ^ 2 / κ := by
  refine (A_hsNorm_sq_le κ hκ ((one_le_initialKappa M).trans hlarge) q).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg q) hq 2) hκ.le

/-- The strict initial smallness bound, uniform over every norm-bounded family. -/
theorem A_hsNorm_sq_lt_of_norm_le (M κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa M ≤ κ) (q : HMinusOne) (hq : ‖q‖ ≤ M) :
    ‖A κ hκ q‖ ^ 2 < 1 / 90 :=
  (A_hsNorm_sq_le_of_norm_le M κ hκ hlarge q hq).trans_lt
    (normBound_sq_div_lt M κ hκ hlarge)

/-- S2-02 family form: one initial threshold works for all profiles, including an empty family. -/
theorem initial_hsNorm_sq_bound (Q : Set (SchwartzMap ℝ ℝ)) (M κ : ℝ)
    (hκ : 0 < κ) (hlarge : initialKappa M ≤ κ)
    (hQ : ∀ q ∈ Q, ‖schwartzToHMinusOne q‖ ≤ M) :
    ∀ q ∈ Q, ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 ≤ M ^ 2 / κ ∧
      M ^ 2 / κ < 1 / 90 :=
  fun q hq => ⟨A_hsNorm_sq_le_of_norm_le M κ hκ hlarge _ (hQ q hq),
    normBound_sq_div_lt M κ hκ hlarge⟩

end KdV
