import KdVLean.AlphaQuadraticExpansion
import KdVLean.Stage4.DegreeTail

/-! The first rational moment on bounded real Schwartz trajectories. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4 OperatorIdeals

/-- The difference of the rational moments is the source's integral of the Fourier difference. -/
theorem stage4_I_one_sub (κ : ℝ) (hκ : 0 < κ) (q p : Profile) :
    I 1 κ q - I 1 κ p = ∫ ξ : ℝ, ξ^2 *
      (‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2 -
       ‖angularFourierSchwartz (schwartzComplexify p) ξ‖^2) / (ξ^2+4*κ^2) := by
  rw [I, I, ← integral_sub (stage4_I_integrable 1 κ hκ q) (stage4_I_integrable 1 κ hκ p)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [Nat.mul_one, mul_sub, sub_div]

private theorem Q_zero_eq_mass_sq (q : Profile) :
    Q 0 q = ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  simpa [Q] using (schwartz_real_norm_toL2_sq q).symm

/-- Geometric tail bound starting at degree three, before using either operator estimate. -/
private theorem stage4_N_product (κ : ℝ) (hκ : 0 < κ) (q : Profile)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    |N κ hκ q| ≤ ‖A κ hκ (schwartzToHMinusOne q)‖^2 * ‖sandwichSchwartz κ hκ q‖ / 2 := by
  have hinc : ‖sandwichSchwartz κ hκ q‖ ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ := by
    rw [← A_eq_sandwich_schwartz]
    exact norm_toOperator_le _ _
  have hop := hinc.trans hsmall
  have ht := stage4_value_degree_tail κ hκ q 1 (hop.trans_lt (by norm_num))
  simp only [alphaTraceTerm_eq_ofReal, Complex.norm_real, Nat.cast_one, pow_one] at ht
  have hN := norm_tsum_le_tsum_norm ht.1
  rw [Real.norm_eq_abs] at hN
  refine hN.trans (ht.2.trans ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

/-- Scale the degree-three error by the coefficient in the I₁ difference identity. -/
private theorem stage4_N_mass_error (κ : ℝ) (hκ : 0 < κ) (B : ℝ) (hB : 0 ≤ B)
    (q : Profile) (hm : ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ B)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3) :
    8*κ^3 * |N κ hκ q| ≤ B^3 * κ^(-3/2:ℝ) / 2 ∧
    8*κ^3 * |N κ hκ q| ≤ ‖q.toBoundedContinuousFunction‖ * B^2 / κ^2 := by
  let d := κ^(3/2:ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hκ _
  have hp : d^2 = κ^3 := by
    dsimp [d]
    rw [← Real.rpow_mul_natCast hκ.le]
    norm_num
  have hsq : ‖A κ hκ (schwartzToHMinusOne q)‖^2 ≤ B^2/(4*κ^3) :=
    (stage4_hs_sq_le_mass κ hκ q).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by positivity))
  have hhs : ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ B/(2*d) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [div_pow, mul_pow, hp, show (2:ℝ)^2 = 4 by norm_num] using hsq
  have hinc : ‖sandwichSchwartz κ hκ q‖ ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ := by
    rw [← A_eq_sandwich_schwartz]
    exact norm_toOperator_le _ _
  have hN := stage4_N_product κ hκ q hsmall
  have scale (D : ℝ) (hop : ‖sandwichSchwartz κ hκ q‖ ≤ D) :
      8*κ^3 * |N κ hκ q| ≤ B^2 * D := by
    calc
      _ ≤ 8*κ^3 * (‖A κ hκ (schwartzToHMinusOne q)‖^2 * ‖sandwichSchwartz κ hκ q‖ / 2) := by gcongr
      _ ≤ 8*κ^3 * ((B^2/(4*κ^3))*D/2) := by gcongr
      _ = _ := by field_simp; ring
  constructor
  · calc
      _ ≤ _ := scale _ (hinc.trans hhs)
      _ = _ := by rw [show (-3/2:ℝ) = -(3/2) by ring, Real.rpow_neg hκ.le]; dsimp [d]; ring
  · calc
      _ ≤ _ := scale _ (stage4_op_le_sup κ hκ q)
      _ = _ := by ring

/-- S4-04b: comparison of the first rational moments at every real time. -/
theorem stage4_base_I_comparison :
  ∀ (B₀ : ℝ), 0 ≤ B₀ → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B₀ ≤ κ →
    ∀ (S : Set Profile) (q : Family), (∀ p ∈ S, IsSchwartzSolution univ (q p)) →
      (∀ p ∈ S, q p 0 = p) → (∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ B₀) →
      (∀ p ∈ S, ∀ t : ℝ,
        I 1 κ (q p t) - I 1 κ p = 8*κ^3*(N κ hκ (q p t) - N κ hκ p) ∧
        |I 1 κ (q p t) - I 1 κ p| ≤ B₀^3 * κ^(-3/2:ℝ)) ∧
      (∀ D : ℝ, 0 ≤ D → (∀ p ∈ S, ∀ t : ℝ, ‖(q p t).toBoundedContinuousFunction‖ ≤ D) →
        ∀ p ∈ S, ∀ t : ℝ, |I 1 κ (q p t) - I 1 κ p| ≤ 2*D*B₀^2 * κ^(-2:ℤ)) := by
  intro B₀ hB κ hκ hk S q hsol hinit hmass
  have hall := stage4_mass_admissibility B₀ hB κ hκ hk S q hsol hinit hmass
  have facts (p : Profile) (hp : p ∈ S) (t : ℝ) :
      I 1 κ (q p t) - I 1 κ p = 8*κ^3*(N κ hκ (q p t) - N κ hκ p) := by
    have hs := hall p hp t
    have h0 := hall p hp 0
    rw [hinit p hp] at h0
    have ht := (stage4_quadratic_finite 1 κ hκ (q p t)).2 hs.2.2.1
    have hi := (stage4_quadratic_finite 1 κ hκ p).2 h0.2.2.1
    simp only [Finset.sum_range_one, Nat.sub_self, Nat.zero_sub, pow_zero, one_mul,
      pow_one, Q_zero_eq_mass_sq, hs.1, hs.2.2.2.2] at ht hi
    rw [ht, hi]
    ring
  have compare (p : Profile) (hp : p ∈ S) (t : ℝ) :
      |I 1 κ (q p t) - I 1 κ p| ≤ 8*κ^3*|N κ hκ (q p t)| + 8*κ^3*|N κ hκ p| := by
    rw [facts p hp t, abs_mul, abs_of_pos (by positivity : 0 < 8*κ^3), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_sub_le (N κ hκ (q p t)) (N κ hκ p)) (by positivity)
  have err (p : Profile) (hp : p ∈ S) (t : ℝ) :=
    stage4_N_mass_error κ hκ B₀ hB (q p t) ((hall p hp t).1.le.trans (hmass p hp)) (hall p hp t).2.1
  constructor
  · intro p hp t
    refine ⟨facts p hp t,?_⟩
    have h0 := (err p hp 0).1
    rw [hinit p hp] at h0
    linarith only [compare p hp t, (err p hp t).1, h0]
  · intro D hD hsup p hp t
    have h0 := (err p hp 0).2
    have hsup0 := hsup p hp 0
    rw [hinit p hp] at h0 hsup0
    calc
      _ ≤ _ := compare p hp t
      _ ≤ D*B₀^2/κ^2 + D*B₀^2/κ^2 := add_le_add
        ((err p hp t).2.trans (by gcongr; exact hsup p hp t))
        (h0.trans (by gcongr))
      _ = _ := by simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv]; ring

end KdV
