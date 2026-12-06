import KdVLean.Stage4.SourceNotation
import KdVLean.PolynomialConservation

/-! Mass-based resolvent estimates and the common admissibility threshold. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV
open Stage4 OperatorIdeals

/-- The spectral identity majorized using only the ordinary physical mass. -/
theorem stage4_hs_sq_le_mass (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 ≤ ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 / (4 * κ ^ 3) := by
  have hden : 0 < 4 * κ ^ 2 := by positivity
  have hs : spectralEnergy κ q ≤ (∫ ξ : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) / (4 * κ ^ 2) :=
    (integral_mono (integrable_spectralEnergy_density κ hκ q)
      ((integrable_sq_fourier_real q).div_const (4 * κ ^ 2))
      (fun ξ => div_le_div_of_nonneg_left (sq_nonneg _) hden (le_add_of_nonneg_left (sq_nonneg ξ)))).trans_eq
        (integral_div _ _)
  rw [spectralEnergy_eq_mul_hsNorm_sq κ hκ q, integral_sq_fourier_real,
    ← schwartz_real_norm_toL2_sq, le_div_iff₀ hden] at hs
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hs])

/-- The two square-root resolvents and the multiplication operator give the operator-norm rate. -/
theorem stage4_op_le_sup (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    ‖sandwichSchwartz κ hκ q‖ ≤ ‖q.toBoundedContinuousFunction‖ / κ ^ 2 := by
  have hmul : ‖schwartzL2Multiplier (schwartzComplexify q)‖ ≤ ‖q.toBoundedContinuousFunction‖ :=
    (norm_boundedMultiplier_le _).trans (BoundedContinuousFunction.norm_le_of_nonempty.mpr
      (fun x => by simpa [Complex.norm_real] using q.toBoundedContinuousFunction.norm_coe_le_norm x))
  exact calc
    ‖sandwichSchwartz κ hκ q‖ ≤ ‖sqrtR0 κ hκ‖ *
        (‖schwartzL2Multiplier (schwartzComplexify q)‖ * ‖sqrtR0 κ hκ‖) :=
      ((sqrtR0 κ hκ).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        ((schwartzL2Multiplier (schwartzComplexify q)).opNorm_comp_le _) (norm_nonneg _))
    _ ≤ κ⁻¹ * (‖q.toBoundedContinuousFunction‖ * κ⁻¹) := by
      gcongr <;> exact norm_sqrtR0_le κ hκ
    _ = _ := by ring

/-- The manuscript's exact threshold yields a closed one-third HS bound, including zero radius. -/
theorem stage4_hs_le_third (B₀ : ℝ) (hB : 0 ≤ B₀) (κ : ℝ) (hκ : 0 < κ)
    (hk : kappaStar B₀ ≤ κ) (q : Profile) (hq : ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ B₀) :
    ‖A κ hκ (schwartzToHMinusOne q)‖ ≤ 1/3 := by
  have h0 : 0 ≤ 3 * B₀ / 2 := by positivity
  have hδ : (3 * B₀ / 2) ^ (2/3:ℝ) ≤ κ := (le_max_right _ _).trans hk
  have hc := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hδ 3
  rw [← Real.rpow_mul_natCast h0] at hc
  norm_num at hc
  have hh := (le_div_iff₀ (by positivity : 0 < 4 * κ ^ 3)).mp (stage4_hs_sq_le_mass κ hκ q)
  have hb := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hsq : ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 ≤ (1/3:ℝ)^2 :=
    (mul_le_mul_iff_left₀ (by positivity : 0 < 4 * κ ^ 3)).mp (by nlinarith only [hh,hb,hc])
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

theorem stage4_eventual_admissibility (q : Profile) :
    ∀ᶠ κ : ℝ in atTop, ∀ hκ : 0 < κ, schwartzToHMinusOne q ∈ alphaDomain κ hκ := by
  filter_upwards [eventually_ge_atTop (kappaStar ‖q.toLp 2 (volume : Measure ℝ)‖)] with κ hk
  exact fun hκ => (stage4_hs_le_third _ (norm_nonneg _) κ hκ hk q le_rfl).trans_lt (by norm_num)

/-- One mass radius and one threshold work for all members and all real times. -/
theorem stage4_mass_admissibility :
  ∀ (B₀ : ℝ), 0 ≤ B₀ → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B₀ ≤ κ →
    ∀ (S : Set Profile) (q : Family), (∀ p ∈ S, IsSchwartzSolution univ (q p)) →
      (∀ p ∈ S, q p 0 = p) → (∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ B₀) →
      ∀ p ∈ S, ∀ t : ℝ, ‖(q p t).toLp 2 (volume : Measure ℝ)‖ = ‖p.toLp 2 volume‖ ∧
        ‖A κ hκ (schwartzToHMinusOne (q p t))‖ ≤ 1/3 ∧
        schwartzToHMinusOne (q p t) ∈ alphaDomain κ hκ ∧
        Summable (fun k => ‖alphaTerm κ hκ k (schwartzToHMinusOne (q p t))‖) ∧
        alpha κ hκ (schwartzToHMinusOne (q p t)) = alpha κ hκ (schwartzToHMinusOne p) := by
  intro B₀ hB κ hκ hk S q hsol hinit hmass p hp t
  have hm (u : ℝ) : ‖(q p u).toLp 2 (volume : Measure ℝ)‖ = ‖p.toLp 2 volume‖ := by
    have h := mass_conserved (hsol p hp) (t := u) (mem_univ _)
    rw [hinit p hp, mass_schwartz, mass_schwartz, ← schwartz_real_norm_toL2_sq,
      ← schwartz_real_norm_toL2_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hs (u : ℝ) := stage4_hs_le_third B₀ hB κ hκ hk (q p u) ((hm u).le.trans (hmass p hp))
  have ha (u : ℝ) : schwartzToHMinusOne (q p u) ∈ alphaDomain κ hκ := (hs u).trans_lt (by norm_num)
  exact ⟨hm t, hs t, ha t, alphaTerm_norm_summable κ hκ _ (ha t), by
    simpa only [hinit p hp] using alpha_conserved_on_domain κ hκ (hsol p hp)
      (fun u _ => ha u) (t := t) (mem_univ _)⟩

/-- The legal trace of the squared HS sandwich is the squared HS norm. -/
theorem stage4_quadratic_trace_schwartz (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (tcPow
      (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ (schwartzToHMinusOne q)) 0) =
    ((‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 : ℝ) : ℂ) := by
  exact trace_tcPow_zero _ _ (A_selfAdjoint κ hκ _)

/-- Degree n+2 uses two Hilbert–Schmidt factors and n bounded factors. -/
theorem stage4_trace_power_bound (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    ‖TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ)) (tcPow
      (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ (schwartzToHMinusOne q)) n)‖ ≤
    ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 * ‖sandwichSchwartz κ hκ q‖ ^ n := by
  rw [← A_eq_sandwich_schwartz]
  exact norm_trace_tcPow_le _ _ _

end KdV
