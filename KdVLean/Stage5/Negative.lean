import KdVLean.Stage5.Endpoint
import KdVLean.Stage5.Spectral
import KdVLean.NegativeSobolevFundamentals

/-! Periodic bounds and tails at strictly negative orders by resolvent integration. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV.Stage5

/-- Shifted squared frequency mass at the variable resolvent scale 4R². -/
def negativeMass (s R : ℝ) (q : Profile) : ℝ :=
  ∑' j : ℤ, (frequency j ^ 2 + 4 * R ^ 2) ^ s * ‖q.coeff j‖ ^ 2

private abbrev standardMode (s : ℝ) (q : Profile) (j : ℤ) := (1 + frequency j ^ 2) ^ s * ‖q.coeff j‖ ^ 2
private abbrev shiftedMode (s R : ℝ) (q : Profile) (j : ℤ) := (frequency j ^ 2 + 4 * R ^ 2) ^ s * ‖q.coeff j‖ ^ 2
private abbrev highMode (s L : ℝ) (q : Profile) (j : ℤ) := if L < |frequency j| then standardMode s q j else 0

private theorem standard_sum (s : ℝ) (q : Profile) : HasSum (standardMode s q) (‖toSobolev s q‖ ^ 2) :=
  (norm_toSobolev_sq s q).symm ▸ (smooth_weighted_summable q s).hasSum

private theorem high_sum (s L : ℝ) (q : Profile) : HasSum (highMode s L q) (standardTail s L q) :=
  (show Summable (highMode s L q) from (standard_sum s q).summable.indicator _).hasSum

theorem norm_sobolev_mono (s t : ℝ) : s ≤ t → ∀ q : Profile, ‖toSobolev s q‖ ≤ ‖toSobolev t q‖ := by
  intro h q
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hasSum_le (fun j => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (sq_nonneg (frequency j))) h) (sq_nonneg _)) (standard_sum s q) (standard_sum t q)

private theorem shifted_le_standard (s R x : ℝ) (hs : s ≤ 0) (hR : 1 ≤ R) :
    (x ^ 2 + 4 * R ^ 2) ^ s ≤ (1 + x ^ 2) ^ s := by
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    KdV.shifted_weight_le s (2 * R) x hs (by linarith)

private theorem shifted_sum (s R : ℝ) (hs : s ≤ 0) (hR : 1 ≤ R) (q : Profile) :
    HasSum (shiftedMode s R q) (negativeMass s R q) := by
  apply Summable.hasSum
  exact (standard_sum s q).summable.of_nonneg_of_le (fun j => by unfold shiftedMode; positivity)
    (fun j => mul_le_mul_of_nonneg_right (shifted_le_standard s R (frequency j) hs hR) (sq_nonneg _))

theorem negative_mass_bounds : ∀ (s R : ℝ), s ≤ 0 → 1 ≤ R → ∀ q : Profile, negativeMass s R q ≤ ‖toSobolev s q‖ ^ 2 ∧
    ‖toSobolev s q‖ ^ 2 ≤ (4 * R ^ 2) ^ |s| * negativeMass s R q := by
  intro s R hs hR q
  have hshift := shifted_sum s R hs hR q
  refine ⟨hasSum_le (fun j => mul_le_mul_of_nonneg_right (shifted_le_standard s R (frequency j) hs hR) (sq_nonneg _))
    hshift (standard_sum s q), hasSum_le ?_ (standard_sum s q) (hshift.mul_left _)⟩
  intro j
  have h := KdV.unshifted_weight_le s (2 * R) (frequency j) hs (by linarith)
  rw [show -2 * s = 2 * (-s) by ring, Real.rpow_mul (by positivity : 0 ≤ 2 * R), Real.rpow_two,
    mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  simpa only [standardMode, shiftedMode, abs_of_nonpos hs, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖q.coeff j‖)

private abbrev integratedI (s R : ℝ) (q : Profile) :=
  ∫ κ : ℝ in Ioi R, κ ^ (1 + 2 * s) * spectralI 0 κ q

private theorem integrated_bounds (s R c C : ℝ) (hs : s < 0) (hR : 1 ≤ R)
    (hw : ∀ x : ℝ, c * (x ^ 2 + 4 * R ^ 2) ^ s ≤ KdV.negativeSobolevMultiplier s R x ∧
      KdV.negativeSobolevMultiplier s R x ≤ C * (x ^ 2 + 4 * R ^ 2) ^ s) (q : Profile) :
    c * negativeMass s R q ≤ integratedI s R q ∧ integratedI s R q ≤ C * negativeMass s R q := by
  have hm : HasSum (fun j : ℤ => ‖q.coeff j‖ ^ 2 * KdV.negativeSobolevMultiplier s R (frequency j))
      (integratedI s R q) := by
    simpa only [Nat.mul_zero, pow_zero, one_mul] using
      (spectralI_integral_hasSum 0 s R q hs (zero_lt_one.trans_le hR)).2
  have h := shifted_sum s R hs.le hR q
  refine ⟨hasSum_le ?_ (h.mul_left c) hm, hasSum_le ?_ hm (h.mul_left C)⟩ <;> intro j
  · simpa only [shiftedMode, mul_comm (‖q.coeff j‖ ^ 2), mul_assoc] using
      mul_le_mul_of_nonneg_right (hw (frequency j)).1 (sq_nonneg ‖q.coeff j‖)
  · simpa only [shiftedMode, mul_comm (‖q.coeff j‖ ^ 2), mul_assoc] using
      mul_le_mul_of_nonneg_right (hw (frequency j)).2 (sq_nonneg ‖q.coeff j‖)

theorem negative_comparison : ∀ s : ℝ, -1 < s → s < 0 → ∃ C : ℝ, 0 < C ∧ ∀ (M R : ℝ), 0 ≤ M → KdV.initialKappa M ≤ R →
    ∀ q : ℝ → Profile, IsPeriodicSolution q → ‖toSobolev s (q 0)‖ ≤ M → ∀ t : ℝ,
    negativeMass s R (q t) ≤ C * negativeMass s R (q 0) := by
  intro s hs hs₀
  obtain ⟨c, C, hc, hC, hw⟩ := scalar_integral_compare s hs hs₀
  refine ⟨10 * C / c, by positivity, ?_⟩
  intro M R hM hK q hq hb t
  have hR := (KdV.one_le_initialKappa M).trans hK
  have hR₀ := zero_lt_one.trans_le hR
  have hbound := (norm_sobolev_mono (-1) s hs.le (q 0)).trans hb
  have hi (p : Profile) := (spectralI_integral_hasSum 0 s R p hs₀ hR₀).1
  have he : integratedI s R (q t) ≤ 10 * integratedI s R (q 0) := by
    unfold integratedI
    rw [← integral_const_mul]
    refine integral_mono_ae (hi (q t)) ((hi (q 0)).const_mul 10) ?_
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro κ hk
    have hκ : R < κ := hk
    calc
      _ ≤ κ ^ (1 + 2 * s) * (10 * spectralI 0 κ (q 0)) :=
        mul_le_mul_of_nonneg_left (I_zero_orbit_le M κ hM (hK.trans hκ.le) q hq hbound t)
          (Real.rpow_nonneg (hR₀.trans hκ).le _)
      _ = _ := by ring
  have hboth := integrated_bounds s R c C hs₀ hR (fun x => (hw R hR x).2)
  have h := (hboth (q t)).1.trans (he.trans (mul_le_mul_of_nonneg_left (hboth (q 0)).2 (by norm_num)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

theorem negative_mass_split : ∀ (s L R : ℝ), s < 0 → 1 ≤ L → 1 ≤ R → ∀ q : Profile,
    negativeMass s R q ≤ (4 * R ^ 2) ^ s * (1 + L ^ 2) ^ (-s) * ‖toSobolev s q‖ ^ 2 + standardTail s L q := by
  intro s L R hs _ hR q
  have hr := zero_lt_one.trans_le hR
  let c := (4 * R ^ 2) ^ s * (1 + L ^ 2) ^ (-s)
  refine hasSum_le ?_ (shifted_sum s R hs.le hR q) (((standard_sum s q).mul_left c).add (high_sum s L q))
  intro j
  let x := frequency j
  change (x ^ 2 + 4 * R ^ 2) ^ s * ‖q.coeff j‖ ^ 2 ≤ c * standardMode s q j +
    (if L < |x| then standardMode s q j else 0)
  split_ifs with hj
  · apply le_add_of_nonneg_of_le (by dsimp [c, standardMode]; positivity)
    exact mul_le_mul_of_nonneg_right (shifted_le_standard s R x hs.le hR) (sq_nonneg _)
  · rw [add_zero]
    change _ ≤ c * ((1 + x ^ 2) ^ s * ‖q.coeff j‖ ^ 2)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hx : x ^ 2 ≤ L ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (le_of_not_gt hj) 2
    have hw := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + x ^ 2) (add_le_add_right hx 1) hs.le
    have hratio : 1 ≤ (1 + L ^ 2) ^ (-s) * (1 + x ^ 2) ^ s := by
      rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, one_le_div₀ (by positivity)]
      exact hw
    calc
      _ ≤ (4 * R ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg x)) hs.le
      _ ≤ _ := by
        simpa only [c, mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hratio
          (by positivity : 0 ≤ (4 * R ^ 2) ^ s)

theorem negative_tail_detector : ∀ (s R : ℝ), s < 0 → 1 ≤ R → ∀ q : Profile, (5 : ℝ) ^ s * standardTail s R q ≤ negativeMass s R q := by
  intro s R hs hR q
  refine hasSum_le ?_ ((high_sum s R q).mul_left _) (shifted_sum s R hs.le hR q)
  intro j
  let x := frequency j
  change (5 : ℝ) ^ s * (if R < |x| then (1 + x ^ 2) ^ s * ‖q.coeff j‖ ^ 2 else 0) ≤
    (x ^ 2 + 4 * R ^ 2) ^ s * ‖q.coeff j‖ ^ 2
  split_ifs with hj
  · rw [← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (by positivity)]
    have hx : R ^ 2 ≤ x ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (zero_le_one.trans hR) hj.le 2
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs.le) (sq_nonneg _)
  · rw [mul_zero]
    positivity

private theorem initial_shifted_small (s M : ℝ) (hs : s < 0) (Q : Set Profile)
    (hB : ∀ p ∈ Q, ‖toSobolev s p‖ ≤ M) (ht : UniformTailDecay s Q) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ p ∈ Q, negativeMass s r p < η := by
  obtain ⟨L₀, _, hL₀⟩ := ht (η / 2) (half_pos hη)
  let L := max 1 L₀
  have htend : Tendsto (fun r : ℝ => 4 * r ^ 2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4)).2 (tendsto_pow_atTop (by decide))
  have hp : Tendsto (fun x : ℝ => x ^ s) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hs)
  have hlim : Tendsto (fun r : ℝ => (4 * r ^ 2) ^ s * (1 + L ^ 2) ^ (-s) * M ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ((hp.comp htend).mul_const ((1 + L ^ 2) ^ (-s))).mul_const (M ^ 2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  intro r hr p hp'
  have hlo := hR r ((le_max_right _ _).trans hr)
  have hhi := hL₀ L (le_max_right _ _) p hp'
  have hsplit := negative_mass_split s L r hs (le_max_left _ _) ((le_max_left _ _).trans hr) p
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB p hp') 2)
    (by positivity : 0 ≤ (4 * r ^ 2) ^ s * (1 + L ^ 2) ^ (-s))
  linarith

theorem negative_orbit : ∀ s : ℝ, -1 < s → s < 0 → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) →
    (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) ∧
    (SpatialEquicontinuous s Q → UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q)) := by
  intro s hs hs₀ M hM
  obtain ⟨C, hC, hc⟩ := negative_comparison s hs hs₀
  let K := KdV.initialKappa M
  have hK : 1 ≤ K := KdV.one_le_initialKappa M
  let B := Real.sqrt ((4 * K ^ 2) ^ |s| * (C * M ^ 2))
  refine ⟨B, Real.sqrt_nonneg _, ?_⟩
  intro Q q hsol hinit hB
  have htransport (R : ℝ) (hR : K ≤ R) (u : Profile) (hu : u ∈ Q) (t : ℝ) :
      negativeMass s R (q u t) ≤ C * negativeMass s R u := by
    have hb : ‖toSobolev s (q u 0)‖ ≤ M := by simpa only [hinit u hu] using hB u hu
    simpa only [hinit u hu] using hc M R hM hR (q u) (hsol u hu) hb t
  have horb (u : Profile) (hu : u ∈ Q) (t : ℝ) : ‖toSobolev s (q u t)‖ ≤ B := by
    apply Real.le_sqrt_of_sq_le
    apply (negative_mass_bounds s K hs₀.le hK (q u t)).2.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (htransport K le_rfl u hu t).trans (mul_le_mul_of_nonneg_left
      ((negative_mass_bounds s K hs₀.le hK u).1.trans (pow_le_pow_left₀ (norm_nonneg _) (hB u hu) 2)) hC.le)
  refine ⟨horb, ?_⟩
  intro he
  have hin := (spatialEquicontinuous_iff_uniformTailDecay s Q ⟨M, hB⟩).mp he
  have hout : UniformTailDecay s (orbit Q q) := by
    intro ε hε
    have h5 : 0 < (5 : ℝ) ^ s := by positivity
    obtain ⟨R, _, hR⟩ := initial_shifted_small s M hs₀ Q hB hin ((5 : ℝ) ^ s * ε / C) (by positivity)
    refine ⟨max K R, (zero_le_one.trans hK).trans (le_max_left _ _), ?_⟩
    rintro r hr p ⟨u, hu, t, rfl⟩
    have hk := (le_max_left K R).trans hr
    have hsmall := (lt_div_iff₀ hC).mp (hR r ((le_max_right _ _).trans hr) u hu)
    apply (mul_lt_mul_iff_right₀ h5).mp
    exact (negative_tail_detector s r hs₀ (hK.trans hk) (q u t)).trans_lt
      ((htransport r hk u hu t).trans_lt (by simpa only [mul_comm C] using hsmall))
  refine ⟨hout, (spatialEquicontinuous_iff_uniformTailDecay s (orbit Q q) ⟨B, ?_⟩).mpr hout⟩
  rintro p ⟨u, hu, t, rfl⟩
  exact horb u hu t

end KdV.Stage5
