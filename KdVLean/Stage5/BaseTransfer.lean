import KdVLean.Stage5.Base
import KdVLean.Stage5.SupEmbedding

/-! Orbital Fourier tails and bounds in the nonnegative base range. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV.Stage5

/-- Initial first-moment multiplier in the integrated estimate for 0<s<1. -/
def firstMomentMass (s R : ℝ) (q : Profile) : ℝ :=
  ∑' j : ℤ, frequency j ^ 2 * (frequency j ^ 2 + 4 * R ^ 2) ^ (s - 1) * ‖q.coeff j‖ ^ 2

private abbrev mass (s : ℝ) (p : Profile) (j : ℤ) := (1 + frequency j ^ 2) ^ s * ‖p.coeff j‖ ^ 2
private abbrev high (s L : ℝ) (p : Profile) (j : ℤ) := if L < |frequency j| then mass s p j else 0
private abbrev first (s R : ℝ) (p : Profile) (j : ℤ) :=
  frequency j ^ 2 * (frequency j ^ 2 + 4 * R ^ 2) ^ (s - 1) * ‖p.coeff j‖ ^ 2

private theorem sum_mass (s : ℝ) (p : Profile) : HasSum (mass s p) (‖toSobolev s p‖ ^ 2) :=
  (norm_toSobolev_sq s p).symm ▸ (smooth_weighted_summable p s).hasSum

private theorem sum_high (s L : ℝ) (p : Profile) : HasSum (high s L p) (standardTail s L p) :=
  (show Summable (high s L p) from (sum_mass s p).summable.indicator _).hasSum

private theorem first_le (s R x : ℝ) (hs₁ : s < 1) (hr : 1 ≤ R) :
    x ^ 2 * (x ^ 2 + 4 * R ^ 2) ^ (s - 1) ≤ (1 + x ^ 2) ^ s := by
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + x ^ 2)
    (show 1 + x ^ 2 ≤ x ^ 2 + 4 * R ^ 2 by nlinarith [sq_nonneg (R - 1)]) (sub_nonpos.mpr hs₁.le)
  calc
    _ ≤ (1 + x ^ 2) * (1 + x ^ 2) ^ (s - 1) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one (by positivity : 1 + x ^ 2 ≠ 0)]; field_simp

private theorem sum_first (s R : ℝ) (hs₁ : s < 1) (hr : 1 ≤ R) (p : Profile) :
    HasSum (first s R p) (firstMomentMass s R p) := by
  apply Summable.hasSum
  exact (sum_mass s p).summable.of_nonneg_of_le (fun j => by unfold first; positivity)
    (fun j => mul_le_mul_of_nonneg_right (first_le s R _ hs₁ hr) (sq_nonneg _))

theorem base_initial_split : ∀ s : ℝ, 0 < s → s < 1 → ∀ (L R : ℝ), 1 ≤ L → 1 ≤ R → ∀ p : Profile,
    firstMomentMass s R p ≤ ‖toSobolev s p‖ ^ 2 ∧ firstMomentMass s R p ≤
      L ^ 2 * (4 * R ^ 2) ^ (s - 1) * ‖toSobolev 0 p‖ ^ 2 + standardTail s L p := by
  intro s _ hs₁ L R _ hr p
  have hi := sum_first s R hs₁ hr p
  have hf (j : ℤ) : first s R p j ≤ mass s p j :=
    mul_le_mul_of_nonneg_right (first_le s R _ hs₁ hr) (sq_nonneg _)
  let c := L ^ 2 * (4 * R ^ 2) ^ (s - 1)
  refine ⟨hasSum_le hf hi (sum_mass s p), hasSum_le ?_ hi (((sum_mass 0 p).mul_left c).add (sum_high s L p))⟩
  intro j
  by_cases hj : L < |frequency j|
  · simpa only [high, ite_eq_left hj] using (hf j).trans (le_add_of_nonneg_left
      (show 0 ≤ c * mass 0 p j by dsimp [c, mass]; positivity))
  · have hx : frequency j ^ 2 ≤ L ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hj) 2
    have hw := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * R ^ 2)
      (le_add_of_nonneg_left (sq_nonneg (frequency j))) (sub_nonpos.mpr hs₁.le)
    simpa only [high, ite_eq_right hj, mass, Real.rpow_zero, one_mul, add_zero, c, first] using
      mul_le_mul_of_nonneg_right (mul_le_mul hx hw (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
        (sq_nonneg ‖p.coeff j‖)

private abbrev integrated (s R : ℝ) (p : Profile) :=
  ∫ κ : ℝ in Ioi R, κ ^ (1 + 2 * (s - 1)) * spectralI 1 κ p

private theorem integral_transport (s d D R : ℝ) (hs₁ : s < 1) (hd : 2 * s < d) (hr : 0 < R)
    (p q : Profile) (hcmp : ∀ κ ≥ R, |spectralI 1 κ q - spectralI 1 κ p| ≤ D * κ ^ (-d)) :
    integrated s R q ≤ integrated s R p + D / (d - 2 * s) * R ^ (2 * s - d) := by
  let a := 1 + 2 * (s - 1)
  have ha : a - d < -1 := by dsimp [a]; linarith
  have hi (f : Profile) := (spectralI_integral_hasSum 1 (s - 1) R f (sub_neg.mpr hs₁) hr).1
  have he := (integrableOn_Ioi_rpow_of_lt ha hr).const_mul D
  have h : integrated s R q ≤ ∫ κ : ℝ in Ioi R, κ ^ a * spectralI 1 κ p + D * κ ^ (a - d) := by
    apply setIntegral_mono_on (hi q) ((hi p).add he) measurableSet_Ioi
    intro κ hk
    have hp := hr.trans hk
    have hf : spectralI 1 κ q ≤ spectralI 1 κ p + D * κ ^ (-d) := by
      linarith only [le_abs_self (spectralI 1 κ q - spectralI 1 κ p), hcmp κ hk.le]
    calc
      _ ≤ κ ^ a * (spectralI 1 κ p + D * κ ^ (-d)) := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hp.le _)
      _ = _ := by
        change κ ^ a * (spectralI 1 κ p + D * κ ^ (-d)) = κ ^ a * spectralI 1 κ p + D * κ ^ (a - d)
        rw [sub_eq_add_neg a d, Real.rpow_add hp a (-d)]
        ring
  rw [integral_add (hi p) he, integral_const_mul, integral_Ioi_rpow_of_lt ha hr] at h
  rw [show a - d + 1 = 2 * s - d by dsimp [a]; ring] at h
  refine h.trans_eq (congrArg (integrated s R p + ·) ?_)
  rw [show 2 * s - d = -(d - 2 * s) by ring, div_neg]
  ring

private theorem detector_factor (s R x : ℝ) : fractionalDetector 1 s R x =
    x ^ 2 * KdV.negativeSobolevMultiplier (s - 1) R x := by
  simp [fractionalDetector, KdV.negativeSobolevMultiplier, KdV.negativeSobolevKernel,
    sub_eq_add_neg, mul_add, add_comm, add_left_comm]

private theorem detector_sum (s R : ℝ) (hs₁ : s < 1) (hr : 0 < R) (p : Profile) :
    HasSum (fun j : ℤ => fractionalDetector 1 s R (frequency j) * ‖p.coeff j‖ ^ 2) (integrated s R p) := by
  simpa only [detector_factor, Nat.mul_one, mul_right_comm] using
    (spectralI_integral_hasSum 1 (s - 1) R p (sub_neg.mpr hs₁) hr).2

theorem base_fractional_transfer : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (d D R : ℝ), 2 * s < d → 0 ≤ D → 1 ≤ R →
    ∀ p q : Profile, (∀ κ ≥ R, |spectralI 1 κ q - spectralI 1 κ p| ≤ D * κ ^ (-d)) →
    standardTail s R q ≤ C * (firstMomentMass s R p + D / (d - 2 * s) * R ^ (2 * s - d)) := by
  intro s hs hs₁
  obtain ⟨c, _, hc, _, hdet⟩ := fractional_detector_bounds 1 le_rfl s (by simpa) (by simpa)
  obtain ⟨_, C, _, hC, hw⟩ := scalar_integral_compare (s - 1) (by linarith) (sub_neg.mpr hs₁)
  refine ⟨max C 1 / c, div_pos (hC.trans_le (le_max_left _ _)) hc, ?_⟩
  intro d D R hd hD hR p q hcmp
  have hr := zero_lt_one.trans_le hR
  have hlo : c * standardTail s R q ≤ integrated s R q := by
    refine hasSum_le ?_ ((sum_high s R q).mul_left _) (detector_sum s R hs₁ hr q)
    intro j
    let x := frequency j
    have h := (hdet R hR x).1
    by_cases hj : R < |x|
    · rw [ite_eq_left hj] at h
      have hw' := Real.rpow_le_rpow (show 0 ≤ 1 + x ^ 2 by positivity) (by linarith : 1 + x ^ 2 ≤ 4 + x ^ 2) hs.le
      simpa only [high, ite_eq_left hj, mass, x, mul_assoc] using
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw' hc.le).trans h) (sq_nonneg ‖q.coeff j‖)
    · rw [ite_eq_right hj, mul_zero] at h
      simpa only [high, ite_eq_right hj, mul_zero, x] using mul_nonneg h (sq_nonneg ‖q.coeff j‖)
  have hup : integrated s R p ≤ C * firstMomentMass s R p := by
    refine hasSum_le ?_ (detector_sum s R hs₁ hr p) ((sum_first s R hs₁ hR p).mul_left C)
    intro j
    have h := mul_le_mul_of_nonneg_left (hw R hR (frequency j)).2.2 (sq_nonneg (frequency j))
    simpa only [detector_factor, first, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.coeff j‖)
  let E := D / (d - 2 * s) * R ^ (2 * s - d)
  have hE : 0 ≤ E := mul_nonneg (div_nonneg hD (sub_nonneg.mpr hd.le)) (Real.rpow_nonneg hr.le _)
  have hM : 0 ≤ firstMomentMass s R p := tsum_nonneg fun j => by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c, mul_add]
  refine hlo.trans ((integral_transport s d D R hs₁ hd hr p q hcmp).trans ?_)
  exact add_le_add (hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM))
    (le_mul_of_one_le_left hE (le_max_right _ _))

theorem base_zero_detector : ∀ (L R : ℝ), 1 ≤ L → 1 ≤ R → ∀ p : Profile, standardTail 0 R p ≤ 5 * spectralI 1 R p ∧
    spectralI 1 R p ≤ L ^ 2 / (4 * R ^ 2) * ‖toSobolev 0 p‖ ^ 2 + standardTail 0 L p := by
  intro L R _ hR p
  have hr := zero_lt_one.trans_le hR
  let i := fun j : ℤ => frequency j ^ 2 / (frequency j ^ 2 + 4 * R ^ 2) * ‖p.coeff j‖ ^ 2
  have hi : HasSum i (spectralI 1 R p) := by
    simpa only [i, spectralI, Nat.mul_one, div_mul_eq_mul_div] using (spectralI_summable 1 R p hr).hasSum
  refine ⟨hasSum_le ?_ (sum_high 0 R p) (hi.mul_left 5),
    hasSum_le ?_ hi (((sum_mass 0 p).mul_left _).add (sum_high 0 L p))⟩ <;> intro j
  · have h := (integer_detector_bounds 1 le_rfl R hR (frequency j)).1
    by_cases hj : R < |frequency j| <;>
      simpa [high, mass, i, hj, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.coeff j‖)
  · let x := frequency j
    have hn := sq_nonneg ‖p.coeff j‖
    have hd : 0 < x ^ 2 + 4 * R ^ 2 := by positivity
    by_cases hj : L < |x|
    · have hw : x ^ 2 / (x ^ 2 + 4 * R ^ 2) ≤ 1 := (div_le_one hd).mpr (by nlinarith [sq_nonneg R])
      have hbase := (mul_le_mul_of_nonneg_right hw hn).trans (le_add_of_nonneg_left
        (show 0 ≤ L ^ 2 / (4 * R ^ 2) * ‖p.coeff j‖ ^ 2 by positivity))
      simpa only [i, x, high, ite_eq_left hj, mass, Real.rpow_zero, one_mul] using hbase
    · have hx : x ^ 2 ≤ L ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hj) 2
      have hw := div_le_div₀ (sq_nonneg L) hx (by positivity : 0 < 4 * R ^ 2)
        (le_add_of_nonneg_left (sq_nonneg x))
      simpa only [i, x, high, ite_eq_right hj, mass, Real.rpow_zero, one_mul, add_zero] using
        mul_le_mul_of_nonneg_right hw hn

private theorem norm_low_tail (s L : ℝ) (hs : 0 ≤ s) (p : Profile) : ‖toSobolev s p‖ ^ 2 ≤
    (1 + L ^ 2) ^ s * ‖toSobolev 0 p‖ ^ 2 + standardTail s L p := by
  refine hasSum_le ?_ (sum_mass s p) (((sum_mass 0 p).mul_left _).add (sum_high s L p))
  intro j
  by_cases hj : L < |frequency j|
  · simp only [high, ite_eq_left hj]
    exact le_add_of_nonneg_left (show 0 ≤ (1 + L ^ 2) ^ s * mass 0 p j by dsimp [mass]; positivity)
  · have hx : frequency j ^ 2 ≤ L ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hj) 2
    simpa only [high, ite_eq_right hj, mass, Real.rpow_zero, one_mul, add_zero] using
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + frequency j ^ 2)
        (add_le_add_right hx 1) hs) (sq_nonneg ‖p.coeff j‖)

private abbrev ErrorBound (M d D : ℝ) (q : ℝ → Profile) : Prop :=
  ∀ t κ : ℝ, kappaStar M ≤ κ → |spectralI 1 κ (q t) - spectralI 1 κ (q 0)| ≤ D * κ ^ (-d)

private theorem mass_radius (s M : ℝ) (hs : 0 ≤ s) (q : ℝ → Profile) (hq : IsPeriodicSolution q)
    (hM : ‖toSobolev s (q 0)‖ ≤ M) (t : ℝ) : ‖toSobolev 0 (q t)‖ ≤ M := by
  have hm := mass_conserved q hq t
  rw [mass_eq_norm_zero_sq, mass_eq_norm_zero_sq] at hm
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm).le.trans ((norm_sobolev_mono 0 s hs _).trans hM)

private theorem radius_from_error (s M d D : ℝ) (hs : 0 < s) (hs₁ : s < 1) (hd : 2 * s < d) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ → Profile, IsPeriodicSolution q → ‖toSobolev s (q 0)‖ ≤ M →
      ErrorBound M d D q → ∀ t : ℝ, ‖toSobolev s (q t)‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := base_fractional_transfer s hs hs₁
  let K := kappaStar M
  have hk : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  let E := D / (d - 2 * s) * K ^ (2 * s - d)
  refine ⟨Real.sqrt ((1 + K ^ 2) ^ s * M ^ 2 + C * (M ^ 2 + E)), Real.sqrt_nonneg _, ?_⟩
  intro q hq hm he t
  apply Real.le_sqrt_of_sq_le
  have hmass := pow_le_pow_left₀ (norm_nonneg _) (mass_radius s M hs.le q hq hm t) 2
  have hini := (base_initial_split s hs hs₁ 1 K le_rfl hk (q 0)).1.trans
    (pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have ht := hc d D K hd hD hk (q 0) (q t) (fun κ hκ => he t κ hκ)
  exact (norm_low_tail s K hs.le (q t)).trans (add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
    (ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left hini E) hC.le)))

private theorem power_decay (a : ℝ) (ha : a < 0) : Tendsto (fun x : ℝ => x ^ a) atTop (𝓝 0) := by
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ha)

private theorem decay_scaled_sq (a : ℝ) (ha : a < 0) : Tendsto (fun x : ℝ => (4 * x ^ 2) ^ a) atTop (𝓝 0) :=
  (power_decay a ha).comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4)).2 (tendsto_pow_atTop (by decide)))

private theorem tails_from_error (s M d D : ℝ) (hs : 0 < s) (hs₁ : s < 1) (hd : 2 * s < d) (hD : 0 ≤ D)
    (Q : Set Profile) (q : Profile → ℝ → Profile) (hi : ∀ u ∈ Q, q u 0 = u)
    (hB : ∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) (ht : UniformTailDecay s Q) (hE : ∀ u ∈ Q, ErrorBound M d D (q u)) :
    UniformTailDecay s (orbit Q q) := by
  obtain ⟨C, hC, hc⟩ := base_fractional_transfer s hs hs₁
  intro ε hε
  let η := ε / (3 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L₀, _, hL₀⟩ := ht η hη
  let L := max 1 L₀
  have hlow : Tendsto (fun r : ℝ => L ^ 2 * (4 * r ^ 2) ^ (s - 1) * M ^ 2) atTop (𝓝 0) := by
    simpa using ((decay_scaled_sq _ (sub_neg.mpr hs₁)).const_mul (L ^ 2)).mul_const (M ^ 2)
  have herr : Tendsto (fun r : ℝ => D / (d - 2 * s) * r ^ (2 * s - d)) atTop (𝓝 0) := by
    simpa using (power_decay _ (sub_neg.mpr hd)).const_mul (D / (d - 2 * s))
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((hlow.eventually_lt_const hη).and (herr.eventually_lt_const hη))
  let R := max (kappaStar M) A
  have hk : 1 ≤ kappaStar M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨R, (zero_le_one.trans hk).trans (le_max_left _ _), ?_⟩
  rintro r hr p ⟨u, hu, t, rfl⟩
  have hKr := (le_max_left (kappaStar M) A).trans hr
  obtain ⟨hlo, her⟩ := hA r ((le_max_right _ _).trans hr)
  have hmass := pow_le_pow_left₀ (norm_nonneg _) ((norm_sobolev_mono 0 s hs.le u).trans (hB u hu)) 2
  have hlim := (mul_le_mul_of_nonneg_left hmass
    (by positivity : 0 ≤ L ^ 2 * (4 * r ^ 2) ^ (s - 1))).trans_lt hlo
  have hinit := (base_initial_split s hs hs₁ L r (le_max_left _ _) (hk.trans hKr) u).2.trans_lt
    (add_lt_add hlim (hL₀ L (le_max_right _ _) u hu))
  have htrans := hc d D r hd hD (hk.trans hKr) (q u 0) (q u t) (fun κ hκ => hE u hu t κ (hKr.trans hκ))
  rw [hi u hu] at htrans
  calc
    _ ≤ _ := htrans
    _ < C * (η + η + η) := mul_lt_mul_of_pos_left (add_lt_add hinit her) hC
    _ = ε := by dsimp [η]; field_simp; ring

private abbrev SpatialOrbit (s M : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) →
    (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) ∧
    (SpatialEquicontinuous s Q → UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q))

private theorem spatial_orbit_of_tails (s B : ℝ) (Q : Set Profile) (q : Profile → ℝ → Profile)
    (hb : ∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) (ht : UniformTailDecay s (orbit Q q)) :
    UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q) := by
  refine ⟨ht, (spatialEquicontinuous_iff_uniformTailDecay s (orbit Q q) ⟨B, ?_⟩).mpr ht⟩
  rintro p ⟨u, hu, t, rfl⟩
  exact hb u hu t

private theorem positive_orbit (s M d D : ℝ) (hs : 0 < s) (hs₁ : s < 1) (hd : 2 * s < d) (hD : 0 ≤ D)
    (err : ∀ q : ℝ → Profile, IsPeriodicSolution q → ‖toSobolev s (q 0)‖ ≤ M → ErrorBound M d D q) : SpatialOrbit s M := by
  obtain ⟨B, hB, hbound⟩ := radius_from_error s M d D hs hs₁ hd hD
  refine ⟨B, hB, ?_⟩
  intro Q q hq hi hm
  have hinit (u : Profile) (hu : u ∈ Q) : ‖toSobolev s (q u 0)‖ ≤ M := by simpa only [hi u hu] using hm u hu
  have he := fun u hu => err (q u) (hq u hu) (hinit u hu)
  have hb := fun u hu => hbound (q u) (hq u hu) (hinit u hu) (he u hu)
  refine ⟨hb, fun h => spatial_orbit_of_tails s B Q q hb ?_⟩
  exact tails_from_error s M d D hs hs₁ hd hD Q q hi hm ((spatialEquicontinuous_iff_uniformTailDecay s Q ⟨M, hm⟩).mp h) he

private theorem zero_orbit (M : ℝ) (hM : 0 ≤ M) : SpatialOrbit 0 M := by
  obtain ⟨C, _, hcmp⟩ := base_I_errors
  refine ⟨M, hM, ?_⟩
  intro Q q hq hi hm
  have hinit (u : Profile) (hu : u ∈ Q) : ‖toSobolev 0 (q u 0)‖ ≤ M := by simpa only [hi u hu] using hm u hu
  have hb := fun u hu => mass_radius 0 M le_rfl (q u) (hq u hu) (hinit u hu)
  refine ⟨hb, ?_⟩
  intro he
  apply spatial_orbit_of_tails 0 M Q q hb
  have ht := (spatialEquicontinuous_iff_uniformTailDecay 0 Q ⟨M, hm⟩).mp he
  intro ε hε
  let η := ε / 16
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L₀, _, hL₀⟩ := ht η hη
  let L := max 1 L₀
  have hlow : Tendsto (fun r : ℝ => L ^ 2 / (4 * r ^ 2) * M ^ 2) atTop (𝓝 0) := by
    simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_zero, zero_mul] using
      ((decay_scaled_sq (-1) (by norm_num)).const_mul (L ^ 2)).mul_const (M ^ 2)
  have herr : Tendsto (fun r : ℝ => C * M ^ 3 * r ^ (-3/2 : ℝ)) atTop (𝓝 0) := by
    simpa using (power_decay (-3/2) (by norm_num)).const_mul (C * M ^ 3)
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((hlow.eventually_lt_const hη).and (herr.eventually_lt_const hη))
  have hk : 1 ≤ kappaStar M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨max (kappaStar M) A, (zero_le_one.trans hk).trans (le_max_left _ _), ?_⟩
  rintro r hr p ⟨u, hu, t, rfl⟩
  have hK := (le_max_left _ _).trans hr
  obtain ⟨hl, her⟩ := hA r ((le_max_right _ _).trans hr)
  have hscale := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm u hu) 2)
    (by positivity : 0 ≤ L ^ 2 / (4 * r ^ 2))).trans_lt hl
  have hsmall := (base_zero_detector L r (le_max_left _ _) (hk.trans hK) u).2.trans_lt
    (add_lt_add hscale (hL₀ L (le_max_right _ _) u hu))
  have hdiff := (le_abs_self _).trans ((hcmp M hM r hK (q u) (hq u hu) (hinit u hu)).1 t)
  rw [hi u hu] at hdiff
  have horb := (base_zero_detector L r (le_max_left _ _) (hk.trans hK) (q u t)).1
  change C * M ^ 3 * r ^ (-3/2 : ℝ) < ε / 16 at her
  change spectralI 1 r u < ε / 16 + ε / 16 at hsmall
  linarith

theorem base_orbit : ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) →
    (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) ∧
    (SpatialEquicontinuous s Q → UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q)) := by
  intro s hs hs₁ M hM
  rcases hs.eq_or_lt with rfl | hs₀
  · exact zero_orbit M hM
  obtain ⟨C, hC, hcmp⟩ := base_I_errors
  have coarse (a : ℝ) (ha : 0 ≤ a) (q : ℝ → Profile) (hq : IsPeriodicSolution q) (hm : ‖toSobolev a (q 0)‖ ≤ M) :
      ErrorBound M (3/2) (C * M ^ 3) q := by
    intro t κ hk
    simpa only [neg_div] using (hcmp M hM κ hk q hq ((norm_sobolev_mono 0 a ha _).trans hm)).1 t
  by_cases hsmall : s < 3/4
  · exact positive_orbit s M (3/2) (C * M ^ 3) hs₀ hs₁ (by linarith) (by positivity) (coarse s hs)
  obtain ⟨A, hA, hbound⟩ := radius_from_error (2/3) M (3/2) (C * M ^ 3)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  let K := Real.sqrt (∑' j : ℤ, (1 + frequency j ^ 2) ^ (-2/3 : ℝ))
  let D := K * A
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hD : 0 ≤ D := mul_nonneg hK hA
  apply positive_orbit s M 2 (C * M ^ 2 * D) hs₀ hs₁ (by linarith) (by positivity)
  intro q hq hm
  have hbase := (norm_sobolev_mono (2/3) s (by linarith) _).trans hm
  have htwo := hbound q hq hbase (coarse (2/3) (by norm_num) q hq hbase)
  have hsup (t : ℝ) : ‖(q t).toContinuousMap‖ ≤ D :=
    (sup_le_twoThirds (q t)).trans (mul_le_mul_of_nonneg_left (htwo t) hK)
  intro t κ hk
  have hκ : 0 < κ := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left 2 _).trans hk)
  have hf := (hcmp M hM κ hk q hq ((norm_sobolev_mono 0 s hs _).trans hm)).2 D hD hsup t
  simpa only [Real.rpow_neg hκ.le, Real.rpow_two, div_eq_mul_inv] using hf

end KdV.Stage5
