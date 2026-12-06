import KdVLean.Stage5.MixedCycle

/-! One-sided derivatives of the periodic Green kernel and its two-vertex jump identity. -/

noncomputable section
open MeasureTheory Set
open scoped Topology
namespace KdV.Stage5

/-- Real part of the periodic resolvent kernel, which is real for positive κ. -/
def greenValue (κ : ℝ) (z : UnitAddCircle) : ℝ := (periodicGreen κ z).re

/-- The derivative along translation of the actual kernel on the circle. -/
def greenSlope (κ : ℝ) (z : UnitAddCircle) : ℝ :=
  deriv (fun t : ℝ => greenValue κ (z + (t : UnitAddCircle))) 0

/-- Product of the two kernels adjacent to the distinguished vertex. -/
def greenPair (κ : ℝ) (a b x : UnitAddCircle) : ℝ :=
  greenValue κ (a - x) * greenValue κ (x - b)

private def branch (κ x : ℝ) : ℝ :=
  (Real.exp (-κ * x) + Real.exp (-κ * (1 - x))) / (2 * κ * (1 - Real.exp (-κ)))

private def slope (κ x : ℝ) : ℝ :=
  (-κ * Real.exp (-κ * x) + κ * Real.exp (-κ * (1 - x))) / (2 * κ * (1 - Real.exp (-κ)))

private theorem value_branch (κ : ℝ) (hκ : 0 < κ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    greenValue κ (x : UnitAddCircle) = branch κ x :=
  congrArg Complex.re (periodicGreen_on_period κ hκ x hx)

private theorem exp_derivatives (κ x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-κ * t)) (Real.exp (-κ * x) * -κ) x ∧
    HasDerivAt (fun t : ℝ => Real.exp (-κ * (1 - t))) (Real.exp (-κ * (1 - x)) * κ) x := by
  constructor
  · simpa using ((hasDerivAt_id x).const_mul (-κ)).exp
  · simpa using (((hasDerivAt_id x).const_sub 1).const_mul (-κ)).exp

private theorem branch_deriv (κ x : ℝ) : HasDerivAt (branch κ) (slope κ x) x := by
  obtain ⟨ha, hb⟩ := exp_derivatives κ x
  convert (ha.add hb).div_const (2 * κ * (1 - Real.exp (-κ))) using 1
  · rfl
  · unfold slope
    ring

private theorem slope_deriv (κ x : ℝ) : HasDerivAt (slope κ) (κ ^ 2 * branch κ x) x := by
  obtain ⟨ha, hb⟩ := exp_derivatives κ x
  convert ((ha.const_mul (-κ)).add (hb.const_mul κ)).div_const (2 * κ * (1 - Real.exp (-κ))) using 1
  · rfl
  · unfold branch
    ring

private theorem branch_ends (κ : ℝ) (hκ : 0 < κ) :
    branch κ 1 = branch κ 0 ∧ slope κ 0 = -(1 / 2) ∧ slope κ 1 = 1 / 2 := by
  have hE : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  simp only [branch, slope, mul_one, mul_zero, sub_zero, sub_self, Real.exp_zero]
  constructor
  · ring
  constructor <;> field_simp [ne_of_gt hκ, ne_of_gt hE] <;> ring

theorem periodicGreen_right_cusp : ∀ (κ : ℝ), 0 < κ →
    HasDerivWithinAt (fun t : ℝ => greenValue κ (t : UnitAddCircle)) (-(1 / 2)) (Ici 0) 0 := by
  intro κ hκ
  rw [← (branch_ends κ hκ).2.1]
  apply (branch_deriv κ 0).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (le_refl 0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
  exact value_branch κ hκ t ⟨ht, ht'.le⟩

theorem periodicGreen_left_cusp : ∀ (κ : ℝ), 0 < κ →
    HasDerivWithinAt (fun t : ℝ => greenValue κ (t : UnitAddCircle)) (1 / 2) (Iic 0) 0 := by
  intro κ hκ
  have hd : HasDerivAt (fun t : ℝ => branch κ (t + 1)) (slope κ 1) 0 := by
    simpa [Function.comp_def] using (branch_deriv κ (0 + 1)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ))
  rw [← (branch_ends κ hκ).2.2]
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp : (0 : ℝ) ∈ Iic 0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht ht'
  rw [← value_branch κ hκ (t + 1) ⟨by linarith [show -1 < t from ht'], by linarith [show t ≤ 0 from ht]⟩, AddCircle.coe_add_period]

private theorem branch_bound (κ : ℝ) (hκ : 0 < κ) (x : ℝ) : |slope κ x| ≤ κ * branch κ x := by
  have hE : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden : 0 < 2 * κ * (1 - Real.exp (-κ)) := by positivity
  rw [slope, abs_div, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) hden.le).trans_eq ?_
  simp only [branch, abs_mul, abs_neg, abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]
  ring

private theorem derivative_translate (κ : ℝ) (hκ : 0 < κ) (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => greenValue κ ((d : UnitAddCircle) + (t : UnitAddCircle))) (slope κ d) 0 := by
  have hd' : HasDerivAt (fun t : ℝ => branch κ (t + d)) (slope κ d) 0 := by
    simpa [Function.comp_def] using (branch_deriv κ (0 + d)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const d)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -d < 0 by linarith [hd.1]) (show 0 < 1 - d by linarith [hd.2])] with t ht
  rw [← value_branch κ hκ (t + d) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp [add_comm]

private theorem interior_representative (z : UnitAddCircle) (hz : z ≠ 0) :
    ∃ d : ℝ, d ∈ Ioo (0 : ℝ) 1 ∧ (d : UnitAddCircle) = z := by
  let r := AddCircle.equivIco (1 : ℝ) 0 z
  have hr : (r.val : UnitAddCircle) = z := AddCircle.coe_equivIco
  refine ⟨r.val, ⟨lt_of_le_of_ne r.property.1 ?_, by simpa using r.property.2⟩, hr⟩
  intro he
  apply hz
  rw [← hr, ← he]
  rfl

theorem periodicGreen_off_cusp : ∀ (κ : ℝ), 0 < κ → ∀ z : UnitAddCircle, z ≠ 0 →
    HasDerivAt (fun t : ℝ => greenValue κ (z + (t : UnitAddCircle))) (greenSlope κ z) 0 ∧
    |greenSlope κ z| ≤ κ * greenValue κ z := by
  intro κ hκ z hz
  obtain ⟨d, hd, rfl⟩ := interior_representative z hz
  have h := derivative_translate κ hκ d hd
  rw [greenSlope, h.deriv, value_branch κ hκ d ⟨hd.1.le, hd.2.le⟩]
  exact ⟨h, branch_bound κ hκ d⟩

private theorem profile_derivative (q : Profile) (m : ℕ) (r t : ℝ) :
    HasDerivAt (fun x : ℝ => (q.spatialDeriv m).pullback (x + r))
      ((q.spatialDeriv (m + 1)).pullback (t + r)) t := by
  have h : HasDerivAt (q.spatialDeriv m).pullback ((q.spatialDeriv (m + 1)).pullback (t + r)) (t + r) := by
    change HasDerivAt (iteratedDeriv m q.pullback) (iteratedDeriv (m + 1) q.pullback (t + r)) _
    rw [iteratedDeriv_succ]
    exact (((q.spatialDeriv m).smooth.differentiable (by simp)) _).hasDerivAt
  simpa [Function.comp_def] using h.comp t ((hasDerivAt_id t).add_const r)

private def flux (κ : ℝ) (q : Profile) (r c t : ℝ) : ℝ :=
  -(q.spatialDeriv 2).pullback (t + r) * (branch κ (t + c) * branch κ t) +
    (q.spatialDeriv 1).pullback (t + r) * (slope κ (t + c) * branch κ t + branch κ (t + c) * slope κ t) +
    2 * q.pullback (t + r) * (κ ^ 2 * (branch κ (t + c) * branch κ t) - slope κ (t + c) * slope κ t)

private def density (κ : ℝ) (q : Profile) (r c t : ℝ) : ℝ :=
  (-(q.spatialDeriv 3).pullback (t + r) + 4 * κ ^ 2 * (q.spatialDeriv 1).pullback (t + r)) *
    (branch κ (t + c) * branch κ t)

private theorem flux_deriv (κ : ℝ) (q : Profile) (r c t : ℝ) :
    HasDerivAt (flux κ q r c) (density κ q r c t) t := by
  have h0 : HasDerivAt (fun x => q.pullback (x + r)) ((q.spatialDeriv 1).pullback (t + r)) t := by
    simpa only [Profile.spatialDeriv, Profile.pullback, Profile.ofPeriodic, ContinuousMap.coe_mk,
      Function.Periodic.lift_coe, iteratedDeriv_zero] using profile_derivative q 0 r t
  have ha : HasDerivAt (fun x => branch κ (x + c)) (slope κ (t + c)) t := by
    simpa [Function.comp_def] using (branch_deriv κ (t + c)).comp t ((hasDerivAt_id t).add_const c)
  have hA : HasDerivAt (fun x => slope κ (x + c)) (κ ^ 2 * branch κ (t + c)) t := by
    simpa [Function.comp_def] using (slope_deriv κ (t + c)).comp t ((hasDerivAt_id t).add_const c)
  have hb := branch_deriv κ t
  have hB := slope_deriv κ t
  have hP := ha.mul hb
  convert ((((profile_derivative q 2 r t).neg.mul hP).add
    ((profile_derivative q 1 r t).mul ((hA.mul hb).add (ha.mul hB)))).add
    ((h0.const_mul 2).mul ((hP.const_mul (κ ^ 2)).sub (hA.mul hB)))) using 1
  · rfl
  · simp only [density, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    ring

private theorem branch_reflect (κ d : ℝ) :
    branch κ (1 - d) = branch κ d ∧ slope κ (1 - d) = -slope κ d := by
  simp only [branch, slope, sub_sub_cancel]
  constructor <;> ring

private theorem density_continuous (κ : ℝ) (q : Profile) (r c : ℝ) : Continuous (density κ q r c) := by
  have hG : Continuous (branch κ) := continuous_iff_continuousAt.mpr fun x => (branch_deriv κ x).continuousAt
  unfold density
  exact ((((q.spatialDeriv 3).smooth.continuous.comp (continuous_id.add continuous_const)).neg.add
    (continuous_const.mul ((q.spatialDeriv 1).smooth.continuous.comp (continuous_id.add continuous_const)))).mul
    ((hG.comp (continuous_id.add continuous_const)).mul hG))

private theorem interval_flux (κ : ℝ) (q : Profile) (r c l u : ℝ) :
    ∫ t in l..u, density κ q r c t = flux κ q r c u - flux κ q r c l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => flux_deriv κ q r c t)
    ((density_continuous κ q r c).intervalIntegrable l u)

private theorem coordinate_pair (κ : ℝ) (hκ : 0 < κ) (r d t : ℝ) :
    greenPair κ ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle) ((t + r : ℝ) : UnitAddCircle) =
      greenValue κ ((t - d : ℝ) : UnitAddCircle) * greenValue κ (t : UnitAddCircle) := by
  have h (z : UnitAddCircle) : greenValue κ (-z) = greenValue κ z := congrArg Complex.re (periodicGreen_even κ hκ z)
  simp only [greenPair, AddCircle.coe_add, AddCircle.coe_sub, add_sub_add_right_eq_sub, add_sub_cancel_right]
  rw [← neg_sub (t : UnitAddCircle) (d : UnitAddCircle), h]

private theorem flux_jumps (κ : ℝ) (hκ : 0 < κ) (q : Profile) (r d : ℝ) :
    (flux κ q r (1 - d) d - flux κ q r (1 - d) 0) + (flux κ q r (-d) 1 - flux κ q r (-d) d) =
      branch κ d * ((q.spatialDeriv 1).pullback (d + r) + (q.spatialDeriv 1).pullback r) +
        2 * slope κ d * (q.pullback r - q.pullback (d + r)) := by
  have hp (p : Profile) : p.pullback (1 + r) = p.pullback r := by
    change p.toContinuousMap ((1 + r : ℝ) : UnitAddCircle) = _
    rw [add_comm, AddCircle.coe_add_period]
    rfl
  obtain ⟨hB, h0, h1⟩ := branch_ends κ hκ
  obtain ⟨hr, hs⟩ := branch_reflect κ d
  simp only [flux, zero_add, add_neg_cancel, show d + (1 - d) = 1 by ring, ← sub_eq_add_neg 1 d,
    hp, hB, h0, h1, hr, hs]
  ring

private theorem haar_period (f : UnitAddCircle → ℝ) (r : ℝ) :
    ∫ x, f x ∂AddCircle.haarAddCircle = ∫ t in (0 : ℝ)..1, f ((t + r : ℝ) : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.intervalIntegral_preimage (1 : ℝ) r,
    intervalIntegral.integral_comp_add_right (fun x : ℝ => f (x : UnitAddCircle)), zero_add, add_comm r 1]

private def combined (κ : ℝ) (q : Profile) (a b x : UnitAddCircle) : ℝ :=
  (-(q.spatialDeriv 3).toContinuousMap x + 4 * κ ^ 2 * (q.spatialDeriv 1).toContinuousMap x) * greenPair κ a b x

private theorem pair_continuous (κ : ℝ) (a b : UnitAddCircle) : Continuous (greenPair κ a b) := by
  have hg : Continuous (greenValue κ) := Complex.continuous_re.comp (periodicGreen κ).continuous
  exact (hg.comp (continuous_const.sub continuous_id)).mul (hg.comp (continuous_id.sub continuous_const))

private theorem combined_continuous (κ : ℝ) (q : Profile) (a b : UnitAddCircle) : Continuous (combined κ q a b) :=
  ((q.spatialDeriv 3).toContinuousMap.continuous.neg.add
    (continuous_const.mul (q.spatialDeriv 1).toContinuousMap.continuous)).mul (pair_continuous κ a b)

private theorem combined_pieces (κ : ℝ) (hκ : 0 < κ) (q : Profile) (r d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) :
    let F := combined κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle)
    (∀ t ∈ Icc (0 : ℝ) d, F ((t + r : ℝ) : UnitAddCircle) = density κ q r (1 - d) t) ∧
    (∀ t ∈ Icc d (1 : ℝ), F ((t + r : ℝ) : UnitAddCircle) = density κ q r (-d) t) := by
  dsimp only
  constructor
  · intro t ht
    unfold combined density
    rw [coordinate_pair κ hκ, ← AddCircle.coe_add_period (1 : ℝ) (t - d),
      value_branch κ hκ _ ⟨by linarith [ht.1, hd.2], by linarith [ht.2]⟩,
      value_branch κ hκ t ⟨ht.1, ht.2.trans hd.2.le⟩, show t - d + 1 = t + (1 - d) by ring]
    rfl
  · intro t ht
    unfold combined density
    rw [coordinate_pair κ hκ, value_branch κ hκ (t - d) ⟨by linarith [ht.1], by linarith [ht.2, hd.1]⟩,
      value_branch κ hκ t ⟨hd.1.le.trans ht.1, ht.2⟩, sub_eq_add_neg]
    rfl

private theorem combined_integral (κ : ℝ) (hκ : 0 < κ) (q : Profile) (r d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) :
    ∫ x, combined κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle) x ∂AddCircle.haarAddCircle =
      branch κ d * ((q.spatialDeriv 1).pullback (d + r) + (q.spatialDeriv 1).pullback r) +
        2 * slope κ d * (q.pullback r - q.pullback (d + r)) := by
  let F := combined κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle)
  let f := fun t : ℝ => F ((t + r : ℝ) : UnitAddCircle)
  have hf : Continuous f := (combined_continuous κ q _ _).comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.add continuous_const))
  obtain ⟨hl, hr⟩ := combined_pieces κ hκ q r d hd
  have hleft : (∫ t in (0 : ℝ)..d, f t) = ∫ t in (0 : ℝ)..d, density κ q r (1 - d) t :=
    intervalIntegral.integral_congr (fun {t} ht => hl t ((uIcc_of_le hd.1.le) ▸ ht))
  have hright : (∫ t in d..1, f t) = ∫ t in d..1, density κ q r (-d) t :=
    intervalIntegral.integral_congr (fun {t} ht => hr t ((uIcc_of_le hd.2.le) ▸ ht))
  rw [haar_period F r]
  change (∫ t in (0 : ℝ)..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 d) (hf.intervalIntegrable d 1),
    hleft, hright, interval_flux, interval_flux, flux_jumps κ hκ]

theorem periodic_kernel_jump : ∀ (κ : ℝ), 0 < κ → ∀ (q : Profile) (a b : UnitAddCircle), a ≠ b →
    (∫ x, -(q.spatialDeriv 3).toContinuousMap x * greenPair κ a b x ∂AddCircle.haarAddCircle) =
      -(4 * κ ^ 2) * (∫ x, (q.spatialDeriv 1).toContinuousMap x * greenPair κ a b x ∂AddCircle.haarAddCircle) +
      greenValue κ (a - b) * ((q.spatialDeriv 1).toContinuousMap a + (q.spatialDeriv 1).toContinuousMap b) +
      2 * greenSlope κ (a - b) * (q.toContinuousMap b - q.toContinuousMap a) := by
  intro κ hκ q a b hab
  obtain ⟨d, hd, hdiff⟩ := interior_representative (a - b) (sub_ne_zero.mpr hab)
  let r : ℝ := AddCircle.equivIco (1 : ℝ) 0 b
  have hb : (r : UnitAddCircle) = b := AddCircle.coe_equivIco
  have ha : ((d + r : ℝ) : UnitAddCircle) = a := by rw [AddCircle.coe_add, hdiff, hb, sub_add_cancel]
  have hvalue : branch κ d = greenValue κ (a - b) := by
    rw [← hdiff, value_branch κ hκ d ⟨hd.1.le, hd.2.le⟩]
  have hslope : slope κ d = greenSlope κ (a - b) := by
    rw [← hdiff, greenSlope, (derivative_translate κ hκ d hd).deriv]
  have hint := combined_integral κ hκ q r d hd
  simp only [Profile.pullback, ha, hb, hvalue, hslope] at hint
  let p := greenPair κ a b
  have hi (m : ℕ) : Integrable (fun x => (q.spatialDeriv m).toContinuousMap x * p x) AddCircle.haarAddCircle :=
    (((q.spatialDeriv m).toContinuousMap.continuous.mul (pair_continuous κ a b))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hneg : Integrable (fun x => -(q.spatialDeriv 3).toContinuousMap x * p x) AddCircle.haarAddCircle := by
    simpa only [neg_mul, Pi.neg_def] using (hi 3).neg
  have he : combined κ q a b = fun x => -(q.spatialDeriv 3).toContinuousMap x * p x +
      (4 * κ ^ 2) * ((q.spatialDeriv 1).toContinuousMap x * p x) := by
    funext x
    unfold combined p
    ring
  rw [he, integral_add hneg ((hi 1).const_mul _), integral_const_mul] at hint
  dsimp only [p] at hint
  linarith only [hint]

private def vertexDensity (κ : ℝ) (q : Profile) (a b x : UnitAddCircle) : ℝ :=
  2 * q.toContinuousMap x * (q.spatialDeriv 1).toContinuousMap x * greenPair κ a b x -
    q.toContinuousMap x ^ 2 * greenSlope κ (a - x) * greenValue κ (x - b) +
    q.toContinuousMap x ^ 2 * greenValue κ (a - x) * greenSlope κ (x - b)

private def vertexPrimitive (κ : ℝ) (q : Profile) (r c t : ℝ) : ℝ :=
  q.pullback (t + r) ^ 2 * (branch κ (t + c) * branch κ t)

private def vertexBranch (κ : ℝ) (q : Profile) (r c t : ℝ) : ℝ :=
  2 * q.pullback (t + r) * (q.spatialDeriv 1).pullback (t + r) * (branch κ (t + c) * branch κ t) +
    q.pullback (t + r) ^ 2 * (slope κ (t + c) * branch κ t + branch κ (t + c) * slope κ t)

private theorem vertex_derivative (κ : ℝ) (q : Profile) (r c t : ℝ) :
    HasDerivAt (vertexPrimitive κ q r c) (vertexBranch κ q r c t) t := by
  have hq : HasDerivAt (fun x => q.pullback (x + r)) ((q.spatialDeriv 1).pullback (t + r)) t := by
    simpa only [Profile.spatialDeriv, Profile.pullback, Profile.ofPeriodic, ContinuousMap.coe_mk,
      Function.Periodic.lift_coe, iteratedDeriv_zero] using profile_derivative q 0 r t
  have hg : HasDerivAt (fun x => branch κ (x + c)) (slope κ (t + c)) t := by
    simpa [Function.comp_def] using (branch_deriv κ (t + c)).comp t ((hasDerivAt_id t).add_const c)
  convert (hq.fun_pow 2).mul (hg.mul (branch_deriv κ t)) using 1
  · rfl
  · simp [vertexBranch]

private theorem vertex_branch_continuous (κ : ℝ) (q : Profile) (r c : ℝ) : Continuous (vertexBranch κ q r c) := by
  have hq : Continuous q.pullback := q.smooth.continuous
  have hd : Continuous (q.spatialDeriv 1).pullback := (q.spatialDeriv 1).smooth.continuous
  have hb : Continuous (branch κ) := continuous_iff_continuousAt.mpr fun t => (branch_deriv κ t).continuousAt
  have hs : Continuous (slope κ) := continuous_iff_continuousAt.mpr fun t => (slope_deriv κ t).continuousAt
  unfold vertexBranch
  fun_prop

private theorem vertex_piece (κ : ℝ) (hκ : 0 < κ) (q : Profile) (r d c t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : t + c ∈ Ioo (0 : ℝ) 1) (he : ((t + c : ℝ) : UnitAddCircle) = ((t - d : ℝ) : UnitAddCircle)) :
    vertexDensity κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle) ((t + r : ℝ) : UnitAddCircle) =
      vertexBranch κ q r c t := by
  have hm : ((d + r : ℝ) : UnitAddCircle) - ((t + r : ℝ) : UnitAddCircle) = ((1 - (t + c) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, he, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_period]
    abel
  have hp : ((t + r : ℝ) : UnitAddCircle) - (r : UnitAddCircle) = (t : UnitAddCircle) := by simp
  have hv : 1 - (t + c) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hS (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : greenSlope κ (x : UnitAddCircle) = slope κ x :=
    (derivative_translate κ hκ x hx).deriv
  obtain ⟨hB, hD⟩ := branch_reflect κ (t + c)
  simp only [vertexDensity, greenPair, hm, hp, hS t ht, hS _ hv, value_branch κ hκ t ⟨ht.1.le, ht.2.le⟩,
    value_branch κ hκ _ ⟨hv.1.le, hv.2.le⟩, hB, hD, vertexBranch, Profile.pullback]
  ring

private theorem vertex_arc_integral (κ : ℝ) (q : Profile) (r c l u : ℝ) (hle : l ≤ u) (F : ℝ → ℝ)
    (he : EqOn F (vertexBranch κ q r c) (Ioo l u)) :
    IntervalIntegrable F volume l u ∧ (∫ t in l..u, F t) = vertexPrimitive κ q r c u - vertexPrimitive κ q r c l := by
  have hi : IntervalIntegrable (vertexBranch κ q r c) volume l u := (vertex_branch_continuous κ q r c).intervalIntegrable l u
  refine ⟨(intervalIntegrable_congr_uIoo (by simpa only [uIoo_of_le hle] using he)).mpr hi, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hle he]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => vertex_derivative κ q r c t) hi

private theorem vertex_full_period (κ : ℝ) (hκ : 0 < κ) (q : Profile) (r d : ℝ) (hd : d ∈ Ico (0 : ℝ) 1) :
    ∫ x, vertexDensity κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle) x ∂AddCircle.haarAddCircle = 0 := by
  let F := fun t : ℝ => vertexDensity κ q ((d + r : ℝ) : UnitAddCircle) (r : UnitAddCircle) (((t + r) : ℝ) : UnitAddCircle)
  have hl : EqOn F (vertexBranch κ q r (1 - d)) (Ioo 0 d) := by
    intro t ht
    apply vertex_piece κ hκ q r d (1 - d) t ⟨ht.1, ht.2.trans hd.2⟩
      ⟨by linarith [ht.1, hd.2], by linarith [ht.2]⟩
    rw [show t + (1 - d) = (t - d) + 1 by ring, AddCircle.coe_add_period]
  have hr : EqOn F (vertexBranch κ q r (-d)) (Ioo d 1) := by
    intro t ht
    exact vertex_piece κ hκ q r d (-d) t ⟨hd.1.trans_lt ht.1, ht.2⟩ ⟨by linarith [ht.1], by linarith [hd.1, ht.2]⟩ rfl
  obtain ⟨hil, hleft⟩ := vertex_arc_integral κ q r (1 - d) 0 d hd.1 F hl
  obtain ⟨hir, hright⟩ := vertex_arc_integral κ q r (-d) d 1 hd.2.le F hr
  rw [haar_period _ r]
  change (∫ t in (0 : ℝ)..1, F t) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals hil hir, hleft, hright]
  have hper : q.pullback (1 + r) = q.pullback r := by
    change q.toContinuousMap ((1 + r : ℝ) : UnitAddCircle) = _
    rw [add_comm, AddCircle.coe_add_period]
    rfl
  simp only [vertexPrimitive, zero_add, add_neg_cancel, show d + (1 - d) = 1 by ring,
    ← sub_eq_add_neg 1 d, (branch_ends κ hκ).1, hper]
  ring

theorem periodic_square_vertex_ibp : ∀ (κ : ℝ), 0 < κ → ∀ (q : Profile) (a b : UnitAddCircle),
    (∫ x, (2 * q.toContinuousMap x * (q.spatialDeriv 1).toContinuousMap x * greenPair κ a b x -
        (q.toContinuousMap x) ^ 2 * greenSlope κ (a - x) * greenValue κ (x - b) +
        (q.toContinuousMap x) ^ 2 * greenValue κ (a - x) * greenSlope κ (x - b)) ∂AddCircle.haarAddCircle) = 0 := by
  intro κ hκ q a b
  let r : ℝ := AddCircle.equivIco (1 : ℝ) 0 b
  let d : ℝ := AddCircle.equivIco (1 : ℝ) 0 (a - b)
  have hb : (r : UnitAddCircle) = b := AddCircle.coe_equivIco
  have hdiff : (d : UnitAddCircle) = a - b := AddCircle.coe_equivIco
  have hd : d ∈ Ico (0 : ℝ) 1 := by simpa [d] using (AddCircle.equivIco (1 : ℝ) 0 (a - b)).property
  have ha : ((d + r : ℝ) : UnitAddCircle) = a := by rw [AddCircle.coe_add, hdiff, hb, sub_add_cancel]
  simpa only [ha, hb, vertexDensity] using vertex_full_period κ hκ q r d hd

end KdV.Stage5
