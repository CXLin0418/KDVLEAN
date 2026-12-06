import KdVLean.Stage5.HigherOrbit
import KdVLean.Stage5.BaseTransfer
import KdVLean.Stage4.OrbitBound

/-! Assembly in the standard periodic Sobolev norm at every prescribed real order. -/

noncomputable section
namespace KdV.Stage5

theorem shifted_orbit_above_one : ∀ s : ℝ, 1 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, norm4 s u ≤ M) →
      (∀ u ∈ Q, ∀ t : ℝ, norm4 s (q u t) ≤ B) ∧ (smallTails s Q → smallTails s (orbit Q q)) := by
  intro s hs M hM
  obtain ⟨n,hn,heq | ⟨hl,hh⟩⟩ := stage4_upper_order_cases s hs
  · subst s
    obtain ⟨B,hB,hbound⟩ := integer_orbit_bound (n-1) M hM
    refine ⟨B,hM.trans hB,?_⟩
    intro Q q hsol hi hm
    exact ⟨hbound Q q hsol hi hm, integer_orbit_tails n hn M hM Q q hsol hi hm⟩
  · exact fractional_orbit n hn s hl hh M hM

private theorem standard_le_shifted (s : ℝ) (hs : 0 ≤ s) (q : Profile) : ‖toSobolev s q‖ ≤ norm4 s q := by
  have h := (shiftedNormSq_compare s (toSobolev s q)).1
  rw [min_eq_left (Real.one_le_rpow (by norm_num) hs), one_mul] at h
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h)).mpr h

private theorem compare_tails (s R : ℝ) (hs : 0 ≤ s) (q : Profile) :
    standardTail s R q ≤ tail4 s R q ∧ tail4 s R q ≤ (4 : ℝ)^s * standardTail s R q := by
  simpa only [tail4, toSobolev_tail, min_eq_left (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) hs),
    max_eq_right (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) hs), one_mul] using
    shiftedTail_compare s (toSobolev s q) R

private theorem tails_bridge (s : ℝ) (hs : 0 ≤ s) (Q : Set Profile) : UniformTailDecay s Q ↔ smallTails s Q := by
  have hfour : 0 < (4 : ℝ)^s := by positivity
  constructor
  · intro h ε hε
    obtain ⟨R,hR,hb⟩ := h (ε / (4 : ℝ)^s) (div_pos hε hfour)
    refine ⟨R,hR,fun r hr q hq => (compare_tails s r hs q).2.trans_lt ?_⟩
    simpa only [mul_comm ((4 : ℝ)^s)] using (lt_div_iff₀ hfour).mp (hb r hr q hq)
  · intro h ε hε
    obtain ⟨R,hR,hb⟩ := h ε hε
    exact ⟨R,hR,fun r hr q hq => (compare_tails s r hs q).1.trans_lt (hb r hr q hq)⟩

theorem spatial_orbit_all_orders : ∀ s : ℝ, -1 ≤ s → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev s u‖ ≤ M) →
      (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev s (q u t)‖ ≤ B) ∧
      (SpatialEquicontinuous s Q → UniformTailDecay s (orbit Q q) ∧ SpatialEquicontinuous s (orbit Q q)) := by
  intro s hs M hM
  rcases hs.eq_or_lt with rfl | hneg
  · refine ⟨Real.sqrt (40 * KdV.initialKappa M ^ 2 * M ^ 2), Real.sqrt_nonneg _, ?_⟩
    intro Q q hsol hi hm
    obtain ⟨hb,ht⟩ := endpoint_orbit M hM Q q hsol hi hm
    exact ⟨fun u hu t => (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (hb u hu t))).mpr (hb u hu t), ht⟩
  by_cases hzero : s < 0
  · exact negative_orbit s hneg hzero M hM
  by_cases hbase : s < 1
  · exact base_orbit s (le_of_not_gt hzero) hbase M hM
  have hs₀ := le_of_not_gt hzero
  let M₄ := (2 : ℝ)^s * M
  obtain ⟨B,hB,hall⟩ := shifted_orbit_above_one s (le_of_not_gt hbase) M₄ (mul_nonneg (by positivity) hM)
  refine ⟨B,hB,?_⟩
  intro Q q hsol hi hm
  have hm₄ (u : Profile) (hu : u ∈ Q) : norm4 s u ≤ M₄ :=
    shifted_initial_radius s M (toSobolev s u) hs₀ (hm u hu)
  obtain ⟨bound,tails⟩ := hall Q q hsol hi hm₄
  have hb (u : Profile) (hu : u ∈ Q) (t : ℝ) := (standard_le_shifted s hs₀ (q u t)).trans (bound u hu t)
  refine ⟨hb,?_⟩
  intro he
  have ht := ((spatialEquicontinuous_iff_uniformTailDecay s Q ⟨M,hm⟩).mp he)
  have ho := (tails_bridge s hs₀ _).mpr (tails ((tails_bridge s hs₀ Q).mp ht))
  have hbo : ∀ v ∈ orbit Q q, ‖toSobolev s v‖ ≤ B := by
    rintro _ ⟨u,hu,t,rfl⟩
    exact hb u hu t
  exact ⟨ho,(spatialEquicontinuous_iff_uniformTailDecay s _ ⟨B,hbo⟩).mpr ho⟩

end KdV.Stage5
