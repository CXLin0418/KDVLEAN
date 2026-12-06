import KdVLean.NegativeSobolevOrbitBounds
import KdVLean.ShiftedSobolevDecay
import KdVLean.HMinusOneOrbitEquicontinuity

/-! S3-09: all-time Fourier tails and spatial equicontinuity of the supplied
Schwartz KdV family. The endpoint s = -1 is inherited separately from Stage 2. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

theorem sobolev_tail_weight_le_shifted (s K ξ : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (hξ : K < |ξ|) :
    (1 + ξ ^ 2) ^ s ≤ (2 : ℝ) ^ (-s) * (ξ ^ 2 + K ^ 2) ^ s := by
  have hsq : K ^ 2 ≤ ξ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (zero_le_one.trans hK) hξ.le 2
  have hw : ((2 : ℝ) * (1 + ξ ^ 2)) ^ s ≤ (ξ ^ 2 + K ^ 2) ^ s :=
    Real.rpow_le_rpow_of_nonpos (show 0 < ξ ^ 2 + K ^ 2 by positivity) (by nlinarith) hs
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 1 + ξ ^ 2)] at hw
  simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm] using
    (le_div_iff₀' (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s)).mpr hw

theorem sobolev_tail_density_le_shifted (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) (ξ : ℝ) (hξ : K < |ξ|) :
    sobolevDensity s q ξ ≤ (2 : ℝ) ^ (-s) * shiftedSobolevDensity s K q ξ := by
  simpa only [sobolevDensity, shiftedSobolevDensity, mul_assoc] using
    mul_le_mul_of_nonneg_right (sobolev_tail_weight_le_shifted s K ξ hs hK hξ)
      (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)

theorem sobolevTail_le_shiftedSobolevIntegral (s K : ℝ) (hs : s ≤ 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) :
    sobolevTail s K q ≤ (2 : ℝ) ^ (-s) * shiftedSobolevIntegral s K q :=
  ((setIntegral_mono_on (integrable_sobolevDensity s q).integrableOn
    ((integrable_shiftedSobolevDensity s K hs hK q).const_mul ((2 : ℝ) ^ (-s))).integrableOn
    (measurableSet_fourierTail K) (sobolev_tail_density_le_shifted s K hs hK q)).trans
    (setIntegral_le_integral
      ((integrable_shiftedSobolevDensity s K hs hK q).const_mul ((2 : ℝ) ^ (-s)))
      (ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (shiftedSobolevDensity_nonneg s K q ξ))))).trans_eq (integral_const_mul _ _)

/-- One cutoff controls every real time through the initial shifted norm. -/
theorem solution_sobolevTail_le_initial_shifted (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M K : ℝ) (hlarge : initialKappa M ≤ K)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ, sobolevTail s K (q q₀ t) ≤
      (2 : ℝ) ^ (-s) * negativeSobolevTransportConstant s * shiftedSobolevIntegral s K q₀ :=
  fun q₀ hq₀ t =>
    ((sobolevTail_le_shiftedSobolevIntegral s K hs0.le ((one_le_initialKappa M).trans hlarge)
      (q q₀ t)).trans
      (mul_le_mul_of_nonneg_left
        (sobolev_family_shifted_transport s hs hs0 Q M K hlarge q hsol hinit hbound q₀ hq₀ t)
        (Real.rpow_nonneg (by norm_num) _))).trans_eq (mul_assoc _ _ _).symm

/-- The guide's quantitative tail estimate, with the individual initial tail retained.
Any uniform bound on those initial tails therefore gives the stated family estimate. -/
theorem solution_sobolevTail_le_initial_split (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M K N : ℝ) (hlarge : initialKappa M ≤ K) (hN : 1 ≤ N)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ, sobolevTail s K (q q₀ t) ≤
      (2 : ℝ) ^ (-s) * negativeSobolevTransportConstant s *
        (K ^ (2 * s) * (1 + N ^ 2) ^ (-s) * M ^ 2 + sobolevTail s N q₀) :=
  fun q₀ hq₀ t =>
    (solution_sobolevTail_le_initial_shifted s hs hs0 Q M K hlarge q hsol hinit hbound q₀ hq₀ t).trans
      (mul_le_mul_of_nonneg_left
        (shiftedSobolevIntegral_le_split_bound s K N M hs0.le
          ((one_le_initialKappa M).trans hlarge) (zero_le_one.trans hN) q₀ (hbound q₀ hq₀))
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (negativeSobolevTransportConstant_pos s hs hs0).le))

/-- Initial equicontinuity gives a single Fourier cutoff for the entire all-time orbit. -/
theorem uniformSobolevTailDecay_schwartzOrbit (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M)
    (heq : SobolevSpatialEquicontinuous s Q) : UniformSobolevTailDecay s (schwartzOrbit Q q) := by
  intro η hη
  have hC : 0 < (2 : ℝ) ^ (-s) * negativeSobolevTransportConstant s :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (negativeSobolevTransportConstant_pos s hs hs0)
  obtain ⟨K₀, hK₀, hshift⟩ :=
    uniformShiftedSobolevDecay_of_sobolevSpatialEquicontinuous s hs0 Q M hbound heq
      (η / ((2 : ℝ) ^ (-s) * negativeSobolevTransportConstant s)) (div_pos hη hC)
  refine ⟨max (initialKappa M) K₀, hK₀.trans (le_max_right _ _), fun N hN p hp => ?_⟩
  obtain ⟨q₀, hq₀, t, rfl⟩ := hp
  exact (solution_sobolevTail_le_initial_shifted s hs hs0 Q M N
    ((le_max_left _ _).trans hN) q hsol hinit hbound q₀ hq₀ t).trans_lt
    ((lt_div_iff₀' hC).mp (hshift N ((le_max_right _ _).trans hN) q₀ hq₀))

theorem sobolevSpatialEquicontinuous_schwartzOrbit (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M)
    (heq : SobolevSpatialEquicontinuous s Q) : SobolevSpatialEquicontinuous s (schwartzOrbit Q q) :=
  sobolevSpatialEquicontinuous_of_uniformSobolevTailDecay s (schwartzOrbit Q q) (sobolevOrbitBound s M)
    (sobolev_schwartzOrbit_norm_le s hs hs0 Q M hM q hsol hinit hbound)
    (uniformSobolevTailDecay_schwartzOrbit s hs hs0 Q M q hsol hinit hbound heq)

/-- The new strict-range theorem, with its explicit common radius. -/
theorem stage3_strict_bounded_spatialEquicontinuous_orbit (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M)
    (heq : SobolevSpatialEquicontinuous s Q) :
    (∀ q₀ ∈ Q, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ sobolevOrbitBound s M) ∧
      Bornology.IsBounded (schwartzToSobolevReal s '' schwartzOrbit Q q) ∧
      SobolevSpatialEquicontinuous s (schwartzOrbit Q q) :=
  ⟨sobolev_family_norm_le s hs hs0 Q M hM q hsol hinit hbound,
    sobolev_isBounded_schwartzOrbit s hs hs0 Q M hM q hsol hinit hbound,
    sobolevSpatialEquicontinuous_schwartzOrbit s hs hs0 Q M hM q hsol hinit hbound heq⟩

/-- Main Stage 3 theorem for the whole interval `[-1,0)`. The new multiplier
argument is used only for `-1<s<0`; Stage 2 supplies `s=-1` directly. -/
theorem stage3_bounded_spatialEquicontinuous_orbit (s : ℝ) (hs : -1 ≤ s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M)
    (heq : SobolevSpatialEquicontinuous s Q) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ q₀ ∈ Q, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ B) ∧
      Bornology.IsBounded (schwartzToSobolevReal s '' schwartzOrbit Q q) ∧
      SobolevSpatialEquicontinuous s (schwartzOrbit Q q) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · exact ⟨orbitBound M, orbitBound_nonneg M hM,
      stage2_bounded_spatialEquicontinuous_orbit Q M hM q hsol hinit hbound heq⟩
  · exact ⟨sobolevOrbitBound s M, sobolevOrbitBound_nonneg s M hM,
      stage3_strict_bounded_spatialEquicontinuous_orbit s hs hs0 Q M hM q hsol hinit hbound heq⟩

/-- The main conclusion with one translation radius chosen before every initial
profile, every real time, and every sufficiently small spatial translation. -/
theorem stage3_solution_family_uniform_translation_bound (s : ℝ) (hs : -1 ≤ s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M)
    (heq : SobolevSpatialEquicontinuous s Q) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q₀ ∈ Q, ∀ t h : ℝ, |h| < δ →
      ‖schwartzToSobolevReal s (schwartzTranslate h (q q₀ t) - q q₀ t)‖ < ε := by
  intro ε hε
  obtain ⟨_, _, _, _, heqOrbit⟩ :=
    stage3_bounded_spatialEquicontinuous_orbit s hs hs0 Q M hM q hsol hinit hbound heq
  obtain ⟨δ, hδ, ht⟩ := heqOrbit ε hε
  exact ⟨δ, hδ, fun q₀ hq₀ t h hh => ht (q q₀ t) ⟨q₀, hq₀, t, rfl⟩ h hh⟩

end KdV
