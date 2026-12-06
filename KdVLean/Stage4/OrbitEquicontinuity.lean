import KdVLean.Stage4.OrbitTails
import KdVLean.Stage4.IntervalTranslationAverage
import KdVLean.SobolevFourierTails

/-! Uniform spatial translations of the supplied orbits. -/
noncomputable section
open Set
namespace KdV
open Stage4

/-- Spatial equicontinuity propagated through the direct interval and Fourier estimates. -/
theorem stage4_orbit_equicontinuity :
  ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, 0 ≤ M → ∀ (S : Set Profile) (q : Family),
    (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
    (∀ q₀ ∈ S, norm4 s q₀ ≤ M) → smallTranslations s S →
    smallTails s (schwartzOrbit S q) ∧ smallTranslations s (schwartzOrbit S q) := by
  intro s hs M hM S q hsol hi hm initial
  have tails := stage4_orbit_tails s hs M hM S q hsol hi hm
    (stage4_smallTails_of_interval_translations s S initial)
  refine ⟨tails, ?_⟩
  obtain ⟨B,hB,hbound⟩ := stage4_orbit_bound s hs M hM
  intro ε hε
  obtain ⟨K,hK,ht⟩ := tails (ε^2/8) (by positivity)
  let L := (K+1)*(B+1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨(ε/2)/L, div_pos (half_pos hε) hL, ?_⟩
  intro z hz h hh
  have htail := ht K le_rfl z hz
  obtain ⟨p,hp,t,rfl⟩ := hz
  have hb := hbound S q hsol hi hm p hp t
  have hk0 := zero_le_one.trans hK
  have hnorm : 0 ≤ norm4 s (q p t) := Real.sqrt_nonneg _
  have hlow : |h| * (K*norm4 s (q p t)) ≤ |h| * L := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mul_le_mul (by linarith : K ≤ K+1) (by linarith : norm4 s (q p t) ≤ B+1)
      hnorm (by linarith)
  have hsmall := hlow.trans_lt ((lt_div_iff₀ hL).mp hh)
  have hlowSq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (mul_nonneg hk0 hnorm)) hsmall.le 2
  rw [mul_pow, sq_abs, mul_pow] at hlowSq
  have split := (stage4_translation_split s K hs hK (q p t) h).1
  have hd : 0 ≤ norm4 s (schwartzTranslate h (q p t) - q p t) := Real.sqrt_nonneg _
  apply (sq_lt_sq₀ hd hε.le).mp
  nlinarith only [split, hlowSq, htail, sq_pos_of_pos hε]

end KdV
