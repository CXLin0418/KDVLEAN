import KdVLean.Stage4.OrbitalComparison
import KdVLean.HigherSobolevBaseTails
import KdVLean.Stage4.UniformTailCutoffs

/-! Integer endpoint tails detected directly by a fixed resolvent parameter. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KdV
open Stage4

/-- At a fixed integer endpoint, split the initial frequencies independently of K. -/
theorem stage4_integer_orbit_tails :
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 ((n-1:ℕ):ℝ) p ≤ M) →
      (∀ B₀ : ℝ, 0 ≤ B₀ → (∀ p ∈ S, norm4 0 p ≤ B₀) →
        ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, kappaStar B₀ ≤ K → ∀ p ∈ S, ∀ t : ℝ,
          tail4 ((n-1:ℕ):ℝ) K (q p t)/(5:ℝ)^n ≤
            R^(2*n)*B₀^2/(4*K^2) + tail4 ((n-1:ℕ):ℝ) R p + D/K^2) ∧
      (smallTails ((n-1:ℕ):ℝ) S → smallTails ((n-1:ℕ):ℝ) (schwartzOrbit S q)) := by
  intro n hn M hM
  obtain ⟨D,hD,cmp⟩ := stage4_uniform_I_comparison n hn M hM
  refine ⟨D,hD,?_⟩
  intro S q hsol hi hm
  let s : ℝ := ((n-1:ℕ):ℝ)
  have h5 : 0 < (5:ℝ)^n := by positivity
  have est (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (hmass : ∀ p ∈ S, norm4 0 p ≤ B₀)
      (R : ℝ) (hR : 1 ≤ R) (K : ℝ) (hK : kappaStar B₀ ≤ K) (p : Profile) (hp : p ∈ S) (t : ℝ) :
      tail4 s K (q p t)/(5:ℝ)^n ≤ R^(2*n)*B₀^2/(4*K^2) + tail4 s R p + D/K^2 := by
    have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
    have det (f : Profile) := stage4_integer_integrated_detect n (by omega) K hK1 f
    have ht : tail4 s K (q p t)/(5:ℝ)^n ≤ I n K (q p t) :=
      (div_le_iff₀ h5).mpr (by simpa only [mul_comm] using (det (q p t)).1)
    have hsq : (∫ x : ℝ, p x^2) ≤ B₀^2 := by
      rw [← schwartz_real_norm_toL2_sq, ← stage4_norm4_zero]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmass p hp) 2
    have hu := (det p).2 R (zero_le_one.trans hR) B₀ hsq
    have hd := cmp S q hsol hi hm B₀ hB₀ hmass K hK p hp t
    have hdiff : I n K (q p t) ≤ I n K p + D/K^2 := by
      linarith only [le_abs_self (I n K (q p t)-I n K p), hd]
    calc
      _ ≤ _ := ht.trans hdiff
      _ ≤ _ := (add_le_add (hu.trans_eq (by ring)) (le_refl (D/K^2)))
  refine ⟨est, ?_⟩
  intro initial
  have hmass (p : Profile) (hp : p ∈ S) : norm4 0 p ≤ M :=
    (stage4_norm4_mono (show 0 ≤ s by dsimp [s]; positivity) p).trans (hm p hp)
  let err (R K : ℝ) := (R^(2*n)*M^2/4+D)*(K⁻¹)^2
  refine stage4_smallTails_of_split s ((5:ℝ)^n)⁻¹ 1 (kappaStar M) (inv_pos.mpr h5)
    zero_lt_one (le_max_left _ _) S q err ?_ ?_ initial
  · intro R _
    simpa only [err, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (R^(2*n)*M^2/4+D)
  · intro R hR K hK p hp t
    have h := est M hM hmass R hR K hK p hp t
    dsimp [err]
    calc
      _ = tail4 s K (q p t)/(5:ℝ)^n := by ring
      _ ≤ _ := h
      _ = _ := by
        have hKpos := zero_lt_one.trans_le ((le_max_left _ _ : 1 ≤ kappaStar M).trans hK)
        field_simp
        ring

end KdV
