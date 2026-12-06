import KdVLean.Stage4.FractionalTransfer
import KdVLean.Stage4.UniformTailCutoffs

/-! Higher noninteger spectral tails at independent initial and orbital cutoffs. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KdV
open Stage4

/-- Transfer of uniform higher fractional Fourier-tail decay with the exact initial split. -/
theorem stage4_fractional_orbit_tails :
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : ℝ, (n:ℝ)-1 < s → s < n →
    let a := s-n
    let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
    ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 s p ≤ M) →
      (∀ B₀ : ℝ, 0 ≤ B₀ → (∀ p ∈ S, norm4 0 p ≤ B₀) →
        ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, kappaStar B₀ ≤ K → ∀ p ∈ S, ∀ t : ℝ,
          c/(5:ℝ)^s*tail4 s K (q p t) ≤
            ((R^(2*n)*B₀^2/8+D/2)/((n:ℝ)-s))*K^(-2*((n:ℝ)-s)) +
              negativeSobolevUpper a*tail4 s R p) ∧
      (smallTails s S → smallTails s (schwartzOrbit S q)) := by
  intro n hn M hM
  obtain ⟨D,hD,transfer⟩ := stage4_fractional_transfer n hn M hM
  refine ⟨D,hD,?_⟩
  intro s hl hh
  dsimp only
  let a : ℝ := s-n
  let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let C := negativeSobolevUpper a
  intro S q hsol hi hm
  have hns : 0 < (n:ℝ)-s := sub_pos.mpr hh
  have hpow : 0 < 2*((n:ℝ)-s) := by positivity
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ s := by linarith
  have est (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (hmass : ∀ p ∈ S, norm4 0 p ≤ B₀)
      (R : ℝ) (hR : 1 ≤ R) (K : ℝ) (hK : kappaStar B₀ ≤ K) (p : Profile) (hp : p ∈ S) (t : ℝ) :
      c/(5:ℝ)^s*tail4 s K (q p t) ≤ ((R^(2*n)*B₀^2/8+D/2)/((n:ℝ)-s))*K^(-2*((n:ℝ)-s)) +
        C*tail4 s R p := by
    have tr := transfer s hl hh S q hsol hi hm B₀ hB₀ hmass K hK p hp t
    have split := (stage4_integrated_detectors n (by omega) s hl hh K
      ((le_max_left _ _).trans hK) p).2.2 R (zero_le_one.trans hR)
    have hsq : (∫ x : ℝ, p x^2) ≤ B₀^2 := by
      rw [← schwartz_real_norm_toL2_sq, ← stage4_norm4_zero]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmass p hp) 2
    have hKpos : 0 < K := zero_lt_one.trans_le ((le_max_left _ _ : 1 ≤ kappaStar B₀).trans hK)
    have nonneg : 0 ≤ R^(2*n)/(8*((n:ℝ)-s))*K^(-2*((n:ℝ)-s)) := by positivity
    have hu := split.trans (add_le_add (mul_le_mul_of_nonneg_left hsq nonneg) le_rfl)
    calc
      _ ≤ _ := tr.trans (add_le_add hu (le_refl _))
      _ = _ := by dsimp [C,a]; field_simp; ring
  refine ⟨est, ?_⟩
  intro initial
  obtain ⟨hc,hC,_⟩ := stage4_fractional_detect n (by omega) s hl hh
  have hc' : 0 < c/(5:ℝ)^s := div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hmass (p : Profile) (hp : p ∈ S) : norm4 0 p ≤ M :=
    (stage4_norm4_mono hs p).trans (hm p hp)
  let err (R K : ℝ) := ((R^(2*n)*M^2/8+D/2)/((n:ℝ)-s))*K^(-2*((n:ℝ)-s))
  refine stage4_smallTails_of_split s _ C (kappaStar M) hc' hC (le_max_left _ _) S q err ?_ ?_ initial
  · intro R _
    simpa only [err, neg_mul, mul_zero] using
      (tendsto_rpow_neg_atTop hpow).const_mul ((R^(2*n)*M^2/8+D/2)/((n:ℝ)-s))
  · exact est M hM hmass

end KdV
