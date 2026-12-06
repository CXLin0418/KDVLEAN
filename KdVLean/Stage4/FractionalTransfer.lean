import KdVLean.Stage4.OrbitalComparison
import KdVLean.Stage4.IntegratedDetectors

/-! Integrating the completed orbital moment comparison on a common half-line. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- Spectral transfer for noninteger orders above one, with a common comparison constant. -/
theorem stage4_fractional_transfer :
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : ℝ, (n:ℝ)-1 < s → s < n →
    ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 s p ≤ M) →
      ∀ B₀ : ℝ, 0 ≤ B₀ → (∀ p ∈ S, norm4 0 p ≤ B₀) →
      ∀ K : ℝ, kappaStar B₀ ≤ K → ∀ p ∈ S, ∀ t : ℝ,
        let a := s - n
        let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
        c/(5:ℝ)^s * tail4 s K (q p t) ≤
          (∫ κ : ℝ in Ioi K, κ^(1+2*a)*I n κ p) + D*K^(-2*((n:ℝ)-s))/(2*((n:ℝ)-s)) := by
  intro n hn M hM
  obtain ⟨D, hD, cmp⟩ := stage4_uniform_I_comparison n hn M hM
  refine ⟨D, hD, ?_⟩
  intro s hlow hhigh S q hs hi hm B₀ hB₀ hmass K hcut p hp t
  dsimp only
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hcut
  have hK := zero_lt_one.trans_le hK1
  have hns : ((n-1:ℕ):ℝ) ≤ s := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact hlow.le
  have hcmp := cmp S q hs hi (fun b hb => (stage4_norm4_mono hns b).trans (hm b hb))
    B₀ hB₀ hmass
  let a : ℝ := 1+2*(s-n)
  have he : a-2 < -1 := by dsimp [a]; linarith
  have hint (f : Profile) : IntegrableOn (fun κ : ℝ => κ^a * I n κ f) (Ioi K) :=
    (stage4_I_multiplier_integral n (s-n) K (by linarith) hK f).1
  have herr := (integrableOn_Ioi_rpow_of_lt he hK).const_mul D
  have mono : (∫ κ : ℝ in Ioi K, κ^a*I n κ (q p t)) ≤
      ∫ κ : ℝ in Ioi K, κ^a*I n κ p + D*κ^(a-2) := by
    apply setIntegral_mono_on (hint _) ((hint p).add herr) measurableSet_Ioi
    intro κ hk
    have hκ := hK.trans hk
    have hsingle := hcmp κ (hcut.trans hk.le) p hp t
    have hl : I n κ (q p t) ≤ I n κ p + D/κ^2 := by
      linarith only [le_abs_self (I n κ (q p t)-I n κ p), hsingle]
    calc
      _ ≤ κ^a*(I n κ p+D/κ^2) := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hκ.le _)
      _ = _ := by
        change κ^a * (I n κ p+D/κ^2) = κ^a * I n κ p + D*κ^(a-2)
        rw [Real.rpow_sub hκ, Real.rpow_two]
        ring
  rw [integral_add (hint p) herr, integral_const_mul, integral_Ioi_rpow_of_lt he hK] at mono
  have alg : a-2+1 = -(2*((n:ℝ)-s)) := by dsimp [a]; ring
  rw [alg, div_neg] at mono
  have det := (stage4_integrated_detectors n (by omega) s hlow hhigh K hK1 (q p t)).1
  refine det.trans (mono.trans_eq ?_)
  congr 1
  rw [show -2*((n:ℝ)-s) = -(2*((n:ℝ)-s)) by ring]
  ring

end KdV
