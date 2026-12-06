import KdVLean.Stage4.UniformProfileRemainder
import KdVLean.Stage4.MomentTransport
import KdVLean.HigherSobolevOrbitBounds

/-! Uniform orbital comparison of the manuscript's spectral moments. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

theorem stage4_E_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ E n B := by
  unfold E
  refine add_nonneg (Finset.sum_nonneg fun ℓ _ => ?_) (by positivity)
  exact div_nonneg (mul_nonneg (mul_nonneg (stage4_shiftConstant_nonneg _ _)
    (stage4_moment_nonneg _ _)) (pow_nonneg hB _)) (by positivity)

theorem stage4_kappaStar_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kappaStar a ≤ kappaStar b := by
  unfold kappaStar
  exact max_le_max le_rfl (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))

/-- The constant precedes the family, the mass radius, the spectral parameter and time. -/
theorem stage4_uniform_I_comparison :
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 0 ≤ M → ∃ c : ℝ, 0 ≤ c ∧
    ∀ (S : Set Profile) (q : Family),
      (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
      (∀ q₀ ∈ S, norm4 ((n-1:ℕ):ℝ) q₀ ≤ M) →
      ∀ B₀ : ℝ, 0 ≤ B₀ → (∀ q₀ ∈ S, norm4 0 q₀ ≤ B₀) →
        ∀ κ : ℝ, kappaStar B₀ ≤ κ → ∀ q₀ ∈ S, ∀ t : ℝ,
          |I n κ (q q₀ t) - I n κ q₀| ≤ c / κ^2 := by
  intro n hn M hM
  let B := integerRadius M (n-1)
  have radius := stage4_integer_orbit_bound (n-1) M hM
  have hB : 0 ≤ B := radius.1
  have hE := stage4_E_nonneg n hB
  refine ⟨2^(2*n+2) * E n B, by positivity, ?_⟩
  intro S q hs hi hm B₀ hB₀ hmass κ hk p hp t
  have hk1 : 1 ≤ κ := (le_max_left _ _).trans hk
  have hκ := zero_lt_one.trans_le hk1
  have ball := radius.2 S q hs hi hm p hp
  have small := stage4_mass_admissibility B₀ hB₀ κ hκ hk S q hs hi (fun a ha => by
    simpa only [stage4_norm4_zero] using hmass a ha) p hp
  have rem (u : ℝ) := stage4_profile_remainder n hn B hB κ hκ hk1 (q p u) (ball u) (small u).2.1
  have hk0 : kappaStar (norm4 0 (q p 0)) ≤ κ := by
    rw [hi p hp]
    exact (stage4_kappaStar_mono (Real.sqrt_nonneg _) (hmass p hp)).trans hk
  have transport := stage4_exact_I_difference n hn (q p) (hs p hp) κ hκ hk0 t
  rw [hi p hp] at transport
  rw [transport, abs_mul]
  have prefactor : |-2 * κ * (-4 * κ^2)^n| = 2*κ*(4*κ^2)^n := by
    simp [abs_mul, abs_of_pos hκ, abs_pow]
  rw [prefactor]
  calc
    _ ≤ 2*κ*(4*κ^2)^n * (E n B/κ^(2*n+3) + E n B/κ^(2*n+3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 := rem 0
      rw [hi p hp] at h0
      exact (abs_sub _ _).trans (add_le_add (rem t) h0)
    _ = 2^(2*n+2)*E n B/κ^2 := by
      rw [pow_add κ (2*n) 3, pow_mul κ 2 n, pow_add (2:ℝ) (2*n) 2,
        pow_mul (2:ℝ) 2 n, mul_pow]
      norm_num
      field_simp
      ring
end KdV
