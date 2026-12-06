import KdVLean.Stage4.HamiltonianConservation
import KdVLean.HigherSobolevBaseBounds

/-! Exact profile and orbital identities for the rational Fourier moments. -/
noncomputable section
open MeasureTheory Set Finset
namespace KdV
open Stage4

/-- The coefficient of P_j in the scaled finite nonlinear subtraction, on j<n. -/
theorem stage4_scaled_P_factor {n j : ℕ} (hj : j < n) (κ : ℝ) (hκ : 0 < κ) :
    2*κ*(-4*κ^2)^n * ((-1:ℝ)^j / ((2:ℝ)^(2*j+3)*κ^(2*j+3))) =
      -(-4*κ^2)^(n-1-j) := by
  have hsplit : (-4*κ^2)^n = (-4*κ^2)^(n-1-j) * (-4*κ^2) * (-4*κ^2)^j := by
    rw [← pow_succ, ← pow_add, show n-1-j+1+j=n by omega]
  have hsign : (-4*κ^2)^j * (-1:ℝ)^j = (2*κ)^(2*j) := by
    rw [← mul_pow, show -4*κ^2*(-1)=(2*κ)^2 by ring, ← pow_mul]
  rw [← mul_pow, pow_add, hsplit, ← mul_div_assoc]
  apply (div_eq_iff (by positivity)).2
  calc
    _ = (-4*κ^2)^(n-1-j) * ((2*κ)*(-4*κ^2)) * ((-4*κ^2)^j*(-1)^j) := by ring
    _ = _ := by rw [hsign]; ring

private lemma profile_correction (n : ℕ) (hn : 0 < n) (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    2*κ*(-4*κ^2)^n * (∑ j ∈ Finset.Ico 1 n,
      (-1:ℝ)^j*P j q/((2:ℝ)^(2*j+3)*κ^(2*j+3))) =
      -(∑ j ∈ range n, (-4*κ^2)^(n-1-j)*P j q) := by
  let term := fun j : ℕ => (-4*κ^2)^(n-1-j)*P j q
  have hset : Finset.Ico 1 n = (range n).erase 0 := by ext j; simp; omega
  have hall : (∑ j ∈ Finset.Ico 1 n, term j) = ∑ j ∈ range n, term j := by
    rw [hset]
    have h := sum_erase_add (range n) term (mem_range.mpr hn)
    simpa only [term, stage4_P_zero, mul_zero, add_zero] using h
  change _ = -(∑ j ∈ range n, term j)
  rw [← hall, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  change _ = -((-4*κ^2)^(n-1-j)*P j q)
  calc
    _ = (2*κ*(-4*κ^2)^n * ((-1:ℝ)^j / ((2:ℝ)^(2*j+3)*κ^(2*j+3)))) * P j q := by ring
    _ = _ := by rw [stage4_scaled_P_factor (mem_Ico.mp hj).2 κ hκ, neg_mul]

/-- The exact profile identity before taking an orbital difference. -/
theorem stage4_exact_I_profile (n : ℕ) (hn : 0 < n) (κ : ℝ) (hκ : 0 < κ)
    (q : Profile) (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    I n κ q = (∑ j ∈ range n, (-4*κ^2)^(n-1-j)*H j q) +
      2*κ*(-4*κ^2)^n * (alpha κ hκ (schwartzToHMinusOne q) - mathcalN κ hκ n q) := by
  rw [(stage4_quadratic_finite n κ hκ q).2 ha]
  simp only [H, mul_add, sum_add_distrib, mathcalN, sub_sub_eq_add_sub]
  have hc := profile_correction n hn κ hκ q
  linarith only [hc]

/-- At the mass-based cutoff the α and Hamiltonian terms cancel exactly between two time slices. -/
theorem stage4_exact_I_difference :
  ∀ (n : ℕ), 2 ≤ n → ∀ u : ℝ → Profile, IsSchwartzSolution univ u →
    ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar (norm4 0 (u 0)) ≤ κ → ∀ t : ℝ,
      I n κ (u t) - I n κ (u 0) =
        -2*κ*(-4*κ^2)^n * (mathcalN κ hκ n (u t) - mathcalN κ hκ n (u 0)) := by
  intro n hn u hu κ hκ hk t
  rw [stage4_norm4_zero] at hk
  have h := stage4_singleton_alpha_conservation u hu κ hκ hk
  have ht := h t
  rw [stage4_exact_I_profile n (by omega) κ hκ (u t) ht.1,
    stage4_exact_I_profile n (by omega) κ hκ (u 0) (h 0).1, ht.2]
  simp_rw [stage4_H_conserved _ u hu t]
  ring

end KdV
