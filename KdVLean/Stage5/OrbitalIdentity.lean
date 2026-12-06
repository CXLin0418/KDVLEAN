import KdVLean.Stage5.Hamiltonians
import KdVLean.Stage5.Base
import KdVLean.Stage4.MomentTransport

/-! Corrected exact identities for the periodic resolvent moments. -/

noncomputable section
open Finset
namespace KdV.Stage5

/-- Difference between the actual quadratic trace coefficient and the line resolvent term. -/
def quadraticCorrection (κ : ℝ) (hκ : 0 < κ) (q : Profile) : ℝ :=
  (powerTrace κ hκ 0 (toSobolev (-1) q)).re / 2 - spectralI 0 κ q / (2*κ)

/-- Nonlinear series after the finite subtraction at level n. -/
def nonlinearRemainder (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Profile) : ℝ :=
  nonlinearTrace κ hκ (toSobolev (-1) q) -
    ∑ j ∈ Finset.Ico 1 n, (-1 : ℝ)^j * P j q / ((2 : ℝ)^(2*j+3) * κ^(2*j+3))

/-- The periodic orbital subtraction retains the entire quadratic correction. -/
def correctedRemainder (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Profile) : ℝ :=
  nonlinearRemainder κ hκ n q + quadraticCorrection κ hκ q

private theorem quadratic_trace_re (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    (powerTrace κ hκ 0 (toSobolev (-1) q)).re = ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ^ 2 :=
  congrArg Complex.re (sandwich_quadratic_trace κ hκ (toSobolev (-1) q)).1

theorem quadratic_correction_exact : ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile), quadraticCorrection κ hκ q =
    ((Real.cosh (κ/2) / Real.sinh (κ/2) - 1) / (2*κ)) * spectralI 0 κ q +
      ‖q.coeff 0‖^2 / (16*κ^2*Real.sinh (κ/2)^2) := by
  intro κ hκ q
  rw [quadraticCorrection, quadratic_trace_re, sandwich_hs_norm_sq, resolventMass_toSobolev, physicalCoeff_toSobolev]
  have hs : 0 < Real.sinh (κ/2) := Real.sinh_pos_iff.mpr (by linarith)
  unfold quadraticFactor meanFactor
  field_simp
  ring

theorem spectralI_finite_recursion : ∀ (n : ℕ) (κ : ℝ), 0 < κ → ∀ q : Profile,
    spectralI n κ q = (∑ j ∈ range n, (-4*κ^2)^(n-1-j)*momentQ j q) + (-4*κ^2)^n*spectralI 0 κ q := by
  intro n κ hκ q
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : (∑ j ∈ Finset.range n, (-4*κ^2)^(n-j) * momentQ j q) =
        (-4*κ^2) * ∑ j ∈ Finset.range n, (-4*κ^2)^(n-1-j) * momentQ j q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn := Finset.mem_range.mp hj
      rw [show n-j = n-1-j+1 by omega, pow_succ]
      ring
    rw [spectralI_succ n κ hκ q, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hshift, pow_succ (-4*κ^2) n]
    ring

private lemma profile_correction (n : ℕ) (hn : 0 < n) (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    2*κ*(-4*κ^2)^n * (∑ j ∈ Finset.Ico 1 n,
      (-1:ℝ)^j*P j q/((2:ℝ)^(2*j+3)*κ^(2*j+3))) =
      -(∑ j ∈ range n, (-4*κ^2)^(n-1-j)*P j q) := by
  let term := fun j : ℕ => (-4*κ^2)^(n-1-j)*P j q
  have hset : Finset.Ico 1 n = (range n).erase 0 := by ext j; simp; omega
  have hall : (∑ j ∈ Finset.Ico 1 n, term j) = ∑ j ∈ range n, term j := by
    rw [hset]
    have h := sum_erase_add (range n) term (mem_range.mpr hn)
    simpa only [term, P_zero, mul_zero, add_zero] using h
  change _ = -(∑ j ∈ range n, term j)
  rw [← hall, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  change _ = -((-4*κ^2)^(n-1-j)*P j q)
  calc
    _ = (2*κ*(-4*κ^2)^n * ((-1:ℝ)^j / ((2:ℝ)^(2*j+3)*κ^(2*j+3)))) * P j q := by ring
    _ = _ := by rw [stage4_scaled_P_factor (mem_Ico.mp hj).2 κ hκ, neg_mul]

theorem I_exact : ∀ (n : ℕ), 0 < n → ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile),
    toSobolev (-1) q ∈ alphaDomain κ hκ →
    spectralI n κ q = (∑ j ∈ range n, (-4*κ^2)^(n-1-j)*H j q) +
      2*κ*(-4*κ^2)^n*(alpha κ hκ (toSobolev (-1) q) - correctedRemainder κ hκ n q) := by
  intro n hn κ hκ q ha
  let S := ∑ j ∈ Finset.Ico 1 n, (-1:ℝ)^j*P j q/((2:ℝ)^(2*j+3)*κ^(2*j+3))
  have he : 2*κ*(alpha κ hκ (toSobolev (-1) q) - correctedRemainder κ hκ n q) =
      spectralI 0 κ q + 2*κ*S := by
    rw [alpha_quadratic_split κ hκ _ ha, correctedRemainder, nonlinearRemainder,
      quadraticCorrection, quadratic_trace_re]
    dsimp only [S]
    field_simp
    ring
  have hc := profile_correction n hn κ hκ q
  change 2*κ*(-4*κ^2)^n*S = _ at hc
  rw [spectralI_finite_recursion n κ hκ q, show 2*κ*(-4*κ^2)^n = (-4*κ^2)^n*(2*κ) by ring,
    mul_assoc, he]
  simp only [H, mul_add, sum_add_distrib]
  linear_combination -hc

theorem I_orbit_difference : ∀ (n : ℕ), 0 < n → ∀ (κ : ℝ) (hκ : 0 < κ) (I : Set ℝ), Convex ℝ I → 0 ∈ I →
    ∀ q : ℝ → Profile, IsPeriodicSolution q → (∀ t ∈ I, toSobolev (-1) (q t) ∈ alphaDomain κ hκ) →
      ∀ t ∈ I, spectralI n κ (q t) - spectralI n κ (q 0) =
        -2*κ*(-4*κ^2)^n*(correctedRemainder κ hκ n (q t) - correctedRemainder κ hκ n (q 0)) := by
  intro n hn κ hκ I hI h0 q hq ha t ht
  rw [I_exact n hn κ hκ (q t) (ha t ht), I_exact n hn κ hκ (q 0) (ha 0 h0),
    alpha_conserved_on_domain κ hκ I hI h0 q hq ha t ht]
  simp_rw [H_conserved _ q hq t]
  ring

end KdV.Stage5
