import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.BigOperators.Intervals

/-! Uniqueness and finite regrouping of the inverse powers in the Stage 4 expansions. -/

open Filter Finset
open scoped Topology

namespace KdV

private theorem tendsto_scaled_coefficient (b : ℝ) {p q : ℕ} (hpq : p < q) :
    Tendsto (fun κ : ℝ => κ ^ p * (b / κ ^ q)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc, mul_zero] using
    (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hpq).const_mul b

/-- Uniqueness of the coefficients at orders κ⁻³, κ⁻⁵, … in a finite asymptotic sum. -/
theorem stage4_coefficient_unique :
  ∀ (m : ℕ) (a : ℕ → ℝ) (C K : ℝ), 0 ≤ C → 1 ≤ K →
    (∀ κ : ℝ, K ≤ κ →
      |∑ i ∈ range (m + 1), a i / κ ^ (2 * i + 3)| ≤ C / κ ^ (2 * m + 5)) →
    ∀ j : ℕ, j ≤ m → a j = 0 := by
  intro m a C K _hC hK h j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have term (i : ℕ) : Tendsto (fun κ : ℝ => κ ^ (2*j+3) * (a i / κ ^ (2*i+3)))
        atTop (𝓝 (if i = j then a j else 0)) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij.ne, ih i hij (hij.le.trans hj)]
      · simp only
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
        simp [← mul_div_assoc, hκ.ne']
      · simpa [hij.ne'] using
          (tendsto_scaled_coefficient (a i) (p := 2*j+3) (q := 2*i+3) (by omega))
    have hsum : Tendsto
        (fun κ : ℝ => ∑ i ∈ range (m + 1), κ ^ (2*j+3) * (a i / κ ^ (2*i+3)))
        atTop (𝓝 (a j)) := by
      simpa [Finset.mem_range, Nat.lt_succ_of_le hj] using
        (tendsto_finsetSum (range (m+1)) (fun i _ => term i))
    have htail := tendsto_scaled_coefficient C (p := 2*j+3) (q := 2*m+5) (by omega)
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto hsum.abs htail
    filter_upwards [eventually_ge_atTop K] with κ hκ
    have hkpos : 0 ≤ κ := le_trans (by linarith : 0 ≤ K) hκ
    simpa only [← Finset.mul_sum, abs_mul, abs_of_nonneg (pow_nonneg hkpos _)] using
      (mul_le_mul_of_nonneg_left (h κ hκ) (pow_nonneg hkpos (2*j+3)))

/-- Change from trace degree and Taylor index (ℓ,r) to inverse-power index and degree (j,ℓ). -/
theorem stage4_regroup_coefficients :
  ∀ (m : ℕ) (f : ℕ → ℕ → ℝ),
    (∑ ℓ ∈ Icc 3 (m + 2), ∑ r ∈ range (m + 3 - ℓ), f ℓ r) =
      ∑ j ∈ Icc 1 m, ∑ ℓ ∈ Icc 3 (j + 2), f ℓ (j + 2 - ℓ) := by
  intro m f
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' (fun x => ⟨x.1 + x.2 - 2, x.1⟩) (fun x => ⟨x.2, x.1 + 2 - x.2⟩)
  · rintro ⟨ℓ, r⟩ h
    simp only [mem_sigma, mem_Icc, mem_range] at h ⊢
    omega
  · rintro ⟨j, ℓ⟩ h
    simp only [mem_sigma, mem_Icc, mem_range] at h ⊢
    omega
  · rintro ⟨ℓ, r⟩ h
    simp only [mem_sigma, mem_Icc, mem_range] at h
    dsimp only
    congr 1
    omega
  · rintro ⟨j, ℓ⟩ h
    simp only [mem_sigma, mem_Icc] at h
    dsimp only
    congr 1
    omega
  · rintro ⟨ℓ, r⟩ h
    simp only [mem_sigma, mem_Icc, mem_range] at h
    dsimp only
    congr 1
    omega

end KdV
