import KdVLean.Stage4.AlphaValueExpansion
import KdVLean.Stage4.CoefficientComparison

/-! Conservation of the trace-series coefficients under the Section 1 time assumptions. -/
noncomputable section
open MeasureTheory Set Finset
namespace KdV
open Stage4

/-- A single mass cutoff works for every time of the supplied global solution. -/
theorem stage4_singleton_alpha_conservation (u : ℝ → Profile)
    (hu : IsSchwartzSolution univ u) (κ : ℝ) (hκ : 0 < κ)
    (hk : kappaStar ‖(u 0).toLp 2 (volume : Measure ℝ)‖ ≤ κ) (t : ℝ) :
    schwartzToHMinusOne (u t) ∈ alphaDomain κ hκ ∧
      alpha κ hκ (schwartzToHMinusOne (u t)) = alpha κ hκ (schwartzToHMinusOne (u 0)) := by
  have h := stage4_mass_admissibility ‖(u 0).toLp 2 (volume : Measure ℝ)‖
    (norm_nonneg _) κ hκ hk ({u 0} : Set Profile) (fun _ => u)
    (fun _ _ => hu) (fun p hp => (mem_singleton_iff.mp hp).symm)
    (fun p hp => by rw [mem_singleton_iff.mp hp])
    (u 0) (mem_singleton _) t
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- The harmless value at nonpositive κ makes a scalar function on ℝ for coefficient comparison. -/
private def alphaValue (p : Profile) (κ : ℝ) : ℝ :=
  if hκ : 0 < κ then alpha κ hκ (schwartzToHMinusOne p) else 0

/-- All Hamiltonian coefficients are conserved using only the two time derivatives in Section 1. -/
theorem stage4_H_conserved :
  ∀ (m : ℕ) (u : ℝ → Profile), IsSchwartzSolution univ u → ∀ t : ℝ, H m (u t) = H m (u 0) := by
  intro m u hu t
  obtain ⟨K₁,C,hK₁,hC,h₁⟩ := stage4_alpha_value_expansion m (u t)
  obtain ⟨K₂,D,hK₂,hD,h₂⟩ := stage4_alpha_value_expansion m (u 0)
  let L := kappaStar ‖(u 0).toLp 2 (volume : Measure ℝ)‖
  apply stage4_scaled_coefficients_agree m (fun j => H j (u t)) (fun j => H j (u 0))
    (alphaValue (u t)) (alphaValue (u 0)) K₁ K₂ L C D hK₁ hK₂ hC hD _ _ _ m le_rfl
  · intro κ hk
    have hκ : 0 < κ := zero_lt_one.trans_le (hK₁.trans hk)
    simpa only [alphaValue, dite_eq_left hκ] using (h₁ κ hκ hk).2
  · intro κ hk
    have hκ : 0 < κ := zero_lt_one.trans_le (hK₂.trans hk)
    simpa only [alphaValue, dite_eq_left hκ] using (h₂ κ hκ hk).2
  · intro κ hk
    have hL : 1 ≤ L := le_max_left _ _
    have hκ : 0 < κ := zero_lt_one.trans_le (hL.trans hk)
    simpa only [alphaValue, dite_eq_left hκ] using (stage4_singleton_alpha_conservation u hu κ hκ hk t).2

end KdV
