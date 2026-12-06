import KdVLean.NegativeSobolevFundamentals
import KdVLean.AlphaBootstrap
import KdVLean.AlphaEquicontinuity

/-! S3-02: initial Sobolev bounds give one all-time spectral threshold. -/

noncomputable section

open Set

namespace KdV

/-- The Stage 2 bootstrap applies to an initial `H^s` bound for every `s ≥ -1`.
Neither conservation nor evolved admissibility is an input. -/
theorem sobolev_family_hsNorm_and_alpha (s : ℝ) (hs : -1 ≤ s)
    (Q : Set (SchwartzMap ℝ ℝ)) (M κ : ℝ) (hκ : 0 < κ)
    (hlarge : initialKappa M ≤ κ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ,
      ‖A κ hκ (schwartzToHMinusOne (q q₀ t))‖ ^ 2 ≤
          2 * ‖A κ hκ (schwartzToHMinusOne q₀)‖ ^ 2 ∧
      2 * ‖A κ hκ (schwartzToHMinusOne q₀)‖ ^ 2 < 1 / 45 ∧
      alpha κ hκ (schwartzToHMinusOne (q q₀ t)) =
        alpha κ hκ (schwartzToHMinusOne q₀) :=
  global_family_hsNorm_and_alpha Q M κ hκ hlarge q hsol hinit
    (fun q₀ hq₀ => (norm_hminusOne_le_sobolev s hs q₀).trans (hbound q₀ hq₀))

/-- Multiplying the HS transport bound by the positive spectral parameter. -/
theorem spectralEnergy_le_two_of_hsNorm (κ : ℝ) (hκ : 0 < κ)
    (p q : SchwartzMap ℝ ℝ)
    (h : ‖A κ hκ (schwartzToHMinusOne p)‖ ^ 2 ≤
      2 * ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2) :
    spectralEnergy κ p ≤ 2 * spectralEnergy κ q := by
  rw [spectralEnergy_eq_mul_hsNorm_sq κ hκ p, spectralEnergy_eq_mul_hsNorm_sq κ hκ q]
  nlinarith only [mul_le_mul_of_nonneg_left h hκ.le]

/-- S3-02: one initial norm threshold controls spectral energy at every real time.
Positivity of the parameter follows from the threshold. -/
theorem sobolev_family_spectralEnergy_le (s : ℝ) (hs : -1 ≤ s)
    (Q : Set (SchwartzMap ℝ ℝ)) (M κ : ℝ) (hlarge : initialKappa M ≤ κ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ, spectralEnergy κ (q q₀ t) ≤ 2 * spectralEnergy κ q₀ :=
  fun q₀ hq₀ t => spectralEnergy_le_two_of_hsNorm κ
    ((initialKappa_pos M).trans_le hlarge) _ _
    ((sobolev_family_hsNorm_and_alpha s hs Q M κ
      ((initialKappa_pos M).trans_le hlarge) hlarge q hsol hinit hbound q₀ hq₀ t).1)

end KdV
