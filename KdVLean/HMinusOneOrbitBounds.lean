import KdVLean.AlphaBootstrap
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Stage 2 S2-04: uniform H-minus-one bounds on supplied orbits

The common parameter is `initialKappa M`. The lower HS comparison at an evolved
profile, the global bootstrap, and the initial upper comparison give an explicit
bound depending only on M. Spatial equicontinuity is not an assumption here.
-/

noncomputable section

open Set

namespace KdV

/-- The explicit common orbit radius from Target 4. -/
def orbitBound (M : ℝ) : ℝ := Real.sqrt 8 * initialKappa M * M

/-- Squared norm bound along one supplied global trajectory. -/
theorem solution_norm_sq_le (M : ℝ) {q : ℝ → SchwartzMap ℝ ℝ}
    (hq : IsSchwartzSolution univ q) (hbound : ‖schwartzToHMinusOne (q 0)‖ ≤ M)
    (t : ℝ) :
    ‖schwartzToHMinusOne (q t)‖ ^ 2 ≤ 8 * initialKappa M ^ 2 * M ^ 2 := by
  let κ := initialKappa M
  have hκ : 0 < κ := initialKappa_pos M
  have hsmall := A_hsNorm_sq_lt_of_norm_le M κ hκ le_rfl _ hbound
  have hboot := (global_hsNorm_bound_and_alpha_conserved κ hκ hq
    (hsmall.trans (by norm_num)) t).1
  have hlow := A_hsNorm_sq_lower κ hκ (one_le_initialKappa M) (schwartzToHMinusOne (q t))
  have hupper := A_hsNorm_sq_le_of_norm_le M κ hκ le_rfl _ hbound
  have hestimate := hlow.trans (hboot.trans (mul_le_mul_of_nonneg_left hupper (by norm_num)))
  convert (div_le_iff₀ (show 0 < 4 * κ ^ 3 by positivity)).mp hestimate using 1
  change 8 * κ ^ 2 * M ^ 2 = 2 * (M ^ 2 / κ) * (4 * κ ^ 3)
  field_simp
  ring

/-- The radius has the required square in the project's normalization. -/
theorem orbitBound_sq (M : ℝ) : orbitBound M ^ 2 = 8 * initialKappa M ^ 2 * M ^ 2 := by
  simp only [orbitBound, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]

/-- Nonnegativity includes the zero-radius case. -/
theorem orbitBound_nonneg (M : ℝ) (hM : 0 ≤ M) : 0 ≤ orbitBound M :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg 8) (initialKappa_pos M).le) hM

/-- The explicit norm estimate at every real time. -/
theorem solution_norm_le (M : ℝ) (hM : 0 ≤ M) {q : ℝ → SchwartzMap ℝ ℝ}
    (hq : IsSchwartzSolution univ q) (hbound : ‖schwartzToHMinusOne (q 0)‖ ≤ M)
    (t : ℝ) : ‖schwartzToHMinusOne (q t)‖ ≤ orbitBound M := by
  apply (sq_le_sq₀ (norm_nonneg _) (orbitBound_nonneg M hM)).mp
  simpa only [orbitBound_sq] using solution_norm_sq_le M hq hbound t

/-- The family of profiles reached at all real times from the supplied initial family. -/
def schwartzOrbit (Q : Set (SchwartzMap ℝ ℝ))
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ) : Set (SchwartzMap ℝ ℝ) :=
  {p | ∃ q₀ ∈ Q, ∃ t : ℝ, q q₀ t = p}

/-- The squared estimate is uniform over the entire orbit family. -/
theorem schwartzOrbit_norm_sq_le (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M) :
    ∀ p ∈ schwartzOrbit Q q,
      ‖schwartzToHMinusOne p‖ ^ 2 ≤ 8 * initialKappa M ^ 2 * M ^ 2 := by
  rintro p ⟨q₀, hq₀, t, rfl⟩
  exact solution_norm_sq_le M (hsol q₀ hq₀)
    (by simpa only [hinit q₀ hq₀] using hbound q₀ hq₀) t

/-- One radius works for every initial profile and every real time. -/
theorem schwartzOrbit_norm_le (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M) :
    ∀ p ∈ schwartzOrbit Q q, ‖schwartzToHMinusOne p‖ ≤ orbitBound M :=
  fun p hp => (sq_le_sq₀ (norm_nonneg _) (orbitBound_nonneg M hM)).mp
    ((schwartzOrbit_norm_sq_le Q M q hsol hinit hbound p hp).trans_eq (orbitBound_sq M).symm)

/-- S2-04: the orbit family is bounded in the actual H-minus-one Banach space. -/
theorem isBounded_schwartzOrbit (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M) :
    Bornology.IsBounded (schwartzToHMinusOne '' schwartzOrbit Q q) :=
  isBounded_iff_forall_norm_le.mpr ⟨orbitBound M,
    fun _ ⟨p, hp, hpEq⟩ => hpEq ▸ schwartzOrbit_norm_le Q M hM q hsol hinit hbound p hp⟩

end KdV
