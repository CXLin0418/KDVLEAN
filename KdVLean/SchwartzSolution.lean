import KdVLean.SobolevReal
import KdVLean.SchwartzCalculus

/-!
# A supplied Schwartz KdV trajectory

F04 makes the admitted time regularity explicit. A supplied real Schwartz curve
has a common Schwartz time-derivative witness in H⁻¹ and H¹, and that witness
satisfies the pointwise KdV equation. The lemmas identify both Banach-space
derivatives with the concrete spatial velocity constructed in F02.

This interface does not construct a flow or assert an equivalence with a
Schwartz-topology notion of differentiability. No conservation law is assumed.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- A supplied trajectory on a connected open interval containing zero, with the
time regularity required by the two source Banach-space chain rules. -/
structure IsSchwartzSolution (I : Set ℝ) (q : ℝ → 𝓢(ℝ, ℝ)) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  zero_mem : (0 : ℝ) ∈ I
  time_derivative : ∀ t ∈ I, ∃ qdot : 𝓢(ℝ, ℝ),
    HasDerivAt (fun s : ℝ => schwartzToHMinusOne (q s))
      (schwartzToHMinusOne qdot) t ∧
    HasDerivAt (fun s : ℝ => schwartzToHOne (q s))
      (schwartzToHOne qdot) t ∧
    ∀ x : ℝ, qdot x = -deriv (deriv (deriv (q t : ℝ → ℝ))) x +
      6 * q t x * deriv (q t : ℝ → ℝ) x

namespace SchwartzSolution

variable {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)}

/-- The common supplied time derivative is the actual spatial KdV velocity. -/
theorem hasDerivAt_pair (hq : IsSchwartzSolution I q) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ => schwartzToHMinusOne (q s))
      (schwartzToHMinusOne (schwartzKdVVelocity (q t))) t ∧
    HasDerivAt (fun s : ℝ => schwartzToHOne (q s))
      (schwartzToHOne (schwartzKdVVelocity (q t))) t := by
  obtain ⟨qdot, hminus, hone, hpde⟩ := hq.time_derivative t ht
  have hvelocity : qdot = schwartzKdVVelocity (q t) :=
    SchwartzMap.ext (fun x => (hpde x).trans (schwartzKdVVelocity_apply (q t) x).symm)
  simpa [hvelocity] using And.intro hminus hone

/-- The supplied KdV trajectory has the required H⁻¹ derivative. -/
theorem hasDerivAt_hminusOne (hq : IsSchwartzSolution I q) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ => schwartzToHMinusOne (q s))
      (schwartzToHMinusOne (schwartzKdVVelocity (q t))) t :=
  (hasDerivAt_pair hq ht).1

/-- The supplied KdV trajectory has the required H¹ derivative. -/
theorem hasDerivAt_hOne (hq : IsSchwartzSolution I q) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ => schwartzToHOne (q s))
      (schwartzToHOne (schwartzKdVVelocity (q t))) t :=
  (hasDerivAt_pair hq ht).2

end SchwartzSolution

end KdV
