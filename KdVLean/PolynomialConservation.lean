import KdVLean.PolynomialBrackets
import KdVLean.SchwartzSolution
import KdVLean.FunctionalConservation

/-!
# Mass and Hamiltonian conservation along a supplied Schwartz KdV solution

The actual H¹ functionals use the genuine Fréchet chain rule, the supplied
compatible time derivative, and the proved polynomial bracket cancellations.
No flow existence, alpha construction, or global admissibility is asserted.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

variable {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)}

/-- The actual mass is conserved along the supplied Schwartz KdV trajectory. -/
theorem mass_conserved (hq : IsSchwartzSolution I q) {t : ℝ} (ht : t ∈ I) :
    mass (schwartzToHOne (q t)) = mass (schwartzToHOne (q 0)) := by
  exact conserved_of_differential_vanishes hq.isOpen hq.isPreconnected
    (q := fun s : ℝ => schwartzToHOne (q s))
    (qdot := fun s : ℝ => schwartzToHOne (schwartzKdVVelocity (q s)))
    (DF := massDifferential)
    (fun s hs => SchwartzSolution.hasDerivAt_hOne hq hs)
    (fun s _ => mass_hasFDerivAt (schwartzToHOne (q s)))
    (fun s _ => (poisson_kdv_eq_differential
      (mass_hasFDerivAt (schwartzToHOne (q s)))).symm.trans (mass_poisson_kdv_eq_zero (q s)))
    ht hq.zero_mem

/-- The actual KdV Hamiltonian is conserved along the supplied Schwartz trajectory. -/
theorem hamiltonian_conserved (hq : IsSchwartzSolution I q) {t : ℝ} (ht : t ∈ I) :
    hamiltonian (schwartzToHOne (q t)) = hamiltonian (schwartzToHOne (q 0)) := by
  exact conserved_of_differential_vanishes hq.isOpen hq.isPreconnected
    (q := fun s : ℝ => schwartzToHOne (q s))
    (qdot := fun s : ℝ => schwartzToHOne (schwartzKdVVelocity (q s)))
    (DF := hamiltonianDifferential)
    (fun s hs => SchwartzSolution.hasDerivAt_hOne hq hs)
    (fun s _ => hamiltonian_hasFDerivAt (schwartzToHOne (q s)))
    (fun s _ => (poisson_kdv_eq_differential
      (hamiltonian_hasFDerivAt (schwartzToHOne (q s)))).symm.trans
      (hamiltonian_poisson_self_eq_zero (q s)))
    ht hq.zero_mem

end KdV
