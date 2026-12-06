import KdVLean.PoissonKdV

/-!
# Vanishing mass and Hamiltonian brackets

The mass calculation uses the source flux `1/2 (q')² - q³`. The Hamiltonian
self-bracket uses Schwartz integration by parts on its proved gradient. All
profiles and products here are actual real Schwartz functions.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace KdV

/-- The Schwartz flux appearing in the source mass-bracket calculation. -/
def massFlux (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  (1 / 2 : ℝ) • schwartz_mul (schwartz_deriv q) (schwartz_deriv q) -
    schwartz_mul (schwartz_mul q q) q

/-- The flux derivative is minus the Hamiltonian gradient paired with the spatial derivative. -/
theorem massFlux_deriv (q : 𝓢(ℝ, ℝ)) :
    schwartz_deriv (massFlux q) = -schwartz_mul (hamiltonianGradient q) (schwartz_deriv q) := by
  simp only [massFlux, map_sub, map_smul, schwartz_deriv_mul]
  ext x
  change (1 / 2 : ℝ) * ((schwartz_deriv (schwartz_deriv q)) x * (schwartz_deriv q) x +
      (schwartz_deriv q) x * (schwartz_deriv (schwartz_deriv q)) x) -
    (((schwartz_deriv q) x * q x + q x * (schwartz_deriv q) x) * q x +
      (q x * q x) * (schwartz_deriv q) x) =
    (-((-((schwartz_deriv (schwartz_deriv q)) x) + 3 * (q x * q x)) *
      (schwartz_deriv q) x))
  ring

/-- The flux is exactly the displayed source polynomial. -/
@[simp]
theorem massFlux_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    massFlux q x = (1 / 2 : ℝ) * (deriv (q : ℝ → ℝ) x) ^ 2 - q x ^ 3 := by
  simp [massFlux, pow_succ]

/-- The actual mass bracket vanishes by the source total-derivative calculation. -/
theorem mass_poisson_kdv_eq_zero (q : 𝓢(ℝ, ℝ)) :
    poissonKdV schwartzToHOne mass q = 0 := by
  rw [poissonKdV, mass_fderiv_schwartz]
  change (∫ x : ℝ, q x * deriv (hamiltonianGradient q : ℝ → ℝ) x) = 0
  rw [schwartz_integral_mul_deriv_antisymm, ← integral_neg]
  change (∫ x : ℝ, (-schwartz_mul (hamiltonianGradient q) (schwartz_deriv q)) x) = 0
  rw [← massFlux_deriv]
  exact integral_deriv_eq_zero (massFlux q)

/-- The Hamiltonian self-bracket vanishes by Schwartz integration by parts. -/
theorem hamiltonian_poisson_self_eq_zero (q : 𝓢(ℝ, ℝ)) :
    poissonKdV schwartzToHOne hamiltonian q = 0 := by
  rw [poissonKdV, (hamiltonian_hasFDerivAt (schwartzToHOne q)).fderiv,
    hamiltonianDifferential_schwartz]
  exact schwartz_integral_mul_deriv_self_eq_zero (hamiltonianGradient q)

end KdV
