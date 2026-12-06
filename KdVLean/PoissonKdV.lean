import KdVLean.MassHamiltonian

/-!
# The KdV bracket as a genuine differential

The vector field is the spatial derivative of the proved Schwartz Hamiltonian
gradient. Its equality with the concrete KdV velocity is proved below. The
bracket expression uses the chosen real ambient inclusion; identification with
a specified differential requires `HasFDerivAt`. An integral representation
also requires explicit integrability for the Schwartz pairings.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace KdV

/-- The Hamiltonian vector field, as the actual spatial derivative of its gradient. -/
def kdvVectorField (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) := schwartz_deriv (hamiltonianGradient q)

/-- Differentiating the Hamiltonian gradient gives the concrete KdV velocity. -/
theorem kdvVectorField_eq_schwartzKdVVelocity (q : 𝓢(ℝ, ℝ)) :
    kdvVectorField q = schwartzKdVVelocity q := by
  rw [kdvVectorField, hamiltonianGradient, map_add, map_neg, map_smul, schwartz_deriv_mul]
  ext x
  change -(schwartz_deriv (schwartz_deriv (schwartz_deriv q))) x +
    3 * ((schwartz_deriv q) x * q x + q x * (schwartz_deriv q) x) =
    -(schwartz_deriv (schwartz_deriv (schwartz_deriv q))) x +
      6 * (q x * (schwartz_deriv q) x)
  ring

/-- The Hamiltonian vector field has exactly the source's explicit spatial formula. -/
@[simp]
theorem kdvVectorField_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    kdvVectorField q x =
      -deriv (deriv (deriv (q : ℝ → ℝ))) x + 6 * q x * deriv (q : ℝ → ℝ) x := by
  simp [kdvVectorField_eq_schwartzKdVVelocity]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fréchet expression for the KdV bracket in a chosen real ambient space.
Identification with a supplied differential requires `HasFDerivAt` below. -/
def poissonKdV (ι : 𝓢(ℝ, ℝ) →L[ℝ] E) (F : E → ℝ) (q : 𝓢(ℝ, ℝ)) : ℝ :=
  fderiv ℝ F (ι q) (ι (kdvVectorField q))

variable {ι : 𝓢(ℝ, ℝ) →L[ℝ] E} {F : E → ℝ} {q : 𝓢(ℝ, ℝ)} {DF : E →L[ℝ] ℝ}

/-- A genuine differential evaluates on the concrete KdV direction to give its bracket. -/
theorem poisson_kdv_eq_differential (hF : HasFDerivAt F DF (ι q)) :
    poissonKdV ι F q = DF (ι (schwartzKdVVelocity q)) := by
  rw [poissonKdV, hF.fderiv, kdvVectorField_eq_schwartzKdVVelocity]

/-- An integrable variational representative gives the source integral bracket.
No pointwise representative is required when only the differential is used. -/
theorem poisson_kdv_integrable_and_eq_integral (hF : HasFDerivAt F DF (ι q))
    {g : ℝ → ℝ}
    (hrep : ∀ h : 𝓢(ℝ, ℝ), Integrable (fun x : ℝ => g x * h x) volume ∧
      DF (ι h) = ∫ x : ℝ, g x * h x) :
    Integrable (fun x : ℝ => g x * deriv (hamiltonianGradient q : ℝ → ℝ) x) volume ∧
      poissonKdV ι F q = ∫ x : ℝ, g x * deriv (hamiltonianGradient q : ℝ → ℝ) x := by
  refine ⟨(hrep (kdvVectorField q)).1, ?_⟩
  rw [poissonKdV, hF.fderiv]
  exact (hrep (kdvVectorField q)).2

end KdV
