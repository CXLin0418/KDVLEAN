import KdVLean.SchwartzFundamentals

/-!
# Schwartz calculus for the KdV direction

F02 uses real Schwartz profiles, explicit spatial derivatives, and real Lebesgue
integrals. Integrability is established from the bundled Schwartz operations.
The KdV direction here is a concrete profile, not an assumed Hamiltonian identity.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace KdV

/-- The continuous real-linear spatial derivative on Schwartz profiles. -/
def schwartz_deriv : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  SchwartzMap.derivCLM ℝ ℝ

@[simp]
theorem schwartz_deriv_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartz_deriv q x = deriv (q : ℝ → ℝ) x := rfl

/-- Pointwise multiplication preserves real Schwartz profiles. -/
def schwartz_mul : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)

@[simp]
theorem schwartz_mul_apply (q h : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartz_mul q h x = q x * h x := rfl

/-- Explicit integrability of a spatial derivative. -/
theorem schwartz_deriv_integrable (q : 𝓢(ℝ, ℝ)) :
    Integrable (deriv (q : ℝ → ℝ)) volume :=
  (schwartz_deriv q).integrable

/-- Explicit integrability of a product of real Schwartz profiles. -/
theorem schwartz_mul_integrable (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ => q x * h x) volume :=
  (schwartz_mul q h).integrable

/-- Both integrands in the original integration-by-parts pair are integrable. -/
theorem schwartz_mul_deriv_integrable (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ => q x * deriv (h : ℝ → ℝ) x) volume :=
  (schwartz_mul q (schwartz_deriv h)).integrable

/-- In particular the real Schwartz profile belongs to L¹, L² and L∞. -/
theorem schwartz_memLp (q : 𝓢(ℝ, ℝ)) (p : ℝ≥0∞) : MemLp q p volume :=
  q.memLp p volume

/-- A finite Schwartz-seminorm bound for every Lp norm, including p = 1 and 2. -/
theorem schwartz_Lp_bound (p : ℝ≥0∞) :
    ∃ k C, 0 ≤ C ∧ ∀ q : 𝓢(ℝ, ℝ), ‖q.toLp p volume‖ ≤
      C * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℝ ℝ ℝ) q :=
  SchwartzMap.norm_toLp_le_seminorm ℝ ℝ p volume

/-- The essential supremum is bounded by the zeroth Schwartz seminorm. -/
theorem schwartz_LInfinity_bound (q : 𝓢(ℝ, ℝ)) :
    ‖q.toLp ⊤ volume‖ ≤ SchwartzMap.seminorm ℝ 0 0 q :=
  SchwartzMap.norm_toLp_top_le

/-- A pointwise bound, before passing to an almost-everywhere equivalence class. -/
theorem schwartz_norm_bound (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ‖q x‖ ≤ SchwartzMap.seminorm ℝ 0 0 q :=
  SchwartzMap.norm_le_seminorm ℝ q x

/-- The integral of the spatial derivative of a real Schwartz profile is zero. -/
theorem integral_deriv_eq_zero (q : 𝓢(ℝ, ℝ)) :
    (∫ x : ℝ, deriv (q : ℝ → ℝ) x) = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable q.hasDerivAt
    (SchwartzMap.derivCLM ℝ ℝ q).integrable q.integrable

/-- The spatial product rule as an identity of actual Schwartz profiles. -/
theorem schwartz_deriv_mul (q h : 𝓢(ℝ, ℝ)) :
    schwartz_deriv (schwartz_mul q h) =
      schwartz_mul (schwartz_deriv q) h + schwartz_mul q (schwartz_deriv h) := by
  ext x
  exact ((q.hasDerivAt x).mul (h.hasDerivAt x)).deriv

/-- The nonlinear KdV direction, bundled as a real Schwartz profile. -/
def schwartzNonlinearKdV (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  (6 : ℝ) • schwartz_mul q (schwartz_deriv q)

@[simp]
theorem schwartzNonlinearKdV_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzNonlinearKdV q x = 6 * q x * deriv (q : ℝ → ℝ) x := by
  simp [schwartzNonlinearKdV, mul_assoc]

/-- The full spatial KdV direction; no time evolution is asserted here. -/
def schwartzKdVVelocity (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  -schwartz_deriv (schwartz_deriv (schwartz_deriv q)) + schwartzNonlinearKdV q

@[simp]
theorem schwartzKdVVelocity_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzKdVVelocity q x =
      -deriv (deriv (deriv (q : ℝ → ℝ))) x + 6 * q x * deriv (q : ℝ → ℝ) x := by
  exact congrArg (-deriv (deriv (deriv (q : ℝ → ℝ))) x + ·)
    (schwartzNonlinearKdV_apply q x)

/-- Absolute integrability of the nonlinear direction as an explicit function. -/
theorem schwartzNonlinearKdV_integrable (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ => 6 * q x * deriv (q : ℝ → ℝ) x) volume := by
  exact (schwartzNonlinearKdV q).integrable.congr
    (Filter.Eventually.of_forall (schwartzNonlinearKdV_apply q))

/-- Absolute integrability of the full explicit spatial KdV direction. -/
theorem schwartzKdVVelocity_integrable (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ => -deriv (deriv (deriv (q : ℝ → ℝ))) x +
      6 * q x * deriv (q : ℝ → ℝ) x) volume := by
  exact (schwartzKdVVelocity q).integrable.congr
    (Filter.Eventually.of_forall (schwartzKdVVelocity_apply q))

end KdV
