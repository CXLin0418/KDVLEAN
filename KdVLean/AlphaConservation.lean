import KdVLean.AlphaBracket
import KdVLean.SchwartzSolution
import KdVLean.FunctionalConservation

/-!
# Alpha's time derivative, KdV Poisson bracket, and constancy

Kappa is fixed. The supplied real Schwartz solution has the approved compatible
Banach-space time derivative and stays in the actual HS-smallness domain.
No flow construction or global admissibility is asserted.

Reading guide: `KdVLean/...` paths below are relative to `formalization/`;
`Mathlib/...` paths are relative to `formalization/.lake/packages/mathlib/`.
Search by file path and declaration name to avoid line references becoming outdated after edits.

Common notation and definitions:
* `𝓢(ℝ, ℝ)` is the space of real-valued Schwartz functions; `SchwartzMap` and its notation are in
  `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean`.
* `HasDerivAt f v t` states that f has a derivative at t equal to v; its definition is in
  `Mathlib/Analysis/Calculus/Deriv/Basic.lean`.
* `hκ`, `hq`, `ht`, `hadm`, and `hzero` name local hypotheses in their respective theorems;
  their meanings are given by the propositions after the colons, not by separate function definitions.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- C05: along the supplied solution, alpha's time derivative is its KdV Poisson bracket.
Only admissibility at the time under consideration is needed for this identity. -/
theorem hasDerivAt_alpha_along_solution (κ : ℝ) (hκ : 0 < κ)
    {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)}
    -- [Definition] IsSchwartzSolution: a Prop structure in KdVLean/SchwartzSolution.lean.
    -- hq assumes that I and q satisfy all its conditions; q t is the spatial profile at time t.
    (hq : IsSchwartzSolution I q)
    {t : ℝ} (ht : t ∈ I)
    -- [Definition] schwartzToHMinusOne: KdVLean/SobolevReal.lean, the Schwartz → H⁻¹ embedding.
    -- [Definition] alphaDomain: KdVLean/AlphaDefinition.lean, the set where the actual HS norm is < 1.
    (hadm : schwartzToHMinusOne (q t) ∈ alphaDomain κ hκ) :
    -- [Definition] alpha: KdVLean/AlphaDefinition.lean, the direct trace series.
    -- [Definition] poissonKdV: KdVLean/PoissonKdV.lean, the differential applied to the KdV direction.
    HasDerivAt (fun s : ℝ => alpha κ hκ (schwartzToHMinusOne (q s)))
      (poissonKdV schwartzToHMinusOne (alpha κ hκ) (q t)) t := by
  -- [Theorem] hasDerivAt_functional_along_curve: KdVLean/FunctionalConservation.lean, the chain rule.
  -- [Mathlib theorem] HasDerivAt.congr_deriv: Mathlib/Analysis/Calculus/Deriv/Basic.lean;
  -- rewrites the derivative value using an equality, preserving the proof of derivative existence.
  exact (hasDerivAt_functional_along_curve
    -- [Theorem] SchwartzSolution.hasDerivAt_hminusOne: KdVLean/SchwartzSolution.lean;
    -- uses hq and ht to identify q's H⁻¹ time derivative with the actual KdV direction.
    (SchwartzSolution.hasDerivAt_hminusOne hq ht)
    -- [Theorem] alpha_hasFDerivAt: KdVLean/AlphaCalculus.lean; hadm ensures α is differentiable here.
    (alpha_hasFDerivAt κ hκ (schwartzToHMinusOne (q t)) hadm)).congr_deriv
      -- [Theorem] poisson_kdv_eq_differential: KdVLean/PoissonKdV.lean.
      -- Reuses α's differentiability above; the final .symm reverses the bracket/differential equality.
      (poisson_kdv_eq_differential
        (alpha_hasFDerivAt κ hκ (schwartzToHMinusOne (q t)) hadm)).symm

-- So accordingly alpha differentiable along sol by swarthz functional properties--

-- General structure:
-- Prove that alpha has a time derivative along the supplied curve q,
-- and identify the value of that derivative.

-- alpha takes three explicit arguments:
--   κ  : a real parameter;
--   hκ : a proof that κ > 0;
--   a profile in H⁻¹.
--
-- Therefore, alpha κ hκ is a function H⁻¹ → ℝ.
-- Its remaining input is one profile, not the entire solution curve.

-- HasDerivAt takes three explicit arguments:
--   1. the function to differentiate;
--   2. the claimed derivative value;
--   3. the point at which the derivative is taken.

-- First argument:
--   fun s : ℝ => alpha κ hκ (schwartzToHMinusOne (q s))
--
-- This is the real-valued function of time obtained by:
--   taking q at time s,
--   viewing that profile as an element of H⁻¹,
--   and evaluating alpha at that element.

-- Second argument:
--   poissonKdV schwartzToHMinusOne (alpha κ hκ) (q t)
--
-- This expression is a real number.
-- poissonKdV receives:
--   the Schwartz-to-H⁻¹ inclusion,
--   the functional alpha κ hκ,
--   and the spatial profile q t.
--
-- By definition, it evaluates the real Fréchet derivative of alpha
-- at the embedded profile q t, on the embedded KdV vector field.

-- Third argument:
--   t
--
-- Thus, the conclusion says that the function in the first argument
-- has a derivative at t equal to the real number in the second argument.

-- Proof:
-- 1. SchwartzSolution.hasDerivAt_hminusOne hq ht supplies the
--    H⁻¹ time derivative of the curve, equal to its KdV velocity.
--
-- 2. alpha_hasFDerivAt ... hadm supplies the genuine Fréchet
--    derivative of alpha at the current embedded profile.
--
-- 3. hasDerivAt_functional_along_curve applies the chain rule:
--    the time derivative is alpha's differential applied to that velocity.
--
-- 4. poisson_kdv_eq_differential identifies this value with poissonKdV.
--    .symm reverses that equality, and .congr_deriv rewrites the
--    derivative value to match the stated conclusion.

/-- C05 stopping implication: a zero KdV bracket gives an existing, zero time derivative. -/
theorem hasDerivAt_alpha_zero_of_poisson_eq_zero (κ : ℝ) (hκ : 0 < κ)
    -- [Definition] IsSchwartzSolution: KdVLean/SchwartzSolution.lean; hq remains a local solution hypothesis.
    {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)} (hq : IsSchwartzSolution I q)
    {t : ℝ} (ht : t ∈ I)
    (hadm : schwartzToHMinusOne (q t) ∈ alphaDomain κ hκ)
    -- [Local hypothesis] The caller supplies hzero in this conditional lemma; see poissonKdV in KdVLean/PoissonKdV.lean.
    (hzero : poissonKdV schwartzToHMinusOne (alpha κ hκ) (q t) = 0) :
    HasDerivAt (fun s : ℝ => alpha κ hκ (schwartzToHMinusOne (q s))) 0 t := by
  -- [Theorem in this file] hasDerivAt_alpha_along_solution: the preceding theorem.
  -- .congr_deriv has the source noted above; hzero rewrites the established time derivative value to 0.
  exact (hasDerivAt_alpha_along_solution κ hκ hq ht hadm).congr_deriv hzero

/-- C05: C04 discharges the bracket hypothesis, giving alpha's zero time derivative. -/
theorem hasDerivAt_alpha_zero_on_domain (κ : ℝ) (hκ : 0 < κ)
    -- [Definition] IsSchwartzSolution: KdVLean/SchwartzSolution.lean; it does not require a zero bracket.
    {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)} (hq : IsSchwartzSolution I q)
    {t : ℝ} (ht : t ∈ I)
    (hadm : schwartzToHMinusOne (q t) ∈ alphaDomain κ hκ) :
    HasDerivAt (fun s : ℝ => alpha κ hκ (schwartzToHMinusOne (q s))) 0 t := by
  -- [Theorem in this file] hasDerivAt_alpha_zero_of_poisson_eq_zero: the conditional lemma above.
  exact hasDerivAt_alpha_zero_of_poisson_eq_zero κ hκ hq ht hadm
    -- [Theorem] alpha_poisson_kdv_eq_zero: KdVLean/AlphaBracket.lean, the concrete C04 conclusion.
    -- This proved result supplies hzero, so the current theorem needs no separate zero-bracket hypothesis.
    (alpha_poisson_kdv_eq_zero κ hκ (q t) hadm)

/-- C05 corollary: zero time derivative throughout the connected interval gives constancy. -/
theorem alpha_conserved_on_domain (κ : ℝ) (hκ : 0 < κ)
    -- [Definition] IsSchwartzSolution: KdVLean/SchwartzSolution.lean.
    {I : Set ℝ} {q : ℝ → 𝓢(ℝ, ℝ)} (hq : IsSchwartzSolution I q)
    -- [Local hypothesis] hadm requires domain membership throughout the time interval; see alphaDomain in KdVLean/AlphaDefinition.lean.
    (hadm : ∀ t ∈ I, schwartzToHMinusOne (q t) ∈ alphaDomain κ hκ)
    {t : ℝ} (ht : t ∈ I) :
    alpha κ hκ (schwartzToHMinusOne (q t)) =
      alpha κ hκ (schwartzToHMinusOne (q 0)) := by
  -- [Theorem] functional_constant_of_derivative_zero: KdVLean/FunctionalConservation.lean.
  -- hq.isOpen, hq.isPreconnected, and hq.zero_mem are field proofs extracted from hq;
  -- these fields are defined in IsSchwartzSolution in KdVLean/SchwartzSolution.lean.
  exact functional_constant_of_derivative_zero hq.isOpen hq.isPreconnected
    -- [Theorem in this file] hasDerivAt_alpha_zero_on_domain: the preceding theorem, giving a zero derivative at each time.
    -- hs is a local proof of s ∈ I; hadm s hs supplies the convergence-domain condition at that time.
    (fun s hs => hasDerivAt_alpha_zero_on_domain κ hκ hq hs (hadm s hs)) ht hq.zero_mem

end KdV
