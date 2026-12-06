import KdVLean.AlphaComparison
import KdVLean.SandwichNormComparison
import KdVLean.AlphaConservation
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Stage 2 S2-03: global admissibility from initial smallness

Kappa stays fixed. The supplied global Schwartz solution gives continuity in
H-minus-one. On the connected component of the weaker HS bound, conservation
improves that bound. The improvement persists to the closure, so the component
is both open and closed and is all of the real time axis.
-/

noncomputable section

open Set

namespace KdV

/-- Continuity is a consequence of the supplied H-minus-one time derivative. -/
theorem continuous_solution_hminusOne {q : ℝ → SchwartzMap ℝ ℝ}
    (hq : IsSchwartzSolution univ q) :
    Continuous (fun t => schwartzToHMinusOne (q t)) :=
  continuous_iff_continuousAt.mpr
    (fun t => (SchwartzSolution.hasDerivAt_hminusOne hq (mem_univ t)).continuousAt)

/-- The bootstrapped HS norm is continuous at every real time. -/
theorem continuous_solution_hsNorm (κ : ℝ) (hκ : 0 < κ)
    {q : ℝ → SchwartzMap ℝ ℝ} (hq : IsSchwartzSolution univ q) :
    Continuous (fun t => ‖A κ hκ (schwartzToHMinusOne (q t))‖) :=
  ((A κ hκ).continuous.comp (continuous_solution_hminusOne hq)).norm

/-- S2-03: initial HS smallness implies the improved bound and conservation at all real times. -/
theorem global_hsNorm_bound_and_alpha_conserved (κ : ℝ) (hκ : 0 < κ)
    {q : ℝ → SchwartzMap ℝ ℝ} (hq : IsSchwartzSolution univ q)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 < 1 / 18) :
    ∀ t : ℝ,
      ‖A κ hκ (schwartzToHMinusOne (q t))‖ ^ 2 ≤
          2 * ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 ∧
      2 * ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 < 1 / 9 ∧
      alpha κ hκ (schwartzToHMinusOne (q t)) =
        alpha κ hκ (schwartzToHMinusOne (q 0)) := by
  let r : ℝ → ℝ := fun t => ‖A κ hκ (schwartzToHMinusOne (q t))‖
  have hr : Continuous r := continuous_solution_hsNorm κ hκ hq
  have h0 : r 0 < 1 / 3 := by nlinarith [show r 0 ^ 2 < 1 / 18 from hsmall]
  let E : Set ℝ := {t | r t < 1 / 3}
  let J := connectedComponentIn E 0
  have hJo : IsOpen J := (isOpen_lt hr continuous_const).connectedComponentIn
  have hJc : IsPreconnected J := isPreconnected_connectedComponentIn
  have hJ0 : (0 : ℝ) ∈ J := mem_connectedComponentIn h0
  have hJsmall : ∀ t ∈ J, r t < 1 / 3 := fun _ ht => connectedComponentIn_subset E 0 ht
  have hcons : ∀ t ∈ J, alpha κ hκ (schwartzToHMinusOne (q t)) =
      alpha κ hκ (schwartzToHMinusOne (q 0)) := fun t ht =>
    functional_constant_of_derivative_zero hJo hJc
      (fun s hs => hasDerivAt_alpha_zero_on_domain κ hκ hq (mem_univ s)
        ((hJsmall s hs).trans (by norm_num))) ht hJ0
  have hbound : ∀ t ∈ J, r t ^ 2 ≤ 2 * r 0 ^ 2 := by
    intro t ht
    have hl : r t ^ 2 / 3 ≤ alpha κ hκ (schwartzToHMinusOne (q t)) :=
      (alpha_quadratic_comparison κ hκ _ (hJsmall t ht).le).1
    have hu : alpha κ hκ (schwartzToHMinusOne (q 0)) ≤ 2 * r 0 ^ 2 / 3 :=
      (alpha_quadratic_comparison κ hκ _ h0.le).2
    linarith [hcons t ht]
  have hclosure : closure J ⊆ {t | r t ^ 2 ≤ 2 * r 0 ^ 2} :=
    closure_minimal hbound (isClosed_le (hr.pow 2) continuous_const)
  have hclosureE : closure J ⊆ E := by
    intro t ht
    change r t < 1 / 3
    nlinarith [show r t ^ 2 ≤ 2 * r 0 ^ 2 from hclosure ht,
      show r 0 ^ 2 < 1 / 18 from hsmall]
  have hJclosed : IsClosed J := isClosed_of_closure_subset
    (hJc.closure.subset_connectedComponentIn (subset_closure hJ0) hclosureE)
  have hJuniv : J = univ := (show IsClopen J from ⟨hJclosed, hJo⟩).eq_univ ⟨0, hJ0⟩
  intro t
  have ht : t ∈ J := hJuniv.symm ▸ mem_univ t
  exact ⟨hbound t ht, by linarith, hcons t ht⟩

/-- The global bootstrap stays strictly inside the comparison region. -/
theorem global_solution_hsNorm_lt_third (κ : ℝ) (hκ : 0 < κ)
    {q : ℝ → SchwartzMap ℝ ℝ} (hq : IsSchwartzSolution univ q)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 < 1 / 18) (t : ℝ) :
    ‖A κ hκ (schwartzToHMinusOne (q t))‖ < 1 / 3 := by
  have h := global_hsNorm_bound_and_alpha_conserved κ hκ hq hsmall t
  nlinarith [h.1, h.2.1]

/-- All-time admissibility is a consequence, not a supplied solution hypothesis. -/
theorem global_solution_mem_alphaDomain (κ : ℝ) (hκ : 0 < κ)
    {q : ℝ → SchwartzMap ℝ ℝ} (hq : IsSchwartzSolution univ q)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 < 1 / 18) (t : ℝ) :
    schwartzToHMinusOne (q t) ∈ alphaDomain κ hκ :=
  (global_solution_hsNorm_lt_third κ hκ hq hsmall t).trans (by norm_num)

/-- The actual trace series is absolutely convergent at every real time. -/
theorem global_solution_alphaTraceTerm_norm_summable (κ : ℝ) (hκ : 0 < κ)
    {q : ℝ → SchwartzMap ℝ ℝ} (hq : IsSchwartzSolution univ q)
    (hsmall : ‖A κ hκ (schwartzToHMinusOne (q 0))‖ ^ 2 < 1 / 18) (t : ℝ) :
    Summable (fun n => ‖alphaTraceTerm κ hκ n (schwartzToHMinusOne (q t))‖) :=
  alphaTraceTerm_norm_summable κ hκ _ (global_solution_mem_alphaDomain κ hκ hq hsmall t)

/-- S2-03 family form, with a common initial threshold and separate initial-value data. -/
theorem global_family_hsNorm_and_alpha (Q : Set (SchwartzMap ℝ ℝ)) (M κ : ℝ)
    (hκ : 0 < κ) (hlarge : initialKappa M ≤ κ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToHMinusOne q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ,
      ‖A κ hκ (schwartzToHMinusOne (q q₀ t))‖ ^ 2 ≤
          2 * ‖A κ hκ (schwartzToHMinusOne q₀)‖ ^ 2 ∧
      2 * ‖A κ hκ (schwartzToHMinusOne q₀)‖ ^ 2 < 1 / 45 ∧
      alpha κ hκ (schwartzToHMinusOne (q q₀ t)) =
        alpha κ hκ (schwartzToHMinusOne q₀) := by
  intro q₀ hq₀ t
  have h0lt := A_hsNorm_sq_lt_of_norm_le M κ hκ hlarge _ (hbound q₀ hq₀)
  have h := global_hsNorm_bound_and_alpha_conserved κ hκ (hsol q₀ hq₀)
    (by simpa only [hinit q₀ hq₀] using
      h0lt.trans (by norm_num : (1 : ℝ) / 90 < 1 / 18)) t
  rw [hinit q₀ hq₀] at h
  exact ⟨h.1, by linarith, h.2.2⟩

end KdV
