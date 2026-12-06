import KdVLean.CycleIntegrability
import KdVLean.SchwartzCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# First integration by parts for the Green-kernel product

The two kernel cusps are a finite exceptional set. Continuity, integrability,
and the two Schwartz boundary limits justify the fundamental theorem of calculus
without a classical derivative at either cusp, including coincident cusps.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap Topology

namespace KdV

/-- A continuous function with an integrable derivative off a countable set and zero
limits at both infinities has derivative integral zero. -/
theorem integral_eq_zero_of_hasDerivAt_off_countable (f f' : ℝ → ℝ)
    {s : Set ℝ} (hs : s.Countable) (hc : Continuous f)
    (hd : ∀ x ∉ s, HasDerivAt f (f' x) x) (hi : Integrable f')
    (hm : Tendsto f atBot (𝓝 0)) (hp : Tendsto f atTop (𝓝 0)) :
    (∫ x, f' x) = 0 := by
  have he : ∀ t : ℝ, (∫ x in -t..t, f' x) = f t - f (-t) :=
    fun t => integral_eq_of_hasDerivAt_off_countable f f' hs hc.continuousOn
      (fun x hx => hd x hx.2) hi.intervalIntegrable
  have ht : Tendsto (fun t : ℝ => ∫ x in -t..t, f' x) atTop (𝓝 (∫ x, f' x)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  simpa using tendsto_nhds_unique (ht.congr' (Eventually.of_forall he))
    (hp.sub (hm.comp tendsto_neg_atTop_atBot))

/-- Two Green factors, each optionally differentiated, are integrable against a Schwartz profile. -/
theorem schwartz_two_cycleEdges_integrable (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (d e : Bool) :
    Integrable (fun x : ℝ => q x * cycleEdge κ d (a - x) * cycleEdge κ e (x - b)) := by
  exact (q.integrable.mul_bdd
    ((measurable_cycleEdge κ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun x => norm_cycleEdge_le κ hκ d (a - x)))).mul_bdd
    ((measurable_cycleEdge κ e).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall (fun x => norm_cycleEdge_le κ hκ e (x - b)))

/-- Schwartz decay dominates both bounded edge factors along either end of the real line. -/
theorem tendsto_schwartz_two_cycleEdges (q : 𝓢(ℝ, ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (a b : ℝ) (d e : Bool) {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun x : ℝ => q x * cycleEdge κ d (a - x) * cycleEdge κ e (x - b)) l (𝓝 0) := by
  exact ((q.tendsto_cocompact.mono_left hl).zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨_, fun x => norm_cycleEdge_le κ hκ d (a - x)⟩)).zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨_, fun x => norm_cycleEdge_le κ hκ e (x - b)⟩)

/-- Away from its cusp, the actual kernel has its totalized spatial derivative. -/
theorem hasDerivAt_freeKernel_of_ne (κ x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (freeKernel κ) (deriv (freeKernel κ) x) x := by
  rcases hx.lt_or_gt with hn | hp
  · exact (hasDerivAt_freeKernel_neg κ x hn).differentiableAt.hasDerivAt
  · exact (hasDerivAt_freeKernel_pos κ x hp).differentiableAt.hasDerivAt

/-- The ordinary product rule is used only off the two cusps. -/
theorem hasDerivAt_schwartz_freeKernel_product (q : 𝓢(ℝ, ℝ)) (κ a b x : ℝ)
    (ha : x ≠ a) (hb : x ≠ b) :
    HasDerivAt (fun y : ℝ => q y * freeKernel κ (a - y) * freeKernel κ (y - b))
      (deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b) -
        q x * deriv (freeKernel κ) (a - x) * freeKernel κ (x - b) +
        q x * freeKernel κ (a - x) * deriv (freeKernel κ) (x - b)) x := by
  have hga := (hasDerivAt_freeKernel_of_ne κ (a - x) (sub_ne_zero.mpr ha.symm)).comp x
    ((hasDerivAt_id x).const_sub a)
  have hgb := (hasDerivAt_freeKernel_of_ne κ (x - b) (sub_ne_zero.mpr hb)).comp x
    ((hasDerivAt_id x).sub_const b)
  convert ((q.hasDerivAt x).mul hga).mul hgb using 1
  · rfl
  · simp [Function.comp_def, Pi.mul_apply, sub_eq_add_neg, add_mul, mul_assoc]

/-- The first total derivative integrates to zero, including coincident cusp locations. -/
theorem integral_schwartz_freeKernel_product_derivative_eq_zero (q : 𝓢(ℝ, ℝ))
    (κ : ℝ) (hκ : 0 < κ) (a b : ℝ) :
    (∫ x, deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b) -
      q x * deriv (freeKernel κ) (a - x) * freeKernel κ (x - b) +
      q x * freeKernel κ (a - x) * deriv (freeKernel κ) (x - b)) = 0 := by
  refine integral_eq_zero_of_hasDerivAt_off_countable
    (fun x : ℝ => q x * freeKernel κ (a - x) * freeKernel κ (x - b)) _
    (s := {a, b}) (by simp) ?_ ?_ ?_ ?_ ?_
  · exact (q.continuous.mul
      ((continuous_freeKernel κ).comp (continuous_const.sub continuous_id))).mul
      ((continuous_freeKernel κ).comp (continuous_id.sub continuous_const))
  · intro x hx
    have hx' : x ≠ a ∧ x ≠ b := by simpa using hx
    exact hasDerivAt_schwartz_freeKernel_product q κ a b x hx'.1 hx'.2
  · simpa [cycleEdge, Pi.sub_def, Pi.add_def] using
      ((schwartz_two_cycleEdges_integrable (schwartz_deriv q) κ hκ a b false false).sub
        (schwartz_two_cycleEdges_integrable q κ hκ a b true false)).add
        (schwartz_two_cycleEdges_integrable q κ hκ a b false true)
  · exact tendsto_schwartz_two_cycleEdges q κ hκ a b false false atBot_le_cocompact
  · exact tendsto_schwartz_two_cycleEdges q κ hκ a b false false atTop_le_cocompact

/-- The exact squared-profile identity used at the distinguished cycle vertex. -/
theorem integral_square_freeKernel_product_derivative_eq_zero (q : 𝓢(ℝ, ℝ))
    (κ : ℝ) (hκ : 0 < κ) (a b : ℝ) :
    (∫ x, 2 * q x * deriv (q : ℝ → ℝ) x * freeKernel κ (a - x) * freeKernel κ (x - b) -
      q x ^ 2 * deriv (freeKernel κ) (a - x) * freeKernel κ (x - b) +
      q x ^ 2 * freeKernel κ (a - x) * deriv (freeKernel κ) (x - b)) = 0 := by
  have hd (x : ℝ) : deriv (schwartz_mul q q : ℝ → ℝ) x = 2 * q x * deriv (q : ℝ → ℝ) x := by
    simpa [two_mul, add_mul, mul_add, mul_comm, mul_left_comm] using
      congrArg (fun r : 𝓢(ℝ, ℝ) => r x) (schwartz_deriv_mul q q)
  simpa [hd, pow_two] using
    integral_schwartz_freeKernel_product_derivative_eq_zero (schwartz_mul q q) κ hκ a b

end KdV
