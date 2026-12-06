import KdVLean.ScalarKernelIBP
import KdVLean.CycleDerivativeContribution

/-!
# Adjacent-degree kernel recurrence

The scalar threefold integration by parts is inserted only off the null
neighbor diagonal. The two profile-derivative endpoints and the differentiated
kernel endpoints are evaluated separately, giving the source coefficient six.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace KdV

/-- Absolute integrability survives integration over one finite real coordinate. -/
theorem integrable_fin_insertNth_integral_real (n : ℕ) (i : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun v : Fin n → ℝ => ∫ a : ℝ, f (i.insertNth a v)) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using hm.integrable_comp_of_integrable hf
  exact hi.integral_prod_right

/-- The last-coordinate scalar integral of the actual mixed source cycle. -/
def cycleSliceIntegral (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) (v : Fin (n + 1) → ℝ) : ℝ :=
  ∫ a : ℝ, mixedCycleKernel κ q h n (Fin.snoc v a)

/-- The slice integral is absolutely integrable in all the remaining vertices. -/
theorem integrable_cycleSliceIntegral (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) : Integrable (cycleSliceIntegral κ q h n) := by
  change Integrable (fun v : Fin (n + 1) → ℝ => ∫ a : ℝ, mixedCycleKernel κ q h n (Fin.snoc v a))
  simpa using
    integrable_fin_insertNth_integral_real (n + 1) (Fin.last (n + 1))
      (mixedCycleKernel κ q h n) (integrable_mixedCycleKernel κ hκ q h n)

/-- The actual operator trace is the outer integral of its scalar slice. -/
theorem T_eq_integral_cycleSliceIntegral (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) h = ∫ v, cycleSliceIntegral κ q h n v := by
  rw [T_eq_cycle_integral κ hκ]
  simpa [cycleSliceIntegral] using
    integral_fin_insertNth_real_inner (n + 1) (Fin.last (n + 1)) (mixedCycleKernel κ q h n)
      (integrable_mixedCycleKernel κ hκ q h n)

/-- The scalar slice has exactly the two Green factors used by the source integration by parts. -/
theorem cycleSliceIntegral_eq (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) (v : Fin (n + 1) → ℝ) :
    cycleSliceIntegral κ q h n v = cycleLastWeight κ q n v *
      ∫ a : ℝ, h a * freeKernel κ (v (Fin.last n) - a) * freeKernel κ (a - v 0) := by
  simp [cycleSliceIntegral, mixedCycleKernel_snoc, integral_const_mul,
    mul_assoc, mul_comm, mul_left_comm]

/-- Closing the remaining path with one Green factor gives the smaller homogeneous cycle. -/
theorem cycleLastWeight_mul_freeKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 2) → ℝ) :
    cycleLastWeight κ q (n + 1) v * freeKernel κ (v (Fin.last (n + 1)) - v 0) =
      cycleKernel κ (fun _ => q) v := by
  simp [cycleLastWeight, cycleKernel, Finset.prod_mul_distrib, Fin.prod_univ_castSucc,
    mul_assoc, mul_comm, mul_left_comm]

/-- Closing the path with a differentiated factor gives precisely the local J integrand. -/
theorem cycleLastWeight_mul_deriv_freeKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 2) → ℝ) :
    cycleLastWeight κ q (n + 1) v * deriv (freeKernel κ) (v (Fin.last (n + 1)) - v 0) =
      closingDerivativeCycle κ q n v := by
  simp [cycleLastWeight, closingDerivativeCycle_eq, mul_assoc, mul_comm]

/-- An extra Schwartz factor at any homogeneous cycle vertex remains absolutely integrable. -/
theorem integrable_cycleKernel_mul_profile (κ : ℝ) (hκ : 0 < κ)
    (q r : 𝓢(ℝ, ℝ)) (n : ℕ) (i : Fin (n + 2)) :
    Integrable (fun x : Fin (n + 2) → ℝ => cycleKernel κ (fun _ => q) x * r (x i)) := by
  simpa [differentiatedCycleKernel, cycleEdge, cycleKernel] using
    cycle_integrable_mul_profile κ hκ (fun _ : Fin (n + 2) => false) (fun _ => q) r i

/-- Multiplying the last q by r gives the exact mixed profile q*r at that vertex. -/
theorem cycleKernel_mul_last (κ : ℝ) (q r : 𝓢(ℝ, ℝ)) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    cycleKernel κ (fun _ => q) x * r (x (Fin.last (n + 1))) =
      mixedCycleKernel κ q (schwartz_mul q r) n x := by
  simp [mixedCycleKernel_eq, cycleKernel, Finset.prod_mul_distrib,
    Fin.prod_univ_castSucc, mul_assoc]

/-- The extra last profile integrates to the actual mixed trace. -/
theorem integral_cycleKernel_mul_last (κ : ℝ) (hκ : 0 < κ)
    (q r : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ, cycleKernel κ (fun _ => q) x * r (x (Fin.last (n + 1)))) =
      T κ hκ q (n + 2) (schwartz_mul q r) := by
  simp [cycleKernel_mul_last, T_eq_cycle_integral κ hκ]

/-- Cyclic relabeling moves the extra first profile to the last vertex in the mixed trace. -/
theorem integral_cycleKernel_mul_first (κ : ℝ) (hκ : 0 < κ)
    (q r : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ, cycleKernel κ (fun _ => q) x * r (x 0)) =
      T κ hκ q (n + 2) (schwartz_mul q r) := by
  have hr := cycle_relabel
    (fun x : Fin (n + 2) → ℝ => cycleKernel κ (fun _ => q) x * r (x (Fin.last (n + 1))))
    (finRotate (n + 2))
  simpa only [cycleKernel_rotate κ (fun _ => q), finRotate_last,
    integral_cycleKernel_mul_last κ hκ] using hr

/-- The two q-prime endpoint terms contribute twice the actual smaller mixed trace. -/
theorem cycle_profile_deriv_contribution (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ, cycleKernel κ (fun _ => q) x *
      ((schwartz_deriv q) (x (Fin.last (n + 1))) + (schwartz_deriv q) (x 0))) =
      2 * T κ hκ q (n + 2) (schwartz_mul q (schwartz_deriv q)) := by
  simpa only [mul_add, integral_cycleKernel_mul_last κ hκ,
    integral_cycleKernel_mul_first κ hκ, two_mul] using
    integral_add (integrable_cycleKernel_mul_profile κ hκ q (schwartz_deriv q) n (Fin.last (n + 1)))
      (integrable_cycleKernel_mul_profile κ hκ q (schwartz_deriv q) n 0)

/-- K05 inserted at a remaining cycle with distinct neighbors, before the outer integral. -/
theorem cycleSliceIntegral_airy_eq (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 2) → ℝ) (hv : v (Fin.last (n + 1)) ≠ v 0) :
    cycleSliceIntegral κ q (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) (n + 1) v =
      -4 * κ ^ 2 * cycleSliceIntegral κ q (schwartz_deriv q) (n + 1) v +
      cycleKernel κ (fun _ => q) v *
        ((schwartz_deriv q) (v (Fin.last (n + 1))) + (schwartz_deriv q) (v 0)) +
      2 * closingDerivativeCycle κ q n v * (q (v 0) - q (v (Fin.last (n + 1)))) := by
  have hs := congrArg (fun t : ℝ => cycleLastWeight κ q (n + 1) v * t)
    (freeKernel_two_cusp_ibp q κ hκ (v (Fin.last (n + 1))) (v 0) hv)
  have hd (r : 𝓢(ℝ, ℝ)) : (schwartz_deriv r : ℝ → ℝ) = deriv (r : ℝ → ℝ) :=
    funext (schwartz_deriv_apply r)
  simpa [cycleSliceIntegral_eq, hd, ← cycleLastWeight_mul_freeKernel κ q n v,
    ← cycleLastWeight_mul_deriv_freeKernel κ q n v, mul_add, mul_assoc, mul_comm, mul_left_comm] using hs

/-- Real scalar multiplication of the final Schwartz profile scales the actual higher-degree trace. -/
theorem T_smul_add_two (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) (c : ℝ) :
    T κ hκ q (n + 2) (c • h) = c * T κ hκ q (n + 2) h := by
  simp [T_eq_cycle_integral κ hκ, mixedCycleKernel_eq, integral_const_mul,
    mul_assoc, mul_comm]

/-- K09: the source adjacent-degree kernel recurrence, without a smallness hypothesis. -/
theorem T_airy_recurrence (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 3) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) =
      T κ hκ q (n + 2) (schwartzNonlinearKdV q) -
        4 * κ ^ 2 * T κ hκ q (n + 3) (schwartz_deriv q) := by
  have he : T κ hκ q (n + 3) (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) =
      ∫ v : Fin (n + 2) → ℝ,
        -4 * κ ^ 2 * cycleSliceIntegral κ q (schwartz_deriv q) (n + 1) v +
        cycleKernel κ (fun _ => q) v *
          ((schwartz_deriv q) (v (Fin.last (n + 1))) + (schwartz_deriv q) (v 0)) +
        2 * closingDerivativeCycle κ q n v * (q (v 0) - q (v (Fin.last (n + 1)))) := by
    rw [T_eq_integral_cycleSliceIntegral κ hκ q _ (n + 1)]
    apply integral_congr_ae
    filter_upwards [cycle_diagonal_ae_ne n] with v hv
    exact cycleSliceIntegral_airy_eq κ hκ q n v hv
  have ht := (integrable_cycleSliceIntegral κ hκ q (schwartz_deriv q) (n + 1)).const_mul (-4 * κ ^ 2)
  have hp : Integrable (fun v : Fin (n + 2) → ℝ => cycleKernel κ (fun _ => q) v *
      ((schwartz_deriv q) (v (Fin.last (n + 1))) + (schwartz_deriv q) (v 0))) := by
    simpa only [mul_add, Pi.add_def] using
      (integrable_cycleKernel_mul_profile κ hκ q (schwartz_deriv q) n (Fin.last (n + 1))).add
        (integrable_cycleKernel_mul_profile κ hκ q (schwartz_deriv q) n 0)
  have hg : Integrable (fun v : Fin (n + 2) → ℝ =>
      2 * closingDerivativeCycle κ q n v * (q (v 0) - q (v (Fin.last (n + 1))))) := by
    simpa only [mul_sub, mul_assoc, Pi.sub_def] using
      ((integrable_closingDerivativeCycle_mul κ hκ q q n 0).const_mul 2).sub
        ((integrable_closingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1))).const_mul 2)
  have htp : Integrable (fun v : Fin (n + 2) → ℝ =>
      -4 * κ ^ 2 * cycleSliceIntegral κ q (schwartz_deriv q) (n + 1) v +
      cycleKernel κ (fun _ => q) v *
        ((schwartz_deriv q) (v (Fin.last (n + 1))) + (schwartz_deriv q) (v 0))) := ht.add hp
  rw [he, integral_add htp hg, integral_add ht hp, integral_const_mul,
    ← T_eq_integral_cycleSliceIntegral κ hκ q (schwartz_deriv q) (n + 1),
    cycle_profile_deriv_contribution κ hκ, cycle_deriv_contribution κ hκ,
    schwartzNonlinearKdV, T_smul_add_two κ hκ]
  ring

end KdV
