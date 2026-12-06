import KdVLean.KernelFirstDerivative
import KdVLean.CycleReversal
import KdVLean.ResolventCycleTrace

/-!
# The differentiated cycle contribution

Fubini isolates the squared-profile vertex. The checked scalar first-derivative
identity retains both adjacent Green factors, including the degree-two case.
Cycle reversal then identifies the actual local J with the mixed operator trace.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace KdV

/-- Separate one finite real coordinate as the inner integral, with absolute integrability. -/
theorem integral_fin_insertNth_real_inner (n : ℕ) (i : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ v : Fin n → ℝ, ∫ a : ℝ, f (i.insertNth a v) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using hm.integrable_comp_of_integrable hf
  rw [← hm.integral_comp' f]
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Measure.volume_eq_prod] using integral_prod_symm
      (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2)) hi

/-- The factors independent of the final vertex, after its two adjacent edges are removed. -/
def cycleLastWeight (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) (v : Fin (n + 1) → ℝ) : ℝ :=
  (∏ i : Fin n, freeKernel κ (v i.castSucc - v i.succ)) * ∏ i, q (v i)

/-- Isolating the final profile leaves both adjacent Green factors in the scalar slice. -/
theorem mixedCycleKernel_snoc (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) (a : ℝ) :
    mixedCycleKernel κ q h n (Fin.snoc v a) =
      cycleLastWeight κ q n v * freeKernel κ (v (Fin.last n) - a) *
        freeKernel κ (a - v 0) * h a := by
  simp [mixedCycleKernel_eq, cycleLastWeight, Fin.prod_univ_castSucc,
    -Fin.castSucc_succ, Fin.succ_castSucc,
    mul_assoc, mul_comm, mul_left_comm]

/-- The outgoing differentiated edge in the last-coordinate slice. -/
theorem closingDerivativeCycle_snoc (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) (a : ℝ) :
    closingDerivativeCycle κ q n (Fin.snoc v a) =
      cycleLastWeight κ q n v * freeKernel κ (v (Fin.last n) - a) *
        deriv (freeKernel κ) (a - v 0) * q a := by
  simp [closingDerivativeCycle_eq, cycleLastWeight, Fin.prod_univ_castSucc,
    -Fin.castSucc_succ, Fin.succ_castSucc, mul_assoc, mul_comm, mul_left_comm]

/-- The incoming differentiated edge in the last-coordinate slice. -/
theorem incomingDerivativeCycle_snoc (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) (a : ℝ) :
    incomingDerivativeCycle κ q n (Fin.snoc v a) =
      cycleLastWeight κ q n v * deriv (freeKernel κ) (v (Fin.last n) - a) *
        freeKernel κ (a - v 0) * q a := by
  simp [incomingDerivativeCycle, differentiatedCycleKernel, cycleEdge,
    Finset.prod_mul_distrib, cycleLastWeight, Fin.prod_univ_castSucc,
    -Fin.castSucc_succ, Fin.succ_castSucc, mul_assoc, mul_comm, mul_left_comm]

/-- The three terms of the total derivative at the squared-profile vertex. -/
def cycleLastDerivative (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) (x : Fin (n + 2) → ℝ) : ℝ :=
  2 * mixedCycleKernel κ q (schwartz_mul q (schwartz_deriv q)) n x -
    incomingDerivativeCycle κ q n x * q (x (Fin.last (n + 1))) +
    closingDerivativeCycle κ q n x * q (x (Fin.last (n + 1)))

/-- Every summand of the total derivative is absolutely integrable before Fubini is applied. -/
theorem integrable_cycleLastDerivative (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (cycleLastDerivative κ q n) := by
  exact (((integrable_mixedCycleKernel κ hκ q (schwartz_mul q (schwartz_deriv q)) n).const_mul 2).sub
    (integrable_incomingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1)))).add
    (integrable_closingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1)))

/-- The last-coordinate slice is exactly the checked scalar derivative times its constant weight. -/
theorem cycleLastDerivative_snoc (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) (a : ℝ) :
    cycleLastDerivative κ q n (Fin.snoc v a) = cycleLastWeight κ q n v *
      (2 * q a * deriv (q : ℝ → ℝ) a * freeKernel κ (v (Fin.last n) - a) *
          freeKernel κ (a - v 0) -
        q a ^ 2 * deriv (freeKernel κ) (v (Fin.last n) - a) * freeKernel κ (a - v 0) +
        q a ^ 2 * freeKernel κ (v (Fin.last n) - a) * deriv (freeKernel κ) (a - v 0)) := by
  simp [cycleLastDerivative, mixedCycleKernel_snoc, incomingDerivativeCycle_snoc,
    closingDerivativeCycle_snoc, pow_two, mul_sub, mul_add, mul_assoc, mul_comm, mul_left_comm]

/-- Each fixed slice has zero derivative integral, also when its two neighbors coincide. -/
theorem integral_cycleLastDerivative_snoc (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    (∫ a : ℝ, cycleLastDerivative κ q n (Fin.snoc v a)) = 0 := by
  simp [cycleLastDerivative_snoc, integral_const_mul,
    integral_square_freeKernel_product_derivative_eq_zero q κ hκ]

/-- Fubini lifts the scalar first-derivative identity to the full source cycle. -/
theorem integral_cycleLastDerivative_eq_zero (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) : (∫ x, cycleLastDerivative κ q n x) = 0 := by
  simpa [integral_cycleLastDerivative_snoc κ hκ] using
    integral_fin_insertNth_real_inner (n + 1) (Fin.last (n + 1)) (cycleLastDerivative κ q n)
      (integrable_cycleLastDerivative κ hκ q n)

/-- The three integrable terms give exactly twice the mixed trace plus twice the local J. -/
theorem integral_cycleLastDerivative_eq (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x, cycleLastDerivative κ q n x) =
      2 * T κ hκ q (n + 2) (schwartz_mul q (schwartz_deriv q)) + 2 * cycleJ κ q n := by
  have ht := (integrable_mixedCycleKernel κ hκ q (schwartz_mul q (schwartz_deriv q)) n).const_mul 2
  have hi := integrable_incomingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1))
  have hc := integrable_closingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1))
  have hs : Integrable (fun x : Fin (n + 2) → ℝ =>
      2 * mixedCycleKernel κ q (schwartz_mul q (schwartz_deriv q)) n x -
        incomingDerivativeCycle κ q n x * q (x (Fin.last (n + 1)))) := ht.sub hi
  unfold cycleLastDerivative
  rw [integral_add hs hc, integral_sub ht hi, integral_const_mul,
    ← T_eq_cycle_integral κ hκ, integral_incomingDerivativeCycle_last]
  simp [cycleJ, two_mul, add_assoc]

/-- The source total-derivative calculation, valid for every cycle of degree at least two. -/
theorem cycle_first_derivative_identity (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    0 = 2 * T κ hκ q (n + 2) (schwartz_mul q (schwartz_deriv q)) + 2 * cycleJ κ q n := by
  exact (integral_cycleLastDerivative_eq_zero κ hκ q n).symm.trans
    (integral_cycleLastDerivative_eq κ hκ q n)

/-- The local source J is the negative of the actual mixed operator trace. -/
theorem cycleJ_eq_neg_T (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    cycleJ κ q n = -T κ hκ q (n + 2) (schwartz_mul q (schwartz_deriv q)) := by
  linarith [cycle_first_derivative_identity κ hκ q n]

/-- K06: the two differentiated-kernel endpoint terms contribute four times the mixed trace. -/
theorem cycle_deriv_contribution (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ,
      2 * closingDerivativeCycle κ q n x * (q (x 0) - q (x (Fin.last (n + 1))))) =
      4 * T κ hκ q (n + 2) (schwartz_mul q (schwartz_deriv q)) := by
  rw [cycle_endpoint_eq_neg_four_J κ hκ, cycleJ_eq_neg_T κ hκ]
  ring

end KdV
