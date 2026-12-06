import KdVLean.CycleIntegrability
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Reversal of the differentiated source cycle

The local source quantity J is the closing-edge derivative cycle with an extra
q factor at its final vertex. Reflection and rotation are finite coordinate
permutations; their compositions retain the degree-two case.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap

namespace KdV

/-- Evenness gives oddness of the totalized derivative, including its value at zero. -/
theorem freeKernel_deriv_odd (κ : ℝ) : Function.Odd (deriv (freeKernel κ)) := by
  intro x
  have he : (fun y => freeKernel κ (-y)) = freeKernel κ := funext (freeKernel_even κ)
  have h : deriv (freeKernel κ) x = -deriv (freeKernel κ) (-x) := by
    simpa [he] using deriv_comp_neg (freeKernel κ) x
  linarith

/-- Rotate coordinates, profiles and derivative markers together in a differentiated cycle. -/
theorem differentiatedCycleKernel_rotate (κ : ℝ) {ℓ : ℕ} (d : Fin ℓ → Bool)
    (p : Fin ℓ → 𝓢(ℝ, ℝ)) (x : Fin ℓ → ℝ) :
    differentiatedCycleKernel κ (fun i => d (finRotate ℓ i))
      (fun i => p (finRotate ℓ i)) (fun i => x (finRotate ℓ i)) =
      differentiatedCycleKernel κ d p x := by
  exact Equiv.prod_comp (finRotate ℓ)
    (fun i => cycleEdge κ (d i) (x i - x (finRotate ℓ i)) * p i (x i))

/-- The source cycle with only its last-to-first Green factor differentiated. -/
def closingDerivativeCycle (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) : (Fin (n + 2) → ℝ) → ℝ :=
  differentiatedCycleKernel κ (fun i => decide (i = Fin.last (n + 1))) (fun _ => q)

/-- Expand the closing derivative, leaving all undifferentiated profile factors visible. -/
theorem closingDerivativeCycle_eq (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    closingDerivativeCycle κ q n x =
      (∏ i : Fin (n + 1), freeKernel κ (x i.castSucc - x i.succ)) *
        deriv (freeKernel κ) (x (Fin.last (n + 1)) - x 0) * ∏ i, q (x i) := by
  simp [closingDerivativeCycle, differentiatedCycleKernel, cycleEdge,
    Finset.prod_mul_distrib, Fin.prod_univ_castSucc, mul_assoc]

private theorem freeKernel_chain_reverse (κ : ℝ) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    (∏ i : Fin (n + 1), freeKernel κ (x i.castSucc.rev - x i.succ.rev)) =
      ∏ i : Fin (n + 1), freeKernel κ (x i.castSucc - x i.succ) := by
  have he (i : Fin (n + 1)) :
      freeKernel κ (x i.rev.succ - x i.rev.castSucc) =
        freeKernel κ (x i.rev.castSucc - x i.rev.succ) := by
    simpa [neg_sub] using freeKernel_even κ (x i.rev.castSucc - x i.rev.succ)
  simp_rw [Fin.rev_castSucc, Fin.rev_succ, he]
  exact Equiv.prod_comp Fin.revPerm (fun i => freeKernel κ (x i.castSucc - x i.succ))

/-- Reversing the whole cycle changes the sign of its single differentiated edge. -/
theorem closingDerivativeCycle_reverse (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    closingDerivativeCycle κ q n (fun i => x i.rev) = -closingDerivativeCycle κ q n x := by
  simp only [closingDerivativeCycle_eq]
  rw [freeKernel_chain_reverse, Fin.rev_last, Fin.rev_zero]
  have hp : (∏ i : Fin (n + 2), q (x i.rev)) = ∏ i, q (x i) :=
    Equiv.prod_comp Fin.revPerm (fun i => q (x i))
  have hd : deriv (freeKernel κ) (x 0 - x (Fin.last (n + 1))) =
      -deriv (freeKernel κ) (x (Fin.last (n + 1)) - x 0) := by
    simpa [neg_sub] using freeKernel_deriv_odd κ (x (Fin.last (n + 1)) - x 0)
  simp [hp, hd]

/-- The extra endpoint profile in J and its reversed counterpart preserves absolute integrability. -/
theorem integrable_closingDerivativeCycle_mul (κ : ℝ) (hκ : 0 < κ)
    (q r : 𝓢(ℝ, ℝ)) (n : ℕ) (i : Fin (n + 2)) :
    Integrable (fun x : Fin (n + 2) → ℝ => closingDerivativeCycle κ q n x * r (x i)) := by
  exact cycle_integrable_mul_profile κ hκ
    (fun j => decide (j = Fin.last (n + 1))) (fun _ => q) r i

/-- The local auxiliary integral J from the source cycle calculation, at degree n+2. -/
def cycleJ (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) : ℝ :=
  ∫ x : Fin (n + 2) → ℝ, closingDerivativeCycle κ q n x * q (x (Fin.last (n + 1)))

/-- Agreement with the source's explicit product and its squared last profile. -/
theorem cycleJ_eq (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    cycleJ κ q n = ∫ x : Fin (n + 2) → ℝ,
      (∏ i : Fin (n + 1), freeKernel κ (x i.castSucc - x i.succ) * q (x i.castSucc)) *
        deriv (freeKernel κ) (x (Fin.last (n + 1)) - x 0) * q (x (Fin.last (n + 1))) ^ 2 := by
  simp [cycleJ, closingDerivativeCycle_eq, Fin.prod_univ_castSucc,
    Finset.prod_mul_distrib, pow_two, mul_comm, mul_left_comm, mul_assoc]

/-- Whole-cycle reversal moves the extra q from the last vertex to the first and negates J. -/
theorem integral_closingDerivativeCycle_first (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ, closingDerivativeCycle κ q n x * q (x 0)) = -cycleJ κ q n := by
  have hr := cycle_relabel
    (fun x : Fin (n + 2) → ℝ => closingDerivativeCycle κ q n x * q (x (Fin.last (n + 1))))
    Fin.revPerm
  simp [closingDerivativeCycle_reverse, neg_mul, integral_neg] at hr
  simpa [cycleJ] using congrArg Neg.neg hr

/-- The two g-prime endpoint terms in the source recurrence have integrated value minus four J. -/
theorem cycle_endpoint_eq_neg_four_J (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ,
      2 * closingDerivativeCycle κ q n x * (q (x 0) - q (x (Fin.last (n + 1))))) =
      -4 * cycleJ κ q n := by
  have hs :
      (∫ x : Fin (n + 2) → ℝ,
        2 * closingDerivativeCycle κ q n x * (q (x 0) - q (x (Fin.last (n + 1))))) =
      2 * (∫ x : Fin (n + 2) → ℝ, closingDerivativeCycle κ q n x * q (x 0)) -
        2 * cycleJ κ q n := by
    simpa [mul_sub, mul_assoc, integral_const_mul, cycleJ] using
      integral_sub ((integrable_closingDerivativeCycle_mul κ hκ q q n 0).const_mul 2)
        ((integrable_closingDerivativeCycle_mul κ hκ q q n (Fin.last (n + 1))).const_mul 2)
  rw [hs, integral_closingDerivativeCycle_first]
  ring

/-- The edge entering the last vertex is the rotation of the closing derivative marker. -/
def incomingDerivativeCycle (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) : (Fin (n + 2) → ℝ) → ℝ :=
  differentiatedCycleKernel κ
    (fun i => decide (finRotate (n + 2) i = Fin.last (n + 1))) (fun _ => q)

/-- A simultaneous coordinate rotation identifies the two adjacent derivative markers. -/
theorem incomingDerivativeCycle_rotate (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    incomingDerivativeCycle κ q n (fun i => x (finRotate (n + 2) i)) =
      closingDerivativeCycle κ q n x := by
  exact differentiatedCycleKernel_rotate κ
    (fun i => decide (i = Fin.last (n + 1))) (fun _ => q) x

/-- Absolute integrability also holds for the incoming derivative and an extra vertex profile. -/
theorem integrable_incomingDerivativeCycle_mul (κ : ℝ) (hκ : 0 < κ)
    (q r : 𝓢(ℝ, ℝ)) (n : ℕ) (i : Fin (n + 2)) :
    Integrable (fun x : Fin (n + 2) → ℝ => incomingDerivativeCycle κ q n x * r (x i)) := by
  exact cycle_integrable_mul_profile κ hκ
    (fun j => decide (finRotate (n + 2) j = Fin.last (n + 1))) (fun _ => q) r i

/-- Rotation followed by reversal evaluates the incoming derivative with the squared last profile. -/
theorem integral_incomingDerivativeCycle_last (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x : Fin (n + 2) → ℝ,
      incomingDerivativeCycle κ q n x * q (x (Fin.last (n + 1)))) = -cycleJ κ q n := by
  have hr := cycle_relabel
    (fun x : Fin (n + 2) → ℝ => incomingDerivativeCycle κ q n x * q (x (Fin.last (n + 1))))
    (finRotate (n + 2))
  simpa only [incomingDerivativeCycle_rotate, finRotate_last,
    integral_closingDerivativeCycle_first] using hr.symm

end KdV
