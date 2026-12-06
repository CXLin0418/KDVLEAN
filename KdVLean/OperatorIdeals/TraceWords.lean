import KdVLean.FiniteWords
import KdVLean.OperatorIdeals.TraceCyclicity

/-!
# Trace-class finite word coefficients

The source degree is `n + 2`. Degree-two products are constructed in trace
class, and higher coefficients use the proved bounded ideal actions. Every
traced expression is accompanied by its actual operator realization.
-/

noncomputable section

open scoped BigOperators

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The source coefficient `W(n+2,m)` as an actual trace-class element. -/
def tcW (b : HilbertBasis ι 𝕜 H) (C D : HilbertSchmidtColumns ι H) :
    ℕ → ℕ → TraceClass 𝕜 H
  | 0, 0 => hsProduct b C C
  | 0, 1 => hsProduct b D C + hsProduct b C D
  | 0, 2 => hsProduct b D D
  | 0, _ + 3 => 0
  | n + 1, 0 => TraceClass.rightMultiply (toOperator b C) (tcW b C D n 0)
  | n + 1, m + 1 =>
      TraceClass.rightMultiply (toOperator b C) (tcW b C D n (m + 1)) +
        TraceClass.rightMultiply (toOperator b D) (tcW b C D n m)

/-- Realization of the TC recurrence agrees with the source finite word coefficient. -/
@[simp]
theorem inclusion_tcW (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n m : ℕ) :
    TraceClass.inclusion 𝕜 H (tcW b C D n m) =
      W (toOperator b C) (toOperator b D) (n + 2) m := by
  induction n generalizing m with
  | zero =>
    rcases m with _ | _ | _ | m
    all_goals simp [tcW, W, ← ContinuousLinearMap.mul_def]
  | succ n ih =>
    cases m with
    | zero => simp [tcW, ih, ← ContinuousLinearMap.mul_def]
    | succ m => simp [tcW, ih, ← ContinuousLinearMap.mul_def]

/-- A trace-class witness for each ordered word with exactly one `D` factor. -/
def tcWordInsertion (b : HilbertBasis ι 𝕜 H) (C D : HilbertSchmidtColumns ι H)
    (n : ℕ) : ℕ → TraceClass 𝕜 H
  | 0 => hsProduct b D (leftMultiply ((toOperator b C) ^ n) C)
  | j + 1 => TraceClass.rightMultiply ((toOperator b C) ^ (n - j))
      (hsProduct b (leftMultiply ((toOperator b C) ^ j) C) D)

/-- The ordered TC word realizes `C^j D C^(n+1-j)` without commuting factors. -/
@[simp]
theorem inclusion_tcWordInsertion (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n j : ℕ) :
    TraceClass.inclusion 𝕜 H (tcWordInsertion b C D n j) =
      (toOperator b C) ^ j * toOperator b D * (toOperator b C) ^ (n + 1 - j) := by
  cases j
  all_goals simp [tcWordInsertion, ← ContinuousLinearMap.mul_def, pow_succ, mul_assoc]

/-- Legal cyclicity makes all positions of the single `D` have the same trace. -/
theorem trace_tcWordInsertion (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    TraceClass.trace 𝕜 H (tcWordInsertion b C D n j) =
      TraceClass.trace 𝕜 H (hsProduct b (leftMultiply ((toOperator b C) ^ n) C) D) := by
  cases j with
  | zero => exact trace_hsProduct_comm b D (leftMultiply ((toOperator b C) ^ n) C)
  | succ j =>
    rw [tcWordInsertion, TraceClass.trace_rightMultiply_eq_left]
    apply congrArg (TraceClass.trace 𝕜 H)
    apply TraceClass.inclusion_injective 𝕜 H
    simp [← ContinuousLinearMap.mul_def, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.succ_le_succ_iff.mp hj)]

/-- The one-`D` coefficient is the finite sum of its actual TC word witnesses. -/
theorem tcW_one_eq_sum (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    tcW b C D n 1 = ∑ j ∈ Finset.range (n + 2), tcWordInsertion b C D n j := by
  apply TraceClass.inclusion_injective 𝕜 H
  simpa using W_one_succ (toOperator b C) (toOperator b D) (n + 1)

/-- The trace of the linear word coefficient is the degree times the mixed trace. -/
theorem trace_W_one (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass.trace 𝕜 H (tcW b C D n 1) = ((n + 2 : ℕ) : 𝕜) *
      TraceClass.trace 𝕜 H (hsProduct b (leftMultiply ((toOperator b C) ^ n) C) D) := by
  rw [tcW_one_eq_sum, map_sum]
  trans ∑ _j ∈ Finset.range (n + 2),
    TraceClass.trace 𝕜 H (hsProduct b (leftMultiply ((toOperator b C) ^ n) C) D)
  · exact Finset.sum_congr rfl (fun j hj =>
      trace_tcWordInsertion b C D n (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · simp [nsmul_eq_mul]

end KdV.OperatorIdeals
