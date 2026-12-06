import KdVLean.OperatorIdeals.Trace
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Concrete trace-class rank-one operators

Normalized single-atom expansions realize arbitrary rank-one bounded operators.
Their nuclear norm and scalar trace will support products of Hilbert–Schmidt operators.
-/

noncomputable section

open scoped Classical

namespace KdV.OperatorIdeals.TraceClass

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A single normalized rank-one atom as an element of the nuclear quotient. -/
def ofAtom (a : TraceAtom H) : TraceClass 𝕜 H :=
  ofCoefficients 𝕜 H (lp.single 1 a 1)

/-- A single normalized atom has trace-class norm at most one. -/
theorem norm_ofAtom_le (a : TraceAtom H) : ‖ofAtom 𝕜 a‖ ≤ 1 := by
  simpa [ofAtom, lp.norm_single zero_lt_one] using
    norm_ofCoefficients_le 𝕜 H (lp.single 1 a (1 : 𝕜))

/-- A single-atom expansion realizes its actual rank-one bounded operator. -/
@[simp]
theorem inclusion_ofAtom (a : TraceAtom H) :
    inclusion 𝕜 H (ofAtom 𝕜 a) = TraceCoefficients.atomOperator a := by
  simp [ofAtom, Pi.single_apply, ite_smul]

/-- A single atom's trace is its scalar rank-one trace. -/
@[simp]
theorem trace_ofAtom (a : TraceAtom H) :
    trace 𝕜 H (ofAtom 𝕜 a) = TraceCoefficients.atomTrace a := by
  simp [ofAtom, Pi.single_apply, ite_mul]

omit [CompleteSpace H] in
/-- Normalization is in the unit ball, including at the zero vector. -/
theorem norm_normalized_le (x : H) : ‖(‖x‖⁻¹ : 𝕜) • x‖ ≤ 1 := by
  simp [norm_smul, norm_inv, ← div_eq_inv_mul, div_self_le_one]

omit [CompleteSpace H] in
/-- Multiplying the normalized vector by its norm recovers the vector, including at zero. -/
theorem norm_smul_normalized (x : H) : (‖x‖ : 𝕜) • ((‖x‖⁻¹ : 𝕜) • x) = x := by
  by_cases hx : x = 0
  all_goals simp [hx, smul_smul]

/-- Normalize both vectors to obtain a unit-ball atom; zero vectors stay zero. -/
def normalizedAtom (x y : H) : TraceAtom H :=
  ⟨((‖x‖⁻¹ : 𝕜) • x, (‖y‖⁻¹ : 𝕜) • y),
    norm_normalized_le 𝕜 x, norm_normalized_le 𝕜 y⟩

/-- The actual trace-class element of an arbitrary rank-one operator. -/
def rankOne (x y : H) : TraceClass 𝕜 H :=
  ((‖x‖ * ‖y‖ : ℝ) : 𝕜) • ofAtom 𝕜 (normalizedAtom 𝕜 x y)

/-- The constructed trace-class element realizes Mathlib's actual rank-one operator. -/
@[simp]
theorem inclusion_rankOne (x y : H) :
    inclusion 𝕜 H (rankOne 𝕜 x y) = InnerProductSpace.rankOne 𝕜 x y := by
  refine Eq.trans ?_ (congrArg₂ (fun u v => InnerProductSpace.rankOne 𝕜 u v)
    (norm_smul_normalized 𝕜 x) (norm_smul_normalized 𝕜 y))
  simp [rankOne, normalizedAtom, TraceCoefficients.atomOperator, map_smul, map_smulₛₗ,
    smul_smul, RCLike.algebraMap_eq_ofReal, mul_assoc, mul_comm, mul_left_comm]

/-- The explicit normalized expansion gives the sharp rank-one trace-norm upper bound. -/
theorem norm_rankOne_le (x y : H) : ‖rankOne 𝕜 x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [rankOne, norm_smul] using mul_le_mul_of_nonneg_left
    (norm_ofAtom_le 𝕜 (normalizedAtom 𝕜 x y)) (mul_nonneg (norm_nonneg x) (norm_nonneg y))

/-- The rank-one nuclear norm equals the product of the vector norms. -/
@[simp]
theorem norm_rankOne (x y : H) : ‖rankOne 𝕜 x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm (norm_rankOne_le 𝕜 x y) ?_
  simpa using norm_inclusion_apply_le 𝕜 H (rankOne 𝕜 x y)

/-- The trace of a rank-one operator has the standard inner-product orientation. -/
@[simp]
theorem trace_rankOne (x y : H) : trace 𝕜 H (rankOne 𝕜 x y) = inner 𝕜 y x := by
  rw [trace_eq_tsum_diagonal (chosenHilbertBasis 𝕜 H)]
  simpa [inner_smul_right] using (chosenHilbertBasis 𝕜 H).tsum_inner_mul_inner y x

end KdV.OperatorIdeals.TraceClass
