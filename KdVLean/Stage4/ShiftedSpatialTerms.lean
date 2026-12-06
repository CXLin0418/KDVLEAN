import KdVLean.Stage4.SourceNotation
import Mathlib.Data.Nat.Choose.Multinomial

/-! The physical terms in the finite product formula for a cycle derivative. -/

noncomputable section
open MeasureTheory Finset

namespace KdV.Stage4

/-- The anchored slot is undifferentiated. The other slots have shifts h yᵢ. -/
def shiftedSpatialTerm {n : ℕ} (y : Fin n → ℝ) (q : Profile) (h : ℝ)
    (a : Fin n → ℕ) : ℝ :=
  ∫ x : ℝ, q x * ∏ i, iteratedDeriv (a i) (q : ℝ → ℝ) (x + h * y i)

/-- The signed spatial sum on the right of the manuscript's equation Fderiv. -/
def shiftedTaylorSum {n : ℕ} (y : Fin n → ℝ) (q : Profile) (h : ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ piAntidiag univ k, (Nat.multinomial univ a : ℝ) *
    (∏ i, y i ^ a i) * shiftedSpatialTerm y q h a

end KdV.Stage4
