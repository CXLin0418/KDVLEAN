import KdVLean.OperatorIdeals.HilbertSchmidtIdeal

/-!
# The Hilbert–Schmidt space of a Hilbert space

A genuine Hilbert basis is chosen internally using Mathlib's existence theorem.
The complete column model supplies the space; its operator interpretation and norm
are already proved independent of which Hilbert basis is used.
-/

noncomputable section

namespace KdV.OperatorIdeals

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A chosen actual Hilbert basis, obtained from the Hilbert-space existence theorem. -/
def chosenHilbertBasis : HilbertBasis (exists_hilbertBasis 𝕜 H).choose 𝕜 H :=
  (exists_hilbertBasis 𝕜 H).choose_spec.choose

/-- The concrete Hilbert–Schmidt space, with its basis chosen internally. -/
abbrev HilbertSchmidt : Type _ :=
  HilbertSchmidtColumns (exists_hilbertBasis 𝕜 H).choose H

namespace HilbertSchmidt

/-- Completeness is inherited from the actual square-summable column space. -/
theorem completeSpace : CompleteSpace (HilbertSchmidt 𝕜 H) := inferInstance

/-- The actual bounded-operator inclusion of the concrete Hilbert–Schmidt space. -/
def inclusion : HilbertSchmidt 𝕜 H →L[𝕜] (H →L[𝕜] H) :=
  operatorInclusion (chosenHilbertBasis 𝕜 H)

/-- The concrete Hilbert–Schmidt space embeds faithfully in bounded operators. -/
theorem inclusion_injective : Function.Injective (inclusion 𝕜 H) :=
  operatorInclusion_injective (chosenHilbertBasis 𝕜 H)

/-- The bounded-operator norm is at most the HS norm on the chosen concrete space. -/
theorem norm_inclusion_apply_le (v : HilbertSchmidt 𝕜 H) :
    ‖inclusion 𝕜 H v‖ ≤ ‖v‖ :=
  norm_toOperator_le (chosenHilbertBasis 𝕜 H) v

end HilbertSchmidt

end KdV.OperatorIdeals
