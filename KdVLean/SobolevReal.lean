import KdVLean.SobolevWeights

/-!
# The real Sobolev completion in source Fourier coordinates

The ambient L² function is the weighted angular Fourier transform, not the
spatial profile. The real space is the closure of real Schwartz profiles in
the exact source norm. Its faithful distribution interpretation is developed
separately; no rough profile is interpreted as a bounded multiplier.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace KdV

/-- The closed real span realized by source-weighted real Schwartz profiles. -/
def sobolevRealSubspace (s : ℝ) : Submodule ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (realSchwartzWeightedFourier s).range.topologicalClosure

/-- The real Sobolev completion, represented in weighted angular Fourier coordinates. -/
abbrev SobolevReal (s : ℝ) : Type := sobolevRealSubspace s

instance sobolevReal_completeSpace (s : ℝ) : CompleteSpace (SobolevReal s) :=
  inferInstanceAs (CompleteSpace (realSchwartzWeightedFourier s).range.topologicalClosure)

/-- The continuous real-linear embedding of a Schwartz profile into the completion. -/
def schwartzToSobolevReal (s : ℝ) : 𝓢(ℝ, ℝ) →L[ℝ] SobolevReal s :=
  (realSchwartzWeightedFourier s).codRestrict (sobolevRealSubspace s)
    (fun q => (realSchwartzWeightedFourier s).range.le_topologicalClosure ⟨q, rfl⟩)

@[simp]
theorem schwartzToSobolevReal_coe (s : ℝ) (q : 𝓢(ℝ, ℝ)) :
    (schwartzToSobolevReal s q : Lp ℂ 2 (volume : Measure ℝ)) =
      realSchwartzWeightedFourier s q := rfl

theorem schwartzToSobolevReal_injective (s : ℝ) :
    Function.Injective (schwartzToSobolevReal s) := by
  intro q h heq
  exact realSchwartzWeightedFourier_injective s (congrArg Subtype.val heq)

/-- Density is in the real space, using only real-valued Schwartz profiles. -/
theorem denseRange_schwartzToSobolevReal (s : ℝ) :
    DenseRange (schwartzToSobolevReal s) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact Set.Subset.rfl

/-- The completion embeds every real Schwartz profile with the exact source norm. -/
theorem norm_schwartzToSobolevReal_sq (s : ℝ) (q : 𝓢(ℝ, ℝ)) :
    ‖schwartzToSobolevReal s q‖ ^ 2 =
      ∫ ξ : ℝ, (1 + ξ ^ 2) ^ s *
        ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  exact norm_realSchwartzWeightedFourier_sq s q

/-- The source order minus one real Sobolev completion. -/
abbrev HMinusOne : Type := SobolevReal (-1)

/-- The source order one real Sobolev completion. -/
abbrev HOne : Type := SobolevReal 1

/-- The real-linear Schwartz inclusion used by the trace-series functional. -/
abbrev schwartzToHMinusOne : 𝓢(ℝ, ℝ) →L[ℝ] HMinusOne := schwartzToSobolevReal (-1)

/-- The real-linear Schwartz inclusion used by the polynomial functional examples. -/
abbrev schwartzToHOne : 𝓢(ℝ, ℝ) →L[ℝ] HOne := schwartzToSobolevReal 1

theorem denseRange_schwartzToHMinusOne : DenseRange schwartzToHMinusOne :=
  denseRange_schwartzToSobolevReal (-1)

end KdV
