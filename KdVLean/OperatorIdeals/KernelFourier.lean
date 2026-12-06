import KdVLean.OperatorIdeals.KernelTrace
import KdVLean.OperatorIdeals.UnitaryConjugation
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier conjugation and kernel identities

Apply the proved unitary-conjugation construction to Mathlib's actual complex
L² Fourier isometry on the real line. These norm and trace identities are
independent of Fourier normalization. This module does not identify Mathlib's
frequency variable with the source's angular-frequency convention.
-/

noncomputable section

open MeasureTheory

namespace KdV

open OperatorIdeals

/-- Actual conjugation by the pinned Mathlib L² Fourier isometry. -/
def fourierHSConjugation :
    HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertSchmidt.conjugate (Lp.fourierTransformₗᵢ ℝ ℂ)

/-- The actual L² Fourier conjugation preserves the Hilbert–Schmidt norm. -/
@[simp]
theorem norm_fourierHSConjugation (v : HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ‖fourierHSConjugation v‖ = ‖v‖ := by
  exact HilbertSchmidt.norm_conjugate (Lp.fourierTransformₗᵢ ℝ ℂ) v

/-- Fourier conjugation of HS operators agrees with actual bounded operator composition. -/
theorem inclusion_fourierHSConjugation
    (v : HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (fourierHSConjugation v) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp
        ((HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) v).comp
          (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap) := by
  exact HilbertSchmidt.inclusion_conjugate (Lp.fourierTransformₗᵢ ℝ ℂ) v

/-- The exact kernel HS norm remains valid after actual Fourier conjugation. -/
theorem norm_fourierHSConjugation_kernel_sq {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 (volume.prod volume)) :
    ‖fourierHSConjugation (hs_of_l2_kernel hK)‖ ^ 2 =
      ∫ z, ‖K z‖ ^ 2 ∂volume.prod volume := by
  rw [norm_fourierHSConjugation, hsNorm_sq_kernel]

/-- The paired-kernel product trace remains valid after actual Fourier conjugation. -/
theorem trace_fourierHSConjugation_kernel_product {K L : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 (volume.prod volume)) (hL : MemLp L 2 (volume.prod volume)) :
    TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (HilbertSchmidt.product ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (fourierHSConjugation (hs_of_l2_kernel hK))
        (fourierHSConjugation (hs_of_l2_kernel hL))) =
      ∫ z, K z * L z.swap ∂volume.prod volume := by
  exact (HilbertSchmidt.trace_product_conjugate (Lp.fourierTransformₗᵢ ℝ ℂ) _ _).trans
    (trace_kernel_product hK hL)

end KdV
