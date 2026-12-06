import KdVLean.Stage4.FourierCycleWeights
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Angular frequency differences and the signed triangular Jacobian. -/
noncomputable section
open MeasureTheory Finset
namespace KdV.Stage4

def frequencyEdges (d : ℕ) : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun x := Fin.cons (x 0) (fun j => x j.castSucc - x j.succ)
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
    ring
  map_smul' a x := by ext i; cases i using Fin.cases <;> simp [mul_sub]

def frequencyVertices {d : ℕ} (p : ℝ) (ξ : Fin d → ℝ) (i : Fin (d+1)) : ℝ :=
  p - Fin.partialSum ξ i

@[simp] theorem frequencyEdges_zero {d : ℕ} (x : Fin (d+1) → ℝ) :
    frequencyEdges d x 0 = x 0 := rfl

@[simp] theorem frequencyEdges_succ {d : ℕ} (x : Fin (d+1) → ℝ) (j : Fin d) :
    frequencyEdges d x j.succ = x j.castSucc - x j.succ := rfl

theorem det_frequencyEdges (d : ℕ) : LinearMap.det (frequencyEdges d) = (-1:ℝ)^d := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    have hd (i : Fin d) : (frequencyEdges d) (Pi.single i.succ 1) i.succ = -1 := by
      simp [ne_of_lt i.castSucc_lt_succ]
    simp [LinearMap.toMatrix'_apply, hd]
  · intro i j hij
    change i < j at hij
    rw [LinearMap.toMatrix'_apply]
    cases i using Fin.cases with
    | zero => simp [hij.ne]
    | succ k =>
      have h₁ := lt_trans k.castSucc_lt_succ hij
      simp [hij.ne, h₁.ne]

theorem volume_preserving_frequencyEdges (d : ℕ) : MeasurePreserving (frequencyEdges d) := by
  refine ⟨(frequencyEdges d).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [det_frequencyEdges]; positivity),
    det_frequencyEdges, abs_inv, abs_pow]
  simp

theorem frequencyVertices_edges {d : ℕ} (x : Fin (d+1) → ℝ) :
    frequencyVertices (x 0) (Fin.tail (frequencyEdges d x)) = x := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp [frequencyVertices]
  | succ j h =>
    unfold frequencyVertices at h ⊢
    rw [Fin.partialSum_succ]
    change _ - (_ + (x j.castSucc - x j.succ)) = _
    linarith

theorem frequencyEdges_vertices {d : ℕ} (p : ℝ) (ξ : Fin d → ℝ) :
    frequencyEdges d (frequencyVertices p ξ) = Fin.cons p ξ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [frequencyVertices]
  | succ j => simp [frequencyVertices, Fin.partialSum_succ]

def frequencyEdgesEquiv (d : ℕ) : (Fin (d+1) → ℝ) ≃ᵐ (Fin (d+1) → ℝ) where
  toFun := frequencyEdges d
  invFun z := frequencyVertices (z 0) (Fin.tail z)
  left_inv := frequencyVertices_edges
  right_inv z := by rw [frequencyEdges_vertices, Fin.cons_self_tail]
  measurable_toFun := (volume_preserving_frequencyEdges d).measurable
  measurable_invFun := by
    apply Continuous.measurable
    apply continuous_pi
    intro j
    exact (continuous_apply 0).sub ((continuous_partialSum j).comp
      (continuous_pi (fun i => continuous_apply i.succ)))

theorem partialSum_last_eq_sum {d : ℕ} (ξ : Fin d → ℝ) :
    Fin.partialSum ξ (Fin.last d) = ∑ i, ξ i := by
  change ((List.ofFn ξ).take d).sum = _
  rw [List.take_of_length_le (by simp), List.sum_ofFn]

theorem frequencyVertices_closing_edge {d : ℕ} (p : ℝ) (ξ : Fin d → ℝ) :
    frequencyVertices p ξ (Fin.last d) - frequencyVertices p ξ 0 = -∑ i, ξ i := by
  simp [frequencyVertices, partialSum_last_eq_sum]

end KdV.Stage4
