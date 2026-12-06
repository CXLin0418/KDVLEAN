import KdVLean.Stage5.CycleContraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin

/-! Integer images of each edge and the lifts of vertices in a periodic trace cycle. -/

noncomputable section
namespace KdV.Stage5

/-- Total winding of one choice of integer Green images. -/
def netWinding {ℓ : ℕ} (m : Fin ℓ → ℤ) : ℤ := ∑ i, m i

/-- Sum of lengths of lifted oriented edges in cyclic order. -/
def imageLength {ℓ : ℕ} (x : Fin ℓ → ℝ) (m : Fin ℓ → ℤ) : ℝ :=
  ∑ i, |x i - x (finRotate ℓ i) + (m i : ℝ)|

/-- Integer edge images from independent vertex shifts with the first vertex anchored at zero. -/
def imageEdges {d : ℕ} (u : Fin d → ℤ) (i : Fin (d + 1)) : ℤ :=
  (Fin.cons 0 u : Fin (d + 1) → ℤ) (finRotate (d + 1) i) - (Fin.cons 0 u : Fin (d + 1) → ℤ) i

/-- The shift at vertex j+1 is the sum of the first j+1 integer images. -/
def imageOffsets {d : ℕ} (m : Fin (d + 1) → ℤ) (j : Fin d) : ℤ :=
  Fin.partialSum m j.succ.castSucc

theorem winding_length_lower : ∀ (ℓ : ℕ) (x : Fin ℓ → ℝ) (m : Fin ℓ → ℤ), |(netWinding m : ℝ)| ≤ imageLength x m ∧
    (netWinding m ≠ 0 → 1 ≤ imageLength x m) := by
  intro ℓ x m
  have hsum : (∑ i, (x i - x (finRotate ℓ i) + (m i : ℝ))) = (netWinding m : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate ℓ) x, sub_self, zero_add]
    simp [netWinding]
  have h := Finset.abs_sum_le_sum_abs (fun i => x i - x (finRotate ℓ i) + (m i : ℝ)) Finset.univ
  rw [hsum] at h
  exact ⟨h, fun hn => le_trans (by exact_mod_cast Int.one_le_abs hn) h⟩

private theorem rotate_cast {d : ℕ} (j : Fin d) : finRotate (d + 1) j.castSucc = j.succ :=
  finRotate_of_lt j.isLt

private theorem edges_zero {d : ℕ} (u : Fin d → ℤ) : netWinding (imageEdges u) = 0 := by
  unfold netWinding imageEdges
  rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

theorem imageOffsets_imageEdges : ∀ (d : ℕ) (u : Fin d → ℤ),
    netWinding (imageEdges u) = 0 ∧ imageOffsets (imageEdges u) = u := by
  intro d u
  refine ⟨edges_zero u, ?_⟩
  let p : Fin (d + 1) → ℤ := Fin.cons 0 u
  have hp (j : Fin (d + 1)) : Fin.partialSum (Fin.init (imageEdges u)) j = p j := by
    induction j using Fin.inductionOn with
    | zero => simp [p]
    | succ j ih =>
      rw [Fin.partialSum_succ, ih]
      change p j.castSucc + (p (finRotate (d + 1) j.castSucc) - p j.castSucc) = p j.succ
      rw [rotate_cast]
      abel
  funext j
  simpa only [imageOffsets, ← Fin.partialSum_init, p, Fin.cons_succ] using hp j.succ

theorem imageEdges_imageOffsets : ∀ (d : ℕ) (m : Fin (d + 1) → ℤ), netWinding m = 0 →
    imageEdges (imageOffsets m) = m := by
  intro d m hm
  let p : Fin (d + 1) → ℤ := Fin.cons 0 (imageOffsets m)
  have hp (i : Fin (d + 1)) : p i = Fin.partialSum (Fin.init m) i := by
    cases i using Fin.cases with
    | zero => simp [p]
    | succ j => simp [p, imageOffsets, Fin.partialSum_init]
  have he (j : Fin d) : imageEdges (imageOffsets m) j.castSucc = m j.castSucc := by
    change p (finRotate (d + 1) j.castSucc) - p j.castSucc = _
    rw [rotate_cast, hp, hp, Fin.partialSum_succ]
    change _ + m j.castSucc - _ = m j.castSucc
    abel
  funext i
  induction i using Fin.lastCases with
  | last =>
    have hzero := edges_zero (imageOffsets m)
    rw [netWinding, Fin.sum_univ_castSucc] at hm hzero
    simp_rw [he] at hzero
    omega
  | cast j => exact he j

theorem unfolded_edge_difference : ∀ (d : ℕ) (x : Fin (d + 1) → ℝ) (u : Fin d → ℤ) (i : Fin (d + 1)),
    let z := fun j : Fin (d + 1) => x j - (((Fin.cons 0 u : Fin (d + 1) → ℤ) j : ℤ) : ℝ)
    z i - z (finRotate (d + 1) i) = x i - x (finRotate (d + 1) i) + (imageEdges u i : ℝ) := by
  intro d x u i z
  dsimp only [z, imageEdges]
  push_cast
  ring

end KdV.Stage5
