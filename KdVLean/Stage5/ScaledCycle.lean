import KdVLean.Stage5.CellUnfold
import KdVLean.Stage4.SourceNotation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation of the zero-winding integral with one periodic anchor. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- The one-period integral of the vertex weights at displacement h·y. -/
def periodicF (w : C(UnitAddCircle, ℝ)) {d : ℕ} (y : Fin d → ℝ) (h : ℝ) : ℝ :=
  ∫ a in Ico (0 : ℝ) 1, w (a : UnitAddCircle) * ∏ i, w ((a + h * y i : ℝ) : UnitAddCircle)

private abbrev cellLine : Measure ℝ := volume.restrict (Ico 0 1)

private lemma split_strip (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      (cellLine.prod volume) (stripMeasure d) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have h := hp.restrict_preimage_emb e.measurableEmbedding {x | x 0 ∈ Ico (0 : ℝ) 1}
  have hs : e ⁻¹' {x | x 0 ∈ Ico (0 : ℝ) 1} = Ico 0 1 ×ˢ univ := by
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hs, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h
  exact h

private theorem anchor_strip {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) (hf : Integrable f (stripMeasure d)) :
    Integrable (fun y : Fin d → ℝ => ∫ a, f (Fin.cons a ((fun _ => a) + y)) ∂cellLine) ∧
    (∫ z, f z ∂stripMeasure d) = ∫ y : Fin d → ℝ, ∫ a, f (Fin.cons a ((fun _ => a) + y)) ∂cellLine := by
  let g : ℝ × (Fin d → ℝ) → ℝ := fun z => f (Fin.cons z.1 z.2)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have he : (f ∘ e) = g := by
    funext z
    simp [g, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hg := (split_strip d).integrable_comp_of_integrable hf
  change Integrable (f ∘ e) _ at hg
  rw [he] at hg
  have hs : MeasurePreserving (fun z : ℝ × (Fin d → ℝ) => (z.1, (fun _ : Fin d => z.1) + z.2))
      (cellLine.prod volume) (cellLine.prod volume) := by
    apply (MeasurePreserving.id cellLine).skew_product (g := fun a : ℝ => fun y : Fin d → ℝ => (fun _ => a) + y)
    · change Measurable fun z : ℝ × (Fin d → ℝ) => (fun _ : Fin d => z.1) + z.2
      fun_prop
    · exact ae_of_all _ (fun a => (measurePreserving_add_left volume (fun _ : Fin d => a)).map_eq)
  have h := hs.integrable_comp_of_integrable hg
  refine ⟨h.integral_prod_right, ?_⟩
  have hvol := (split_strip d).integral_comp e.measurableEmbedding f
  change (∫ z, (f ∘ e) z ∂cellLine.prod volume) = _ at hvol
  rw [he, integral_prod g hg] at hvol
  rw [← hvol]
  calc
    _ = ∫ a, ∫ y : Fin d → ℝ, f (Fin.cons a ((fun _ => a) + y)) ∂volume ∂cellLine := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => (integral_add_left_eq_self (fun y => f (Fin.cons a y))
        (fun _ : Fin d => a)).symm
    _ = _ := integral_integral_swap h

private lemma anchored_vertex {d : ℕ} (y : Fin d → ℝ) (a t : ℝ) (i : Fin (d + 1)) :
    Fin.cons (α := fun _ => ℝ) a ((fun _ => a) + t • y) i = a + t * Stage4.vertex y i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Stage4.vertex]
  · simp [Stage4.vertex, j.isLt]

private lemma rotated_vertex {d : ℕ} (y : Fin d → ℝ) (i : Fin (d + 1)) :
    Stage4.vertex y (finRotate (d + 1) i).val = Stage4.vertex y (i.val + 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Stage4.vertex]
  · rw [coe_finRotate_of_ne_last j.castSucc_ne_last]

private theorem scaled_image (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ))
    {d : ℕ} (a : ℝ) (y : Fin d → ℝ) :
    cycleImage κ w 0 (Fin.cons a ((fun _ => a) + κ⁻¹ • y)) =
      ((2 * κ)⁻¹ ^ (d + 1) * Real.exp (-Stage4.L y)) *
        (w (a : UnitAddCircle) * ∏ j, w ((a + κ⁻¹ * y j : ℝ) : UnitAddCircle)) := by
  let z : Fin (d + 1) → ℝ := Fin.cons a ((fun _ => a) + κ⁻¹ • y)
  have he (i : Fin (d + 1)) : |z i - z (finRotate _ i)| =
      κ⁻¹ * |Stage4.vertex y i.val - Stage4.vertex y (i.val + 1)| := by
    simp only [z, anchored_vertex, rotated_vertex]
    rw [show a + κ⁻¹ * Stage4.vertex y i.val - (a + κ⁻¹ * Stage4.vertex y (i.val + 1)) =
      κ⁻¹ * (Stage4.vertex y i.val - Stage4.vertex y (i.val + 1)) by ring, abs_mul,
      abs_of_pos (inv_pos.mpr hκ)]
  have hlen : imageLength z 0 = κ⁻¹ * Stage4.L y := by
    simp only [imageLength, Pi.zero_apply, Int.cast_zero, add_zero, he, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => |Stage4.vertex y j - Stage4.vertex y (j + 1)|), Stage4.L]
  have hp : (∏ i, w (z i : UnitAddCircle)) =
      w (a : UnitAddCircle) * ∏ j, w ((a + κ⁻¹ * y j : ℝ) : UnitAddCircle) := by
    rw [Fin.prod_univ_succ]
    simp [z]
  change (2 * κ)⁻¹ ^ (d + 1) * (∏ i, w (z i : UnitAddCircle)) * Real.exp (-κ * imageLength z 0) = _
  rw [hlen, hp, ← mul_assoc (-κ), neg_mul, mul_inv_cancel₀ hκ.ne', neg_one_mul]
  ring

theorem zeroWinding_cycle_integral : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (n : ℕ),
    Integrable (fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * periodicF w y κ⁻¹) ∧
    (∑' m : {m : Fin (n + 2) → ℤ // netWinding m = 0},
      ∫ x, cycleImage κ w m.val x ∂periodCell (n + 2)) =
      (∫ y : Fin (n + 1) → ℝ, Real.exp (-Stage4.L y) * periodicF w y κ⁻¹) /
        ((2 : ℝ) ^ (n + 2) * κ ^ (2 * n + 3)) := by
  intro κ hκ w n
  let f := fun y : Fin (n + 1) → ℝ => Real.exp (-Stage4.L y) * periodicF w y κ⁻¹
  let g := fun y : Fin (n + 1) → ℝ =>
    ∫ a, cycleImage κ w 0 (Fin.cons a ((fun _ => a) + y)) ∂cellLine
  let c := (2 * κ)⁻¹ ^ (n + 2)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  obtain ⟨hi, hs⟩ := zero_winding_unfold κ hκ w (n + 1)
  obtain ⟨hg, ha⟩ := anchor_strip _ hi
  have ht := hs.tsum_eq.trans ha
  have eval (y : Fin (n + 1) → ℝ) : g (κ⁻¹ • y) = c * f y := by
    simp only [g, scaled_image κ hκ, integral_const_mul, f, c, periodicF, cellLine, mul_assoc]
  have hscaled : Integrable (fun y => c * f y) := by
    simpa only [eval] using (show Integrable g from hg).comp_smul (inv_ne_zero hκ.ne')
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hscaled.const_mul c⁻¹
  · have hd := Measure.integral_comp_inv_smul_of_nonneg volume g hκ.le
    simp only [eval, integral_const_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      smul_eq_mul] at hd
    rw [ht]
    change (∫ y, g y) = (∫ y, f y) / _
    calc
      (∫ y, g y) = (κ ^ (n + 1))⁻¹ * (c * ∫ y, f y) := by
        rw [hd, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hκ.ne'), one_mul]
      _ = _ := by
        rw [show 2 * n + 3 = (n + 1) + (n + 2) by omega, pow_add]
        dsimp [c]
        rw [inv_pow, mul_pow]
        ring

end KdV.Stage5
