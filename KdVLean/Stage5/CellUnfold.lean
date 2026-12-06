import KdVLean.Stage5.CycleImages

/-! Unfolding independent integer shifts of all vertices except the first. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- Lebesgue measure with the first vertex restricted to the real period cell. -/
abbrev stripMeasure (d : ℕ) : Measure (Fin (d + 1) → ℝ) :=
  volume.restrict {x | x 0 ∈ Ico (0 : ℝ) 1}

private def offsets {d : ℕ} (u : Fin d → ℤ) (i : Fin (d + 1)) : ℝ :=
  ((Fin.cons 0 u : Fin (d + 1) → ℤ) i : ℤ)

private def tile {d : ℕ} (u : Fin d → ℤ) : Set (Fin (d + 1) → ℝ) :=
  univ.pi fun i => Ico (-offsets u i) (1 - offsets u i)

private lemma mem_tile {d : ℕ} (u : Fin d → ℤ) (z : Fin (d + 1) → ℝ) :
    z ∈ tile u ↔ ∀ i, ⌊z i⌋ = -(Fin.cons 0 u : Fin (d + 1) → ℤ) i := by
  simp only [tile, mem_univ_pi, mem_Ico, Int.floor_eq_iff, Int.cast_neg, offsets, sub_eq_add_neg,
    add_comm (1 : ℝ)]

private lemma tiles_cover (d : ℕ) :
    (⋃ u : Fin d → ℤ, tile u) = {x | x 0 ∈ Ico (0 : ℝ) 1} := by
  ext x
  constructor
  · intro h
    obtain ⟨u, hu⟩ := mem_iUnion.mp h
    simpa [tile, offsets] using (mem_univ_pi.mp hu 0)
  · intro hx
    refine mem_iUnion.mpr ⟨fun i => -⌊x i.succ⌋, (mem_tile _ _).mpr ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa [Int.floor_eq_iff] using hx
    | succ j => simp

private lemma tiles_disjoint (d : ℕ) : Pairwise (fun u v : Fin d → ℤ => Disjoint (tile u) (tile v)) := by
  intro u v huv
  refine Set.disjoint_left.mpr fun x hx hy => huv ?_
  funext j
  have h := ((mem_tile u x).mp hx j.succ).symm.trans ((mem_tile v x).mp hy j.succ)
  simpa using h

private lemma translate_to_tile {d : ℕ} (u : Fin d → ℤ) :
    MeasurePreserving (fun x => x - offsets u) (periodCell (d + 1)) (volume.restrict (tile u)) := by
  have hpre : (fun x => x - offsets u) ⁻¹' tile u =
      univ.pi fun _ : Fin (d + 1) => Ico (0 : ℝ) 1 := by
    ext x
    simp [tile, Pi.sub_apply, neg_le_sub_iff_le_add, sub_lt_sub_iff_right]
  have h := (measurePreserving_sub_right volume (offsets u)).restrict_preimage_emb
    (measurableEmbedding_subRight _) (tile u)
  rw [hpre, show (volume : Measure (Fin (d + 1) → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi] at h
  exact h

private lemma coe_int_period (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  calc
    _ = ((k • (1 : ℝ) : ℝ) : UnitAddCircle) := by simp
    _ = k • ((1 : ℝ) : UnitAddCircle) := AddCircle.coe_zsmul 1
    _ = 0 := by rw [AddCircle.coe_period, zsmul_zero]

private lemma image_translate (κ : ℝ) (w : C(UnitAddCircle, ℝ)) {d : ℕ}
    (u : Fin d → ℤ) (x : Fin (d + 1) → ℝ) :
    cycleImage κ w 0 (x - offsets u) = cycleImage κ w (imageEdges u) x := by
  have hw (i : Fin (d + 1)) : (((x - offsets u) i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) := by
    rw [Pi.sub_apply, AddCircle.coe_sub, offsets, coe_int_period, sub_zero]
  have hL : imageLength (x - offsets u) 0 = imageLength x (imageEdges u) := by
    unfold imageLength
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.zero_apply, Int.cast_zero, add_zero]
    exact congrArg abs (unfolded_edge_difference d x u i)
  simp only [cycleImage, hw, hL]

private def zeroImagesEquiv (d : ℕ) :
    (Fin d → ℤ) ≃ {m : Fin (d + 1) → ℤ // netWinding m = 0} where
  toFun u := ⟨imageEdges u, (imageOffsets_imageEdges d u).1⟩
  invFun m := imageOffsets m.val
  left_inv u := (imageOffsets_imageEdges d u).2
  right_inv m := Subtype.ext (imageEdges_imageOffsets d m.val m.property)

theorem zero_winding_unfold : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (d : ℕ),
    Integrable (cycleImage κ w (0 : Fin (d + 1) → ℤ)) (stripMeasure d) ∧
    HasSum (fun m : {m : Fin (d + 1) → ℤ // netWinding m = 0} =>
      ∫ x, cycleImage κ w m.val x ∂periodCell (d + 1))
      (∫ z, cycleImage κ w (0 : Fin (d + 1) → ℤ) z ∂stripMeasure d) := by
  intro κ hκ w d
  let f := cycleImage κ w (0 : Fin (d + 1) → ℤ)
  have hshift (u : Fin d → ℤ) : (fun x => f (x - offsets u)) = cycleImage κ w (imageEdges u) :=
    funext (image_translate κ w u)
  obtain ⟨hterm, habs⟩ := cycle_images_absolute κ hκ w (d + 1)
  have hmeas (u : Fin d → ℤ) : MeasurableSet (tile u) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hi (u : Fin d → ℤ) : IntegrableOn f (tile u) := by
    apply ((translate_to_tile u).integrable_comp_emb (measurableEmbedding_subRight _)).mp
    simpa only [Function.comp_def, hshift] using hterm (imageEdges u)
  have hint (u : Fin d → ℤ) (g : (Fin (d + 1) → ℝ) → ℝ) :
      (∫ x, g (x - offsets u) ∂periodCell (d + 1)) = ∫ z in tile u, g z :=
    (translate_to_tile u).integral_comp (measurableEmbedding_subRight _) g
  have hinj : Function.Injective (imageEdges (d := d)) :=
    fun u v huv => (imageOffsets_imageEdges d u).2.symm.trans
      ((congrArg imageOffsets huv).trans (imageOffsets_imageEdges d v).2)
  have hs : Summable (fun u : Fin d → ℤ => ∫ z in tile u, ‖f z‖) := by
    simpa only [← hint, Function.comp_def, Real.norm_eq_abs, f, image_translate] using habs.comp_injective hinj
  have hu := integrableOn_iUnion_of_summable_integral_norm hi hs
  refine ⟨by simpa only [tiles_cover, IntegrableOn, stripMeasure, f] using hu, ?_⟩
  apply (zeroImagesEquiv d).hasSum_iff.mp
  simpa only [tiles_cover, stripMeasure, ← hint, f, image_translate, zeroImagesEquiv, Equiv.coe_fn_mk,
    Function.comp_def] using
    hasSum_integral_iUnion hmeas (tiles_disjoint d) hu

end KdV.Stage5
