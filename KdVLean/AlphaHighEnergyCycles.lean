import KdVLean.Stage4.SourceNotation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open KdV.Stage4 MeasureTheory Filter
namespace KdV

private theorem anchor_integral {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun y : Fin d → ℝ => ∫ x : ℝ, f (Fin.cons x ((fun _ => x) + y))) ∧
    (∫ z, f z) = ∫ y : Fin d → ℝ, ∫ x : ℝ, f (Fin.cons x ((fun _ => x) + y)) := by
  let g : ℝ × (Fin d → ℝ) → ℝ := fun z => f (Fin.cons z.1 z.2)
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have hg : Integrable g (volume.prod volume) := by
    simpa [g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using hsplit.integrable_comp_of_integrable hf
  have hs : MeasurePreserving (fun z : ℝ × (Fin d → ℝ) =>
        (z.1, (fun _ : Fin d => z.1) + z.2)) (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id volume).skew_product (g := fun x : ℝ => fun y : Fin d → ℝ => (fun _ => x) + y)
    · change Measurable fun z : ℝ × (Fin d → ℝ) => (fun _ : Fin d => z.1) + z.2
      fun_prop
    · exact ae_of_all _ (fun x => (measurePreserving_add_left volume (fun _ : Fin d => x)).map_eq)
  have h := hs.integrable_comp_of_integrable hg
  refine ⟨h.integral_prod_right, ?_⟩
  rw [integral_fin_insertNth_real d 0 f hf]
  simp only [Fin.insertNth_zero]
  calc
    _ = ∫ x : ℝ, ∫ y : Fin d → ℝ, f (Fin.cons x ((fun _ => x) + y)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (integral_add_left_eq_self (fun y => f (Fin.cons x y))
        (fun _ : Fin d => x)).symm
    _ = _ := integral_integral_swap h



private lemma anchored_vertex {d : ℕ} (y : Fin d → ℝ) (a t : ℝ) (i : Fin (d+1)) :
    Fin.cons (α := fun _ => ℝ) a ((fun _ => a) + t • y) i = a + t * vertex y i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vertex]
  · simp [vertex, j.isLt]

private lemma rotated_vertex {d : ℕ} (y : Fin d → ℝ) (i : Fin (d+1)) :
    vertex y (finRotate (d+1) i).val = vertex y (i.val+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [vertex]
  · rw [coe_finRotate_of_ne_last j.castSucc_ne_last]

private theorem scaled_cycle_kernel (d : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (q h : Profile) (x : ℝ) (y : Fin d → ℝ) :
    cycleKernel κ (Fin.cons h (fun _ : Fin d => q))
        (Fin.cons x ((fun _ => x) + κ⁻¹ • y)) =
      ((2*κ)⁻¹ ^ (d+1) * Real.exp (-L y)) *
        (h x * ∏ j, q (x + κ⁻¹ * y j)) := by
  let z : Fin (d+1) → ℝ := Fin.cons x ((fun _ : Fin d => x) + κ⁻¹ • y)
  have edge (i : Fin (d+1)) :
      freeKernel κ (z i - z (finRotate _ i)) =
        (2*κ)⁻¹ * Real.exp (-|vertex y i.val - vertex y (i.val+1)|) := by
    simp only [z, anchored_vertex, rotated_vertex, freeKernel]
    congr 2
    rw [show x + κ⁻¹ * vertex y i.val - (x + κ⁻¹ * vertex y (i.val+1)) =
      κ⁻¹ * (vertex y i.val - vertex y (i.val+1)) by ring, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
    field_simp
  change (∏ i, freeKernel κ (z i - z (finRotate _ i)) *
    (Fin.cons (α := fun _ => Profile) h (fun _ : Fin d => q) i) (z i)) = _
  simp_rw [edge]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    Fin.sum_univ_eq_sum_range (fun j => |vertex y j - vertex y (j+1)|)]
  congr 1
  · simp [L]
  · rw [Fin.prod_univ_succ]
    simp [z]


/-- One distinguished real slot at the anchored vertex, suitable also for a first variation. -/
theorem stage4_mixed_rescaled_cycle (κ : ℝ) (hκ : 0 < κ) (q h : Profile) (n : ℕ) :
    let f := fun y : Fin (n+1) → ℝ => Real.exp (-L y) *
      ∫ x : ℝ, h x * ∏ j, q (x + κ⁻¹ * y j)
    Integrable f ∧ T κ hκ q (n+2) h = (∫ y, f y) / ((2:ℝ)^(n+2) * κ^(2*n+3)) := by
  let f := fun y : Fin (n+1) → ℝ => Real.exp (-L y) *
    ∫ x : ℝ, h x * ∏ j, q (x + κ⁻¹ * y j)
  let p : Fin (n+2) → Profile := Fin.cons h (fun _ : Fin (n+1) => q)
  let g := fun y : Fin (n+1) → ℝ => ∫ x : ℝ, cycleKernel κ p (Fin.cons x ((fun _ => x) + y))
  let c := (2*κ)⁻¹^(n+2)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  obtain ⟨hg, hanchor⟩ := anchor_integral _ (integrable_cycleKernel κ hκ p)
  have htrace : T κ hκ q (n+2) h = ∫ y, g y := by
    rw [T_eq_cycle_integral, integral_mixedCycleKernel_eq_cons]
    exact hanchor
  have eval (y : Fin (n+1) → ℝ) : g (κ⁻¹ • y) = c * f y := by
    simp only [g, p, scaled_cycle_kernel _ _ hκ, integral_const_mul, f, c, mul_assoc]
  have hscaled : Integrable (fun y => c * f y) := by
    simpa only [eval] using (show Integrable g from hg).comp_smul (inv_ne_zero hκ.ne')
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hscaled.const_mul c⁻¹
  · have hd := Measure.integral_comp_inv_smul_of_nonneg volume g hκ.le
    simp only [eval, integral_const_mul, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, smul_eq_mul, ← htrace] at hd
    change T κ hκ q (n+2) h = (∫ y, f y) / _
    calc
      T κ hκ q (n+2) h = (κ^(n+1))⁻¹ * (c * ∫ y, f y) := by
        rw [hd, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hκ.ne'), one_mul]
      _ = _ := by
        rw [show 2*n+3 = (n+1)+(n+2) by omega, pow_add]
        dsimp [c]
        rw [inv_pow, mul_pow]
        ring

/-- The equal-profile rescaled trace identity in manuscript angular coordinates. -/
theorem stage4_rescaled_cycle :
  ∀ (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ),
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y) * F y q κ⁻¹) ∧
    T κ hκ q (n+2) q =
      (∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * F y q κ⁻¹) /
        ((2 : ℝ)^(n+2) * κ^(2*n+3)) := by
  intro κ hκ q n
  exact stage4_mixed_rescaled_cycle κ hκ q q n

end KdV
