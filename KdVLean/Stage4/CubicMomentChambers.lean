import KdVLean.Stage4.CubicCoefficient
import Mathlib.MeasureTheory.Group.Prod

/-! The six strict orderings of 0,y,z, in the two consecutive positive gaps. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Real
namespace KdV.Stage4
abbrev Plane := ℝ × ℝ
def positiveGaps : Set Plane := Ioi 0 ×ˢ Ioi 0
def gapIntegral (f : Plane → ℝ) := ∫ w in positiveGaps, f w

private def ab : Set Plane := {w | 0 < w.1 ∧ w.1 < w.2}
private def ba : Set Plane := {w | 0 < w.2 ∧ w.2 < w.1}
private def az : Set Plane := {w | w.1 < 0 ∧ 0 < w.2}
private theorem mab : MeasurableSet ab :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
private theorem mba : MeasurableSet ba :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
private theorem maz : MeasurableSet az :=
  (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_const measurable_snd)

private theorem off_walls : ∀ᵐ w : Plane, w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1 ≠ w.2 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne x] with y hy hxy
  exact ⟨hx,hy,hxy.symm⟩

theorem six_gap_integral {f : Plane → ℝ} (hi : Integrable f) (he : ∀ z, f (-z) = f z) :
    (∫ z, f z) = 2 * (gapIntegral (fun w => f (w.1,w.1+w.2)) +
      gapIntegral (fun w => f (w.1+w.2,w.1)) + gapIntegral (fun w => f (-w.1,w.2))) := by
  let P (z : Plane) := ab.indicator f z + ba.indicator f z + az.indicator f z
  have hP : Integrable P := ((hi.indicator mab).add (hi.indicator mba)).add (hi.indicator maz)
  have hsplit : f =ᵐ[volume] (fun z => P z + P (-z)) := by
    filter_upwards [off_walls] with z hz
    simp only [P,indicator,ab,ba,az,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg, he]
    obtain ⟨h₁,h₂,h₃⟩ := hz
    rcases lt_or_gt_of_ne h₁ with a|a <;> rcases lt_or_gt_of_ne h₂ with b|b <;>
      rcases lt_or_gt_of_ne h₃ with c|c <;>
      simp_all [neg_lt_neg_iff, a.not_gt, b.not_gt, c.not_gt] <;> linarith
  let ea := MeasurableEquiv.shearAddRight ℝ
  let eb := ea.trans (MeasurableEquiv.prodComm : Plane ≃ᵐ Plane)
  let ec := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have ma : MeasurePreserving ea (volume : Measure Plane) volume := measurePreserving_prod_add volume volume
  have mb : MeasurePreserving eb (volume : Measure Plane) volume := measurePreserving_swap.comp ma
  have mc : MeasurePreserving ec (volume : Measure Plane) volume :=
    (measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  have hA : ea ⁻¹' ab = positiveGaps := by
    ext ⟨u,v⟩; change (0<u ∧ u<u+v) ↔ (0<u ∧ 0<v); simp
  have hB : eb ⁻¹' ba = positiveGaps := by
    ext ⟨u,v⟩; change (0<u ∧ u<u+v) ↔ (0<u ∧ 0<v); simp
  have hC : ec ⁻¹' az = positiveGaps := by
    ext ⟨u,v⟩; change (-u<0 ∧ 0<v) ↔ (0<u ∧ 0<v); simp
  have h : (∫ z, P z) = (∫ w in positiveGaps, f (ea w)) +
      (∫ w in positiveGaps, f (eb w)) + (∫ w in positiveGaps, f (ec w)) := by
    unfold P
    rw [integral_add (f:=fun z => ab.indicator f z + ba.indicator f z) ((hi.indicator mab).add (hi.indicator mba)) (hi.indicator maz),
      integral_add (hi.indicator mab) (hi.indicator mba), integral_indicator mab, integral_indicator mba,
      integral_indicator maz, ← ma.setIntegral_preimage_emb ea.measurableEmbedding f ab,
      ← mb.setIntegral_preimage_emb eb.measurableEmbedding f ba, ← mc.setIntegral_preimage_emb ec.measurableEmbedding f az,
      hA,hB,hC]
  rw [integral_congr_ae hsplit, integral_add hP hP.comp_neg, integral_neg_eq_self, h, two_mul]
  rfl

/-- Positive-gap Laplace moments, with both integrations justified for each monomial. -/
theorem gap_monomial (i j : ℕ) :
    gapIntegral (fun w => Real.exp (-(2*(w.1+w.2)))*w.1^i*w.2^j) =
      ((2:ℝ)⁻¹)^(i+1)*i.factorial * (((2:ℝ)⁻¹)^(j+1)*j.factorial) := by
  have half (k : ℕ) : (∫ t : ℝ in Ioi 0, t^k * Real.exp (-(2*t))) =
      ((2:ℝ)⁻¹)^(k+1)*k.factorial := by
    have h := KdV.stage4_laplace_abs_moment (c:=(2:ℝ)) (by norm_num) k
    rw [integral_comp_abs (f:=fun t => t^k*Real.exp (-(2*t)))] at h
    linarith
  unfold gapIntegral positiveGaps
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  calc
    _ = ∫ w : Plane, (w.1^i*Real.exp (-(2*w.1))) * (w.2^j*Real.exp (-(2*w.2)))
          ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [show -(2*(w.1+w.2)) = -(2*w.1) + -(2*w.2) by ring, Real.exp_add]
      ring
    _ = _ := by rw [integral_prod_mul (fun t : ℝ => t^i*Real.exp (-(2*t))) (fun t : ℝ => t^j*Real.exp (-(2*t))),half,half]

end KdV.Stage4
