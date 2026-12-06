import KdVLean.Stage4.ZeroSumFourierProduct
import KdVLean.Stage4.CubicMomentChambers
import KdVLean.AlphaHighEnergyRemainder

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
namespace KdV.Stage4

def tri {𝕜 : Type*} [RCLike 𝕜] (f g h : ℝ→𝕜) (z : ℝ×ℝ) := f z.1*g z.2*h (-(z.1+z.2))

private def flip23 : (ℝ×ℝ) ≃ᵐ ℝ×ℝ :=
  (MeasurableEquiv.shearAddRight ℝ).trans ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
private theorem mp_flip23 : MeasurePreserving flip23 :=
  ((MeasurePreserving.id volume).prod (measurePreserving_neg (volume : Measure ℝ))).comp
    (measurePreserving_prod_add volume volume)

theorem tri_swap12 {𝕜 : Type*} [RCLike 𝕜] (f g h : ℝ→𝕜) :
    (∫ z, tri f g h z) = ∫ z, tri g f h z := by
  have mp : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ ℝ×ℝ) := measurePreserving_swap
  rw [← mp.integral_comp' (tri f g h)]
  congr 1; funext z
  change f z.2*g z.1*h (-(z.2+z.1)) = _
  simp [tri,add_comm,mul_comm]

theorem tri_swap23 {𝕜 : Type*} [RCLike 𝕜] (f g h : ℝ→𝕜) :
    (∫ z, tri f g h z) = ∫ z, tri f h g z := by
  rw [← mp_flip23.integral_comp' (tri f g h)]
  congr 1; funext z
  change f z.1*g (-(z.1+z.2))*h (-(z.1 + -(z.1+z.2))) = _
  simp [tri,mul_comm,mul_left_comm,mul_assoc]

theorem tri_integrable_swap12 {𝕜 : Type*} [RCLike 𝕜] (f g h : ℝ→𝕜) :
    Integrable (tri f g h) ↔ Integrable (tri g f h) := by
  have mp : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ ℝ×ℝ) := measurePreserving_swap
  rw [← mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
  apply integrable_congr; filter_upwards [] with z
  change f z.2*g z.1*h (-(z.2+z.1)) = _
  simp [tri,add_comm,mul_comm]

theorem tri_integrable_swap23 {𝕜 : Type*} [RCLike 𝕜] (f g h : ℝ→𝕜) :
    Integrable (tri f g h) ↔ Integrable (tri f h g) := by
  rw [← mp_flip23.integrable_comp_emb flip23.measurableEmbedding]
  apply integrable_congr; filter_upwards [] with z
  change f z.1*g (-(z.1+z.2))*h (-(z.1 + -(z.1+z.2))) = _
  simp [tri,mul_comm,mul_left_comm,mul_assoc]

theorem tri_integrable {𝕜 : Type*} [RCLike 𝕜] {f g h : ℝ→𝕜} (hf : Integrable f) (hg : Integrable g)
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) {B : ℝ} (hb : ∀ x, ‖h x‖≤B) :
    Integrable (tri f g h) := by
  have hi := (hf.norm.mul_prod hg.norm).mul_const B
  exact hi.mono' (show Continuous (tri f g h) by unfold tri; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun z => by simp only [tri,norm_mul]; gcongr; apply hb)

theorem cubic_cauchy_schwarz {u v : ℝ→ℝ} (hu : ∀ x, 0≤u x) (hv : ∀ x, 0≤v x)
    (hu2 : MemLp u 2 volume) (hv2 : MemLp v 2 volume) :
    (∫ x, u x*v x) ≤ sqrt (∫ x,u x^2)*sqrt (∫ x,v x^2) := by
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using
    (integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) (f:=u) (g:=v)
      (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ hu) (ae_of_all _ hv)
      (by simpa using hu2) (by simpa using hv2))

theorem tri_pair_bound {f g : ℝ→ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0≤f x) (hg : ∀ x, 0≤g x) (hif : Integrable f) (hig : MemLp g 2 volume) :
    Integrable (tri f g g) ∧ (∫ z,tri f g g z) ≤ (∫ x,f x)*(∫ x,g x^2) := by
  let E (x : ℝ) := MeasurableEquiv.subLeft (-x)
  have hE (x : ℝ) : MeasurePreserving (E x) (volume : Measure ℝ) volume := volume.measurePreserving_sub_left (-x)
  have hr (x : ℝ) : MemLp (fun y => g (-(x+y))) 2 volume := by
    have hh := hig.comp_measurePreserving (hE x)
    change MemLp (fun y => g (-x-y)) 2 volume at hh
    simpa [neg_add,sub_eq_add_neg,add_comm] using hh
  have hi (x : ℝ) : Integrable (fun y => g y*g (-(x+y))) := hig.integrable_mul (hr x)
  have hQ (x : ℝ) : (∫ y : ℝ, g (-(x+y))^2) = ∫ y : ℝ,g y^2 := by
    have hh := (hE x).integral_comp' (fun y => g y^2)
    change (∫ y : ℝ, g (-x-y)^2) = _ at hh
    simpa [neg_add,sub_eq_add_neg,add_comm] using hh
  have hbound (x : ℝ) : (∫ y, g y*g (-(x+y))) ≤ ∫ y,g y^2 := by
    have hh := cubic_cauchy_schwarz hg (fun y => hg (-(x+y))) hig (hr x)
    rwa [hQ,Real.mul_self_sqrt (integral_nonneg fun y => sq_nonneg _)] at hh
  have hpoint (x : ℝ) : (∫ y, tri f g g (x,y)) = f x * ∫ y, g y*g (-(x+y)) := by
    simp [tri,mul_assoc,integral_const_mul]
  have hpos (z : ℝ×ℝ) : 0 ≤ tri f g g z := mul_nonneg (mul_nonneg (hf _) (hg _)) (hg _)
  have ht : Continuous (tri f g g) := by unfold tri; fun_prop
  have hj : Integrable (tri f g g) (volume.prod volume) := by
    refine (integrable_prod_iff ht.aestronglyMeasurable).2 ⟨ae_of_all _ (fun x => ?_),?_⟩
    · simpa only [tri,mul_assoc] using (hi x).const_mul (f x)
    · have hnorm (x y : ℝ) : ‖tri f g g (x,y)‖ = tri f g g (x,y) := Real.norm_of_nonneg (hpos _)
      simp_rw [hnorm]
      exact (hif.mul_const _).mono_nonneg ht.aestronglyMeasurable.integral_prod_right'
        (ae_of_all _ fun x => integral_nonneg fun y => hpos _) (ae_of_all _ fun x => by rw [hpoint]; exact mul_le_mul_of_nonneg_left (hbound x) (hf x))
  refine ⟨hj,?_⟩
  rw [Measure.volume_eq_prod,integral_prod _ hj,← integral_mul_const]
  exact integral_mono hj.integral_prod_left (hif.mul_const _) (fun x => by rw [hpoint]; exact mul_le_mul_of_nonneg_left (hbound x) (hf x))

end KdV.Stage4
