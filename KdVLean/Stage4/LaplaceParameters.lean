import KdVLean.Stage4.LaplaceGeometry
import KdVLean.Stage4.CubicSimplex
import KdVLean.Stage4.CycleMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set Real
namespace KdV.Stage4

def baryWeight (a b c : ℝ) (t : ℝ×ℝ) := (1-t.1-t.2)*a+t.1*b+t.2*c

theorem baryWeight_pos {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    {t : ℝ×ℝ} (ht : t ∈ cubicSimplex) : 0 < baryWeight a b c t := by
  obtain ⟨h₁,h₂,hs⟩ := ht
  have h₀ : 0≤1-t.1-t.2 := by linarith
  rcases h₁.eq_or_lt with h|h
  · rcases h₂.eq_or_lt with k|k
    · simp [baryWeight,← h,← k,ha]
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h₀ ha.le) (mul_nonneg h₁ hb.le)) (mul_pos k hc)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg h₀ ha.le) (mul_pos h hb)) (mul_nonneg h₂ hc.le)

private def expTriple (w : Fin 3 → ℝ) (u : Triple) := ∏ i : Fin 3, exp (-w i*u i)

private theorem orthant_expTriple {w : Fin 3 → ℝ} (hw : ∀ i, 0<w i) :
    IntegrableOn (expTriple w) laplaceOrthant ∧ (∫ u in laplaceOrthant, expTriple w u) = ∏ i, (w i)⁻¹ := by
  have hi (i : Fin 3) : IntegrableOn (fun x : ℝ => exp (-w i*x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hw i)) 0)
  have h1 (i : Fin 3) : (∫ x : ℝ in Ici 0, exp (-w i*x)) = (w i)⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr (hw i))]
    simp
  unfold laplaceOrthant IntegrableOn expTriple
  change Integrable _ ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _) ∧
    (∫ u, _ ∂(Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _) = _
  rw [Measure.restrict_pi_pi]
  exact ⟨Integrable.fintype_prod hi, (integral_fintype_prod_eq_prod (fun i x => exp (-w i*x))).trans (Finset.prod_congr rfl fun i _ => h1 i)⟩

private def tripleSlab : Triple ≃ᵐ ℝ×(ℝ×ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem mp_tripleSlab : MeasurePreserving tripleSlab :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem feynman_parameters {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a*b*c)⁻¹ = 2*∫ t in cubicSimplex, ((baryWeight a b c t)^3)⁻¹ := by
  let w : Fin 3 → ℝ := ![a,b,c]
  obtain ⟨hi,hh⟩ := orthant_expTriple (w:=w) (by intro i; fin_cases i <;> assumption)
  have hn : laplaceOrthant \ {(0:Triple)} =ᵐ[volume] laplaceOrthant := by
    filter_upwards [volume.ae_ne (0:Triple)] with x hx
    simp [hx]
  have him := integral_image_eq_integral_abs_det_fderiv_smul (μ:=volume) measurable_laplaceDomain
    (fun x _ => (hasFDerivAt_laplace x).hasFDerivWithinAt) laplace_injective (expTriple w)
  have himI := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ:=volume) measurable_laplaceDomain
    (fun x _ => (hasFDerivAt_laplace x).hasFDerivWithinAt) laplace_injective (expTriple w)
  rw [laplace_image,Measure.restrict_congr_set hn] at him
  rw [laplace_image,IntegrableOn,Measure.restrict_congr_set hn] at himI
  let G (u : Triple) := |(laplaceDerivative u).det| • expTriple w (laplaceMap u)
  let E := tripleSlab.symm
  have pre : E ⁻¹' laplaceDomain = Ioi (0:ℝ) ×ˢ cubicSimplex := by
    ext z; rfl
  have hGI := (mp_tripleSlab.symm.integrableOn_comp_preimage E.measurableEmbedding).mpr (himI.mp hi)
  have hGE := mp_tripleSlab.symm.setIntegral_preimage_emb E.measurableEmbedding G laplaceDomain
  rw [pre,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hGI
  rw [pre,Measure.volume_eq_prod,← Measure.prod_restrict] at hGE
  change Integrable (fun z : ℝ×(ℝ×ℝ) => G (E z)) _ at hGI
  rw [integral_prod_symm (fun z : ℝ×(ℝ×ℝ) => G (E z)) hGI] at hGE
  have hval (r : ℝ) (t : ℝ×ℝ) : G (E (r,t)) = r^2*exp (-(baryWeight a b c t*r)) := by
    dsimp only [G]
    rw [det_laplaceDerivative,abs_of_nonneg (sq_nonneg _),smul_eq_mul]
    change r^2 * ∏ i : Fin 3, exp (-w i*laplaceMap (E (r,t)) i) = _
    simp only [Fin.prod_univ_succ,Fin.isValue,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Finset.univ_eq_empty,
      Finset.prod_empty,mul_one,← exp_add]
    congr 2
    change -(a)*(r*(1-t.1-t.2)) + (-(b)*(r*t.1) + -(c)*(r*t.2)) = _
    unfold baryWeight; ring
  have hrad (t : ℝ×ℝ) (ht : t∈cubicSimplex) :
      (∫ r : ℝ in Ioi 0, G (E (r,t))) = 2*((baryWeight a b c t)^3)⁻¹ := by
    simp_rw [hval]
    let A := baryWeight a b c t
    have hh := KdV.stage4_laplace_abs_moment (c:=A) (baryWeight_pos ha hb hc ht) 2
    rw [integral_comp_abs (f:=fun r => r^2*exp (-(A*r)))] at hh
    norm_num [Nat.factorial,inv_pow] at hh
    change (∫ r : ℝ in Ioi 0, r^2*exp (-(A*r))) = _
    linarith
  calc
    _ = ∫ u in laplaceOrthant, expTriple w u := by rw [hh]; simp [w,Fin.prod_univ_succ]; ring
    _ = ∫ u in laplaceDomain, G u := him
    _ = ∫ t in cubicSimplex, ∫ r : ℝ in Ioi 0, G (E (r,t)) := hGE.symm
    _ = ∫ t in cubicSimplex, 2*((baryWeight a b c t)^3)⁻¹ :=
      setIntegral_congr_fun closed_cubicSimplex.measurableSet hrad
    _ = _ := integral_const_mul _ _

end KdV.Stage4
