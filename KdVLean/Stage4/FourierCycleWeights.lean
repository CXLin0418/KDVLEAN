import KdVLean.Stage4.SourceNotation
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
open KdV KdV.Stage4 MeasureTheory Finset
namespace KdV.Stage4

def cycleWeight {d : ℕ} (κ : ℝ) (ξ : Fin d → ℝ) (p : ℝ) : ℝ :=
  ∏ j : Fin (d+1), ((p-Fin.partialSum ξ j)^2+κ^2)⁻¹
def fourierJ {d : ℕ} (κ : ℝ) (ξ : Fin d → ℝ) : ℝ := ∫ p : ℝ, cycleWeight κ ξ p
def frequencyProduct {d : ℕ} (q : Profile) (ξ : Fin d → ℝ) : ℂ :=
  (∏ i, angularFourierSchwartz (schwartzComplexify q) (ξ i)) *
    angularFourierSchwartz (schwartzComplexify q) (-∑ i, ξ i)

theorem continuous_partialSum {d : ℕ} (i : Fin (d+1)) :
    Continuous (fun ξ : Fin d → ℝ => Fin.partialSum ξ i) := by
  induction i using Fin.inductionOn with
  | zero => simpa only [Fin.partialSum_zero] using (continuous_const (X:=Fin d → ℝ) (y:=(0:ℝ)))
  | succ j h => simp only [Fin.partialSum_succ]; fun_prop (disch := assumption)

theorem continuous_cycleWeight {d : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Continuous (fun z : ℝ × (Fin d → ℝ) => cycleWeight κ z.2 z.1) := by
  refine continuous_finsetProd _ (fun i _ => ?_)
  exact (((continuous_fst.sub ((continuous_partialSum i).comp continuous_snd)).pow 2).add
    (continuous_const (y:=κ^2))).inv₀ (fun z => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hκ)).ne')

theorem cycleWeight_pos {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (ξ : Fin d → ℝ) (p : ℝ) :
    0 < cycleWeight κ ξ p :=
  Finset.prod_pos fun _ _ => by positivity

theorem cycleWeight_le {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (ξ : Fin d → ℝ) (p : ℝ) :
    cycleWeight κ ξ p ≤ (p^2+κ^2)⁻¹ * (κ^2)⁻¹^d := by
  rw [cycleWeight, Fin.prod_univ_succ, Fin.partialSum_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _i : Fin d, (κ^2)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
      exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    _ = _ := by simp

theorem fourierJ_bounds {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (ξ : Fin (n+1) → ℝ) :
    Integrable (cycleWeight κ ξ) ∧ 0 < fourierJ κ ξ ∧ fourierJ κ ξ ≤ Real.pi/κ^(2*n+3) := by
  have hc : Continuous (cycleWeight κ ξ) :=
    (continuous_cycleWeight hκ).comp (continuous_id.prodMk continuous_const)
  have hp := cycleWeight_pos hκ ξ
  have hb := (integrable_resolvent_weight hκ).mul_const ((κ^2)⁻¹^(n+1))
  have hi := hb.mono_nonneg hc.aestronglyMeasurable
    (ae_of_all _ (fun p => (hp p).le)) (ae_of_all _ (cycleWeight_le hκ ξ))
  refine ⟨hi, integral_pos_of_integrable_nonneg_nonzero hc hi (fun p => (hp p).le) (hp 0).ne', ?_⟩
  calc
    _ ≤ _ := integral_mono hi hb (cycleWeight_le hκ ξ)
    _ = _ := by
      rw [integral_mul_const, integral_resolvent_weight κ hκ]
      rw [show 2*n+3 = 1 + 2*(n+1) by omega, pow_add κ 1 _, pow_one, pow_mul κ 2 _, inv_pow]
      field_simp

theorem continuous_frequencyProduct {d : ℕ} (q : Profile) :
    Continuous (frequencyProduct (d:=d) q) := by
  let f := angularFourierSchwartz (schwartzComplexify q)
  exact (continuous_finsetProd _ (fun i _ => f.continuous.comp (continuous_apply i))).mul
    (f.continuous.comp (continuous_finsetSum _ (fun i _ => continuous_apply i)).neg)

theorem frequencyProduct_integrals {d : ℕ} (q : Profile) :
    Integrable (frequencyProduct (d:=d) q) ∧
    (∫ ξ : Fin d → ℝ, ‖frequencyProduct q ξ‖) ≤
      ‖(angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction‖ *
        (∫ x : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) x‖)^d := by
  let f := angularFourierSchwartz (schwartzComplexify q)
  have hb : Integrable (fun ξ : Fin d → ℝ => ‖f.toBoundedContinuousFunction‖ * ∏ i, ‖f (ξ i)‖) :=
    (Integrable.fintype_prod (fun _i : Fin d => (f.integrable (μ:=volume)).norm)).const_mul
      ‖f.toBoundedContinuousFunction‖
  have hd (ξ : Fin d → ℝ) : ‖frequencyProduct q ξ‖ ≤
      ‖f.toBoundedContinuousFunction‖ * ∏ i, ‖f (ξ i)‖ := by
    rw [frequencyProduct, norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.toBoundedContinuousFunction.norm_coe_le_norm _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hi := hb.mono' (continuous_frequencyProduct q).aestronglyMeasurable (ae_of_all _ hd)
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi.norm hb hd
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) x => ‖f x‖)] at hh
  simpa using hh

theorem integrable_fourier_cycle_joint {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (q : Profile) :
    Integrable (fun z : ℝ × (Fin d → ℝ) => (cycleWeight κ z.2 z.1 : ℂ)*frequencyProduct q z.2)
      (volume.prod volume) := by
  refine (((integrable_resolvent_weight hκ).mul_const ((κ^2)⁻¹^d)).mul_prod
    (frequencyProduct_integrals (d:=d) q).1.norm).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_cycleWeight hκ)).mul
      ((continuous_frequencyProduct q).comp continuous_snd)).aestronglyMeasurable
  · filter_upwards [] with z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cycleWeight_pos hκ _ _)]
    exact mul_le_mul_of_nonneg_right (cycleWeight_le hκ _ _) (norm_nonneg _)

theorem integrable_fourierJ_product {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (q : Profile) :
    Integrable (fun ξ : Fin d → ℝ => (fourierJ κ ξ : ℂ)*frequencyProduct q ξ) := by
  have hi := (integrable_fourier_cycle_joint (d:=d) hκ q).integral_prod_right
  simpa only [fourierJ, integral_mul_const, integral_complex_ofReal] using hi

end KdV.Stage4
