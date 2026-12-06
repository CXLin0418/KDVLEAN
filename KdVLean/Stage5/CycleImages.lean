import KdVLean.Stage5.Winding
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The absolutely convergent integer-image expansion of each periodic power trace. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- Lebesgue measure on [0,1) in each cyclic vertex coordinate. -/
abbrev periodCell (ℓ : ℕ) : Measure (Fin ℓ → ℝ) :=
  Measure.pi (fun _ : Fin ℓ => (volume : Measure ℝ).restrict (Ico 0 1))

/-- One term of the image expansion, including every free-kernel normalization. -/
def cycleImage (κ : ℝ) (w : C(UnitAddCircle, ℝ)) {ℓ : ℕ} (m : Fin ℓ → ℤ) (x : Fin ℓ → ℝ) : ℝ :=
  (2 * κ)⁻¹ ^ ℓ * (∏ i, w (x i : UnitAddCircle)) * Real.exp (-κ * imageLength x m)

private theorem product_hasSum (ℓ : ℕ) (f : Fin ℓ → ℤ → ℝ) (g : Fin ℓ → ℝ)
    (hn : ∀ i j, 0 ≤ f i j) (hs : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun m : Fin ℓ → ℤ => ∏ i, f i (m i)) (∏ i, g i) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    let t := fun m : Fin ℓ → ℤ => ∏ i, f i.succ (m i)
    have ht : HasSum t (∏ i : Fin ℓ, g i.succ) :=
      ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hn i.succ) (fun i => hs i.succ)
    have ht₀ : 0 ≤ t := fun m => Finset.prod_nonneg (fun i _ => hn i.succ (m i))
    have hpair : Summable (fun v : ℤ × (Fin ℓ → ℤ) => f 0 v.1 * t v.2) :=
      (hs 0).summable.mul_of_nonneg ht.summable (hn 0) ht₀
    have hp := (hs 0).mul ht hpair
    apply ((Fin.consEquiv (fun _ : Fin (ℓ + 1) => ℤ)).hasSum_iff).mp
    simpa only [Function.comp_def, t, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using hp

private theorem image_as_product (κ : ℝ) (w : C(UnitAddCircle, ℝ)) {ℓ : ℕ} (m : Fin ℓ → ℤ) (x : Fin ℓ → ℝ) :
    cycleImage κ w m x = (∏ i, w (x i : UnitAddCircle)) *
      ∏ i, freeKernel κ (x i - x (finRotate ℓ i) + (m i : ℝ)) := by
  simp only [cycleImage, imageLength, freeKernel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum, Real.exp_sum]
  ring

theorem cycle_images_pointwise : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (ℓ : ℕ) (x : Fin ℓ → ℝ),
    HasSum (fun m : Fin ℓ → ℤ => cycleImage κ w m x)
      (∏ i, w (x i : UnitAddCircle) * greenValue κ ((x i - x (finRotate ℓ i) : ℝ) : UnitAddCircle)) := by
  intro κ hκ w ℓ x
  let a := fun i => x i - x (finRotate ℓ i)
  have he (i : Fin ℓ) : HasSum (fun k : ℤ => freeKernel κ (a i + k)) (greenValue κ (a i : UnitAddCircle)) :=
    Complex.reCLM.hasSum (periodicGreen_hasSum κ hκ (a i))
  have hp := product_hasSum ℓ _ _ (fun i j => (show 0 ≤ freeKernel κ (a i + j) by unfold freeKernel; positivity)) he
  simpa only [image_as_product, Finset.prod_mul_distrib, a] using hp.mul_left (∏ i, w (x i : UnitAddCircle))

private theorem continuous_image (κ : ℝ) (w : C(UnitAddCircle, ℝ)) {ℓ : ℕ} (m : Fin ℓ → ℤ) :
    Continuous (cycleImage κ w m) := by
  unfold cycleImage imageLength
  fun_prop (disch := positivity)

private theorem image_integrable (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) {ℓ : ℕ} (m : Fin ℓ → ℤ) :
    Integrable (cycleImage κ w m) (periodCell ℓ) := by
  apply Integrable.of_bound (continuous_image κ w m).aestronglyMeasurable ((2 * κ)⁻¹ ^ ℓ * ‖w‖ ^ ℓ)
  refine ae_of_all _ fun x => ?_
  have hL : 0 ≤ imageLength x m := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have he : Real.exp (-κ * imageLength x m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hL)
  have hw : (∏ i, ‖w (x i : UnitAddCircle)‖) ≤ ‖w‖ ^ ℓ := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (w (x i : UnitAddCircle)))
      (fun i _ => w.norm_coe_le_norm (x i : UnitAddCircle))
  simp only [cycleImage, norm_mul, norm_prod, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * κ)⁻¹ ^ ℓ),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (by positivity) he).trans (mul_le_mul_of_nonneg_left hw (by positivity))

theorem cycle_images_absolute : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (ℓ : ℕ),
    (∀ m : Fin ℓ → ℤ, Integrable (cycleImage κ w m) (periodCell ℓ)) ∧
    Summable (fun m : Fin ℓ → ℤ => ∫ x, |cycleImage κ w m x| ∂periodCell ℓ) := by
  intro κ hκ w ℓ
  refine ⟨image_integrable κ hκ w, ?_⟩
  let v : C(UnitAddCircle, ℝ) := ⟨fun z => |w z|, w.continuous.abs⟩
  have hv (m : Fin ℓ → ℤ) (x : Fin ℓ → ℝ) : |cycleImage κ w m x| = cycleImage κ v m x := by
    simp only [cycleImage, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * κ)⁻¹ ^ ℓ),
      abs_of_nonneg (Real.exp_pos _).le, Finset.abs_prod]
    rfl
  let C := (‖w‖ * ‖periodicGreen κ‖) ^ ℓ
  have hpoint (F : Finset (Fin ℓ → ℤ)) (x : Fin ℓ → ℝ) :
      (∑ m ∈ F, |cycleImage κ w m x|) ≤ C := by
    have hs := cycle_images_pointwise κ hκ v ℓ x
    simp_rw [hv]
    refine ((hs.summable.sum_le_tsum F (fun m _ => hv m x ▸ abs_nonneg _)).trans_eq hs.tsum_eq).trans ?_
    have hg (z : UnitAddCircle) : ‖greenValue κ z‖ ≤ ‖periodicGreen κ‖ :=
      (Complex.abs_re_le_norm _).trans ((periodicGreen κ).norm_coe_le_norm z)
    calc
      _ ≤ ‖∏ i, v (x i : UnitAddCircle) * greenValue κ ((x i - x (finRotate ℓ i) : ℝ) : UnitAddCircle)‖ := le_abs_self _
      _ ≤ C := by
        rw [norm_prod]
        dsimp only [C]
        rw [show (‖w‖ * ‖periodicGreen κ‖) ^ ℓ = ∏ _ : Fin ℓ, (‖w‖ * ‖periodicGreen κ‖) by simp]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_mul]
        exact mul_le_mul (by simpa [v] using w.norm_coe_le_norm (x i : UnitAddCircle)) (hg _) (norm_nonneg _) (norm_nonneg _)
  apply summable_of_sum_le (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (c := ∫ _ : Fin ℓ → ℝ, C ∂periodCell ℓ)
  intro F
  rw [← integral_finsetSum F (fun m _ => (image_integrable κ hκ w m).abs)]
  exact integral_mono (integrable_finsetSum _ (fun m _ => (image_integrable κ hκ w m).abs))
    (integrable_const _) (hpoint F)

private theorem cell_to_torus (ℓ : ℕ) : MeasurePreserving
    (fun (x : Fin ℓ → ℝ) (i : Fin ℓ) => (x i : UnitAddCircle)) (periodCell ℓ) (torusProduct ℓ) := by
  have hone : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  have h : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ico 0 1)) AddCircle.haarAddCircle := by
    rw [← hone, restrict_Ico_eq_restrict_Ioc]
    simpa using UnitAddCircle.measurePreserving_mk 0
  exact measurePreserving_pi _ _ (fun _ => h)

private theorem on_torus (κ : ℝ) (w : C(UnitAddCircle, ℝ)) (n : ℕ) (z : Fin (n + 2) → UnitAddCircle) :
    lastCycle κ w w n z = ∏ i, w (z i) * greenValue κ (z i - z (finRotate (n + 2) i)) := by
  have hw : (Fin.snoc (fun _ : Fin (n + 1) => w) w : Fin (n + 2) → C(UnitAddCircle, ℝ)) = fun _ => w := by
    funext i
    cases i using Fin.lastCases <;> simp
  simp only [lastCycle, markedCycle, hw, Bool.false_eq_true, ite_false, mul_comm]

theorem cycleIntegral_images : ∀ (κ : ℝ), 0 < κ → ∀ (w : C(UnitAddCircle, ℝ)) (n : ℕ),
    HasSum (fun m : Fin (n + 2) → ℤ => ∫ x, cycleImage κ w m x ∂periodCell (n + 2)) (cycleIntegral κ w w n) := by
  intro κ hκ w n
  obtain ⟨hi, hs⟩ := cycle_images_absolute κ hκ w (n + 2)
  have h := hasSum_integral_of_summable_integral_norm hi (by simpa only [Real.norm_eq_abs] using hs)
  have he (x : Fin (n + 2) → ℝ) : (∑' m, cycleImage κ w m x) = lastCycle κ w w n (fun i => (x i : UnitAddCircle)) := by
    simpa only [on_torus, AddCircle.coe_sub] using (cycle_images_pointwise κ hκ w _ x).tsum_eq
  simp_rw [he] at h
  have hm := cell_to_torus (n + 2)
  have hmeas : Continuous (lastCycle κ w w n) := by
    simp_rw [show lastCycle κ w w n = _ from funext (on_torus κ w n)]
    unfold greenValue
    fun_prop
  have heq := integral_map (μ := periodCell (n + 2)) hm.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [hm.map_eq] at heq
  rw [cycleIntegral, heq]
  exact h

theorem trace_cycle_images (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) : powerTrace κ hκ n (toSobolev (-1) q) =
    ((∑' m : Fin (n + 2) → ℤ, ∫ x, cycleImage κ q.toContinuousMap m x ∂periodCell (n + 2) : ℝ) : ℂ) := by
  change mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) q) = _
  rw [mixedTrace_eq_cycleIntegral, (cycleIntegral_images κ hκ q.toContinuousMap n).tsum_eq]

end KdV.Stage5
