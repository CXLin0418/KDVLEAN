import KdVLean.Stage5.KernelJump
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Measure and symmetry of finite periodic cycles with differentiated edges. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- Each true marker differentiates that outgoing Green factor in its argument. -/
def markedCycle (κ : ℝ) {ℓ : ℕ} (d : Fin ℓ → Bool) (p : Fin ℓ → C(UnitAddCircle, ℝ))
    (x : Fin ℓ → UnitAddCircle) : ℝ :=
  ∏ i, (if d i then greenSlope κ (x i - x (finRotate ℓ i)) else greenValue κ (x i - x (finRotate ℓ i))) * p i (x i)

theorem greenSlope_odd : ∀ (κ : ℝ), 0 < κ → Function.Odd (greenSlope κ) := by
  intro κ hκ z
  let f := fun t : ℝ => greenValue κ (z + (t : UnitAddCircle))
  have he : (fun t : ℝ => greenValue κ (-z + (t : UnitAddCircle))) = fun t : ℝ => f (-t) := by
    funext t
    dsimp only [f]
    rw [AddCircle.coe_neg, show -z + (t : UnitAddCircle) = -(z + -(t : UnitAddCircle)) by abel]
    exact congrArg Complex.re (periodicGreen_even κ hκ _)
  change deriv _ 0 = -deriv f 0
  rw [he, deriv_comp_neg, neg_zero]

theorem measurable_greenSlope (κ : ℝ) : Measurable (greenSlope κ) := by
  let f := fun (z : UnitAddCircle) (t : ℝ) => greenValue κ (z + (t : UnitAddCircle))
  have hf : Continuous f.uncurry := (Complex.continuous_re.comp (periodicGreen κ).continuous).comp
    (continuous_fst.add ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  exact (measurable_deriv_with_param hf).comp (measurable_id.prodMk measurable_const)

private theorem value_bdd (κ : ℝ) (z : UnitAddCircle) : ‖greenValue κ z‖ ≤ ‖periodicGreen κ‖ :=
  (Complex.abs_re_le_norm _).trans ((periodicGreen κ).norm_coe_le_norm z)

private theorem slope_bdd (κ : ℝ) (hκ : 0 < κ) (z : UnitAddCircle) :
    ‖greenSlope κ z‖ ≤ κ * ‖periodicGreen κ‖ := by
  by_cases hz : z = 0
  · subst z
    have ho := greenSlope_odd κ hκ 0
    rw [neg_zero] at ho
    rw [show greenSlope κ 0 = 0 by linarith, norm_zero]
    positivity
  · exact (periodicGreen_off_cusp κ hκ z hz).2.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (value_bdd κ z)) hκ.le)

theorem markedCycle_integrable : ∀ (κ : ℝ), 0 < κ → ∀ {ℓ : ℕ} (d : Fin ℓ → Bool) (p : Fin ℓ → C(UnitAddCircle, ℝ)),
    Integrable (markedCycle κ d p) (torusProduct ℓ) := by
  intro κ hκ ℓ d p
  let edge (i : Fin ℓ) := if d i then greenSlope κ else greenValue κ
  have hm (i : Fin ℓ) : Measurable (edge i) := by
    dsimp [edge]
    split
    · exact measurable_greenSlope κ
    · exact (Complex.continuous_re.comp (periodicGreen κ).continuous).measurable
  let C := max (κ * ‖periodicGreen κ‖) ‖periodicGreen κ‖
  have hb (i : Fin ℓ) (z : UnitAddCircle) : ‖edge i z‖ ≤ C := by
    dsimp [edge]
    split
    · exact (slope_bdd κ hκ z).trans (le_max_left _ _)
    · exact (value_bdd κ z).trans (le_max_right _ _)
  have eqn (x : Fin ℓ → UnitAddCircle) : markedCycle κ d p x =
      ∏ i, edge i (x i - x (finRotate ℓ i)) * p i (x i) := by
    unfold markedCycle
    apply Finset.prod_congr rfl
    intro i _
    cases hi : d i <;> simp [edge, hi]
  simp_rw [show markedCycle κ d p = _ from funext eqn]
  refine (integrable_const (μ := torusProduct ℓ) (∏ i, C * ‖p i‖)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (Finset.measurable_prod _ (fun i _ =>
      ((hm i).comp ((measurable_pi_apply i).sub (measurable_pi_apply (finRotate ℓ i)))).mul
        ((p i).continuous.measurable.comp (measurable_pi_apply i)))).aestronglyMeasurable
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_mul _ _).le.trans
      (mul_le_mul (hb _ _) ((p i).norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (le_max_right _ _)))

theorem periodic_cycle_relabel {ℓ : ℕ} (f : (Fin ℓ → UnitAddCircle) → ℝ) (e : Equiv.Perm (Fin ℓ)) :
    (∫ x, f (fun i => x (e i)) ∂torusProduct ℓ) = ∫ x, f x ∂torusProduct ℓ := by
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin ℓ => AddCircle.haarAddCircle (T := (1 : ℝ))) e.symm).integral_comp' f
  have he (x : Fin ℓ → UnitAddCircle) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin ℓ => UnitAddCircle) e.symm x = fun i => x (e i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa [he] using hm

theorem periodic_cycle_coordinate_inner (n : ℕ) (i : Fin (n + 1)) (f : (Fin (n + 1) → UnitAddCircle) → ℝ) :
    Integrable f (torusProduct (n + 1)) →
    (∫ x, f x ∂torusProduct (n + 1)) =
      ∫ v, ∫ a, f (i.insertNth a v) ∂AddCircle.haarAddCircle ∂torusProduct n := by
  intro hf
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => AddCircle.haarAddCircle (T := (1 : ℝ))) i).symm
  have hi := hm.integrable_comp_of_integrable hf
  rw [← hm.integral_comp' f]
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.comp_def] using integral_prod_symm _ hi

private theorem torusOuter {ℓ : ℕ} : OuterMeasureClass (Measure (Fin ℓ → UnitAddCircle)) (Fin ℓ → UnitAddCircle) :=
  inferInstance

theorem periodic_coordinate_diagonal_null : ∀ {ℓ : ℕ} (i j : Fin ℓ), i ≠ j →
    Filter.Eventually (fun x : Fin ℓ → UnitAddCircle => x i ≠ x j) (@ae _ _ _ (@torusOuter ℓ) (torusProduct ℓ)) := by
  intro ℓ i j hij
  cases ℓ with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
    have heq : MeasurableSet {p : UnitAddCircle × (Fin n → UnitAddCircle) | p.1 = p.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hset : MeasurableSet {p : UnitAddCircle × (Fin n → UnitAddCircle) | p.1 ≠ p.2 k} := heq.compl
    have hμ : μ = (volume : Measure UnitAddCircle) := by
      simpa [μ] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
    have : NullSingletonClass μ := by
      rw [hμ]
      constructor
      intro z
      let e := AddCircle.equivIoc (1 : ℝ) 0
      have he := (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).measure_preimage (measurableSet_singleton (e z)).nullMeasurableSet
      change volume (e ⁻¹' {e z}) = _ at he
      rw [show e ⁻¹' {e z} = {z} by ext y; exact e.injective.eq_iff] at he
      exact he.trans (by simp [Measure.comap_apply _ Subtype.val_injective (fun _ => measurableSet_Ioc.subtype_image)])
    have hp : ∀ᵐ p ∂μ.prod (torusProduct n), p.1 ≠ p.2 k := by
      apply (Measure.ae_prod_iff_ae_ae hset).mpr
      refine ae_of_all _ fun z => ?_
      exact (measurePreserving_eval (fun _ : Fin n => μ) k).quasiMeasurePreserving.ae
        ((μ.ae_ne z).mono fun _ h => h.symm)
    have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
    exact hm.quasiMeasurePreserving.ae hp

end KdV.Stage5
