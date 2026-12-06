import KdVLean.Stage5.CycleComparison
import KdVLean.Stage4.CycleTaylor

/-! Differentiating the shifted vertex factors in the one-period integral. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped ContDiff
namespace KdV.Stage5

/-- One differentiated product over the period, retaining the undifferentiated anchor. -/
def shiftedSpatialTerm {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ) (a : Fin d → ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, q.pullback x * ∏ i, iteratedDeriv (a i) q.pullback (x + h * y i)

/-- The multinomial expression for the kth derivative in the displacement parameter. -/
def shiftedTaylorSum {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ piAntidiag univ k, (Nat.multinomial univ a : ℝ) *
    (∏ i, y i ^ a i) * shiftedSpatialTerm y q h a

private abbrev unitCell : Measure ℝ := volume.restrict (Set.Ico 0 1)

private def spatialIntegrand {d : ℕ} (y : Fin d → ℝ) (q : Profile) (a : Fin d → ℕ) (t x : ℝ) :=
  q.pullback x * ∏ i, iteratedDeriv (a i) q.pullback (x + t * y i)

private def derivativeProductBound {d : ℕ} (q : Profile) (a : Fin d → ℕ) :=
  ‖q.toContinuousMap‖ * ∏ i, ‖(q.spatialDeriv (a i)).toContinuousMap‖

private theorem continuous_spatialIntegrand {d : ℕ} (y : Fin d → ℝ) (q : Profile) (a : Fin d → ℕ) (t : ℝ) :
    Continuous (spatialIntegrand y q a t) := by
  apply q.smooth.continuous.mul
  apply continuous_finsetProd
  intro i _
  exact ((contDiff_infty.mp q.smooth (a i)).continuous_iteratedDeriv' (a i)).comp
    (continuous_id.add continuous_const)

private theorem norm_spatialIntegrand_le {d : ℕ} (y : Fin d → ℝ) (q : Profile) (a : Fin d → ℕ) (t x : ℝ) :
    ‖spatialIntegrand y q a t x‖ ≤ derivativeProductBound q a := by
  rw [spatialIntegrand, norm_mul, norm_prod]
  apply mul_le_mul (q.toContinuousMap.norm_coe_le_norm (x : UnitAddCircle)) _
    (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  exact (q.spatialDeriv (a i)).toContinuousMap.norm_coe_le_norm ((x + t * y i : ℝ) : UnitAddCircle)

private theorem integrable_spatialIntegrand {d : ℕ} (y : Fin d → ℝ) (q : Profile) (a : Fin d → ℕ) (t : ℝ) :
    Integrable (spatialIntegrand y q a t) unitCell :=
  (integrableOn_const (C := derivativeProductBound q a) (by simp : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤)).mono'
    (continuous_spatialIntegrand y q a t).aestronglyMeasurable (ae_of_all _ (norm_spatialIntegrand_le y q a t))

private theorem hasDerivAt_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t x : ℝ) :
    HasDerivAt (fun h => spatialIntegrand y q a h x)
      (∑ j, y j * spatialIntegrand y q (Function.update a j (a j+1)) t x) t := by
  classical
  let g := fun (i : Fin n) (r : ℕ) (v : ℝ) => iteratedDeriv r q.pullback (x+v*y i)
  have hg (i : Fin n) : HasDerivAt (g i (a i)) (g i (a i+1) t * y i) t := by
    have hbase : HasDerivAt (iteratedDeriv (a i) q.pullback)
        (iteratedDeriv (a i + 1) q.pullback (x + t * y i)) (x + t * y i) := by
      rw [iteratedDeriv_succ]
      exact (((q.spatialDeriv (a i)).smooth.differentiable (by simp)) _).hasDerivAt
    have hinner := ((hasDerivAt_id t).mul_const (y i)).const_add x
    simpa only [g, id_eq, Function.comp_def, one_mul] using hbase.comp t hinner
  have hprod := (HasDerivAt.fun_finsetProd (u := univ) (f := fun i => g i (a i)) (fun i _ => hg i)).const_mul (q.pullback x)
  have hf (j : Fin n) : (∏ i, g i (Function.update a j (a j+1) i) t) =
      (∏ i ∈ univ.erase j, g i (a i) t) * g j (a j+1) t := by
    rw [← prod_erase_mul univ _ (mem_univ j)]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp [(mem_erase.mp hi).1]
    · simp
  convert hprod using 1
  · rfl
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change y j * (q.pullback x * ∏ i, g i (Function.update a j (a j+1) i) t) = _
  rw [hf]
  simp only [smul_eq_mul]
  ring

theorem shiftedSpatialTerm_derivative : ∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile) (a : Fin d → ℕ) (h : ℝ),
    HasDerivAt (fun t => shiftedSpatialTerm y q t a)
      (∑ j, y j * shiftedSpatialTerm y q h (Function.update a j (a j + 1))) h := by
  intro d y q a h
  classical
  let inc := fun j => Function.update a j (a j + 1)
  let D := fun t x : ℝ => ∑ j, y j * spatialIntegrand y q (inc j) t x
  let C := ∑ j, ‖y j‖ * derivativeProductBound q (inc j)
  have hD (t : ℝ) : Continuous (D t) := continuous_finsetSum _
    (fun j _ => continuous_const.mul (continuous_spatialIntegrand y q (inc j) t))
  have hb (x t : ℝ) : ‖D t x‖ ≤ C := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_spatialIntegrand_le y q (inc j) t x) (norm_nonneg _))
  have hi : Integrable (fun _ : ℝ => C) unitCell := integrableOn_const (by simp)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := unitCell) (F := spatialIntegrand y q a) (F' := D) (x₀ := h) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => (continuous_spatialIntegrand y q a t).aestronglyMeasurable)
    (integrable_spatialIntegrand y q a h) (hD h).aestronglyMeasurable
    (ae_of_all _ fun x t _ => hb x t) hi (ae_of_all _ fun x t _ => hasDerivAt_spatialIntegrand y q a t x)).2
  have he : (∫ x, D h x ∂unitCell) = ∑ j, y j * shiftedSpatialTerm y q h (inc j) := by
    simp only [D, integral_finsetSum _ (fun j _ => (integrable_spatialIntegrand y q (inc j) h).const_mul (y j)),
      integral_const_mul]
    rfl
  rw [he] at hdiff
  exact hdiff

/-- A finite coefficient array acts on the signed spatial integrals by a finite sum. -/
private def cycleJet {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ) :
    AddMonoidAlgebra ℝ (Fin d → ℕ) →+ ℝ :=
  (Finsupp.linearCombination ℝ (shiftedSpatialTerm y q h)).toAddMonoidHom.comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma cycleJet_single {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ)
    (a : Fin d → ℕ) (r : ℝ) :
    cycleJet y q h (AddMonoidAlgebra.single a r) = r * shiftedSpatialTerm y q h a := by
  exact Finsupp.linearCombination_single ℝ r a

/-- Each formal variable shifts one derivative order. Its coefficient is the signed velocity yᵢ. -/
private def cycleStep {d : ℕ} (y : Fin d → ℝ) : AddMonoidAlgebra ℝ (Fin d → ℕ) :=
  ∑ i, AddMonoidAlgebra.single (Pi.single i 1) (y i)

private lemma add_unitIndex {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    a + Pi.single i 1 = Function.update a i (a i+1) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

private lemma hasDerivAt_cycleJet {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ)
    (A : AddMonoidAlgebra ℝ (Fin d → ℕ)) :
    HasDerivAt (fun t => cycleJet y q t A) (cycleJet y q h (A*cycleStep y)) h := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simpa using hasDerivAt_const h (0:ℝ)
  | add A B hA hB =>
    simpa only [map_add, add_mul] using hA.fun_add hB
  | single a r =>
    have hd := (shiftedSpatialTerm_derivative d y q a h).const_mul r
    simpa only [cycleJet_single, cycleStep, Finset.mul_sum, map_sum,
      AddMonoidAlgebra.single_mul_single, add_unitIndex, mul_assoc] using hd

private lemma cycleJet_pow {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ) (k : ℕ) :
    cycleJet y q h (cycleStep y ^ k) = shiftedTaylorSum y q h k := by
  classical
  rw [cycleStep, sum_pow_eq_sum_piAntidiag, map_sum]
  apply sum_congr rfl
  intro a _
  have index : (∑ i : Fin d, a i • Pi.single i (1:ℕ)) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, zero_add,
    index, cycleJet_single]

private lemma cycle_iterated_eq_jet {d : ℕ} (y : Fin d → ℝ) (q : Profile) (k : ℕ) :
    iteratedDeriv k (periodicF q.toContinuousMap y) = fun h => cycleJet y q h (cycleStep y ^ k) := by
  induction k with
  | zero =>
    funext h
    simp [iteratedDeriv_zero, AddMonoidAlgebra.one_def, cycleJet_single,
      periodicF, shiftedSpatialTerm, Profile.pullback]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,pow_succ]
    funext h
    exact (hasDerivAt_cycleJet y q h _).deriv

theorem cycle_spatial_derivative : ∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile) (h : ℝ) (k : ℕ),
    iteratedDeriv k (periodicF q.toContinuousMap y) h = shiftedTaylorSum y q h k := by
  intro d y q h k
  rw [cycle_iterated_eq_jet]
  exact cycleJet_pow y q h k

theorem cycle_smooth : ∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile), ContDiff ℝ ∞ (periodicF q.toContinuousMap y) := by
  intro d y q
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ h
  rw [cycle_iterated_eq_jet]
  exact (hasDerivAt_cycleJet y q h _).differentiableAt

end KdV.Stage5
