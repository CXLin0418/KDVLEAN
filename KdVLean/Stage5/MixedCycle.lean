import KdVLean.Stage5.TraceRotation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Absolutely integrable finite paths and cyclic products on the unit torus. -/

noncomputable section
open MeasureTheory KdV.OperatorIdeals
namespace KdV.Stage5

/-- Probability Haar measure in each vertex coordinate. -/
abbrev torusProduct (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi (fun _ : Fin n => AddCircle.haarAddCircle)

/-- A path from x to y via n internal vertices, with a weight at each outgoing endpoint. -/
def greenPath (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) (x y : UnitAddCircle)
    (v : Fin n → UnitAddCircle) : ℂ :=
  let a := Fin.cons x v
  let b := Fin.snoc v y
  ∏ i : Fin (n + 1), w (a i) * periodicGreen κ (a i - b i)

/-- Kernel of the positive power of a weighted resolvent, ordered from output to input. -/
def greenPowerKernel (κ : ℝ) (w : C(UnitAddCircle, ℂ)) : ℕ → UnitAddCircle × UnitAddCircle → ℂ
  | 0 => weightedGreen κ w
  | n + 1 => kernelComp AddCircle.haarAddCircle (weightedGreen κ w) (greenPowerKernel κ w n)

/-- h occurs at vertex zero and q at the other n+1 vertices of a degree-n+2 cycle. -/
def greenCycle (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) : ℂ :=
  let weights : Fin (n + 2) → C(UnitAddCircle, ℂ) := Fin.cons h (fun _ => q)
  ∏ i : Fin (n + 2), weights i (x i) *
    periodicGreen κ (x i - x (finRotate (n + 2) i))

private theorem path_zero (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (x y : UnitAddCircle) (v : Fin 0 → UnitAddCircle) :
    greenPath κ w 0 x y v = weightedGreen κ w (x, y) := by
  simp [greenPath, weightedGreen, Fin.snoc_zero]

private theorem path_succ (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) (x y z : UnitAddCircle) (v : Fin n → UnitAddCircle) :
    greenPath κ w (n + 1) x y (Fin.cons z v) = weightedGreen κ w (x, z) * greenPath κ w n z y v := by
  simp [greenPath, weightedGreen, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons, mul_assoc]

private theorem path_continuous (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) (x y : UnitAddCircle) :
    Continuous (greenPath κ w n x y) := by
  have ha : Continuous (fun v : Fin n → UnitAddCircle => (Fin.cons x v : Fin (n + 1) → UnitAddCircle)) :=
    Continuous.finCons (A := fun _ : Fin (n + 1) => UnitAddCircle) continuous_const continuous_id
  have hb : Continuous (fun v : Fin n → UnitAddCircle => (Fin.snoc v y : Fin (n + 1) → UnitAddCircle)) :=
    Continuous.finSnoc (A := fun _ : Fin (n + 1) => UnitAddCircle) continuous_id continuous_const
  exact continuous_finsetProd _ (fun i _ =>
    (w.continuous.comp ((continuous_apply i).comp ha)).mul
      ((periodicGreen κ).continuous.comp (((continuous_apply i).comp ha).sub ((continuous_apply i).comp hb))))

theorem greenPath_integrable (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) (x y : UnitAddCircle) :
    Integrable (greenPath κ w n x y) (torusProduct n) :=
  (path_continuous κ w n x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_cons (n : ℕ) (f : (Fin (n + 1) → UnitAddCircle) → ℂ) (hf : Continuous f) :
    ∫ v, f v ∂torusProduct (n + 1) =
      ∫ a, ∫ v, f (Fin.cons a v) ∂torusProduct n ∂AddCircle.haarAddCircle := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) =>
    AddCircle.haarAddCircle (T := (1 : ℝ))) 0).symm
  have hi := hm.integrable_comp_of_integrable
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  rw [← hm.integral_comp' f]
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.comp_def] using
    integral_prod _ hi

theorem greenPowerKernel_eq_path (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) (x y : UnitAddCircle) :
    greenPowerKernel κ w n (x, y) = ∫ v : Fin n → UnitAddCircle, greenPath κ w n x y v ∂torusProduct n := by
  induction n generalizing x y with
  | zero => simp [greenPowerKernel, path_zero]
  | succ n ih =>
    rw [integral_cons n _ (path_continuous κ w (n + 1) x y)]
    simp only [path_succ, integral_const_mul, greenPowerKernel, kernelComp, ih]

private theorem powerKernel_measurable (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) :
    StronglyMeasurable (greenPowerKernel κ w n) :=
  Nat.rec (motive := fun i => StronglyMeasurable (greenPowerKernel κ w i))
    (weightedGreen κ w).continuous.stronglyMeasurable (fun _ ih =>
      stronglyMeasurable_kernelComp (weightedGreen κ w).continuous.stronglyMeasurable ih) n

theorem greenPowerKernel_memLp (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) :
    MemLp (greenPowerKernel κ w n) 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  Nat.rec (motive := fun i => MemLp (greenPowerKernel κ w i) 2
    (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (ContinuousMap.memLp _ ℂ (weightedGreen κ w)) (fun i ih =>
      kernelComp_memLp (weightedGreen κ w).continuous.stronglyMeasurable (powerKernel_measurable κ w i)
        (ContinuousMap.memLp _ ℂ (weightedGreen κ w)) ih) n

private theorem cycle_continuous (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) :
    Continuous (greenCycle κ q h n) := by
  let weights : Fin (n + 2) → C(UnitAddCircle, ℂ) := Fin.cons h (fun _ => q)
  exact continuous_finsetProd _ fun i _ =>
    ((weights i).continuous.comp (continuous_apply i)).mul
      ((periodicGreen κ).continuous.comp ((continuous_apply i).sub (continuous_apply _)))

theorem greenCycle_integrable (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) :
    Integrable (greenCycle κ q h n) (torusProduct (n + 2)) :=
  (cycle_continuous κ q h n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem powerKernel_operator (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) :
    kernelOperator (greenPowerKernel_memLp κ w n) =
      (toOperator (fourierBasis (T := 1)) (weightedGreenColumns κ w)) ^ (n + 1) := by
  let hK := ContinuousMap.memLp (p := 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ w)
  have hb : kernelOperator hK = toOperator (fourierBasis (T := 1)) (weightedGreenColumns κ w) :=
    (toOperator_kernelColumns _ _).symm
  induction n with
  | zero =>
    change kernelOperator hK = _
    simpa only [Nat.zero_add, pow_one] using hb
  | succ n ih =>
    change kernelOperator (kernelComp_memLp (weightedGreen κ w).continuous.stronglyMeasurable
      (powerKernel_measurable κ w n) hK (greenPowerKernel_memLp κ w n)) = _
    rw [kernelOperator_kernelComp (weightedGreen κ w).continuous.stronglyMeasurable
      (powerKernel_measurable κ w n) hK (greenPowerKernel_memLp κ w n), hb, ih]
    exact (pow_succ' _ (n + 1)).symm

private theorem kernel_power_columns (κ : ℝ) (w : C(UnitAddCircle, ℂ)) (n : ℕ) :
    kernelColumns (fourierBasis (T := 1)) (greenPowerKernel_memLp κ w n) =
      hsPowSucc (fourierBasis (T := 1)) (weightedGreenColumns κ w) n := by
  apply toOperator_injective (fourierBasis (T := 1))
  rw [toOperator_kernelColumns, toOperator_hsPowSucc, powerKernel_operator]

private theorem cycle_cons_cons (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) (a b : UnitAddCircle)
    (v : Fin n → UnitAddCircle) :
    greenCycle κ q h n (Fin.cons a (Fin.cons b v)) =
      weightedGreen κ h (a, b) * greenPath κ q n b a v := by
  let t : Fin (n + 1) → UnitAddCircle := Fin.cons b v
  have he (i : Fin (n + 2)) : (Fin.cons a t : Fin (n + 2) → UnitAddCircle) (finRotate (n + 2) i) =
      (Fin.snoc t a : Fin (n + 2) → UnitAddCircle) i :=
    (congrFun (Fin.snoc_eq_cons_rotate t a) i).symm
  let u : Fin (n + 2) → UnitAddCircle := Fin.cons a t
  change (∏ i : Fin (n + 2), (Fin.cons h (fun _ => q) : Fin (n + 2) → C(UnitAddCircle, ℂ)) i (u i) *
    periodicGreen κ (u i - u (finRotate _ i))) = _
  dsimp only [u]
  simp only [he]
  simp [t, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons, weightedGreen, greenPath]

private theorem cycle_pair_integral (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) :
    ∫ x, greenCycle κ q h n x ∂torusProduct (n + 2) =
    ∫ z : UnitAddCircle × UnitAddCircle, weightedGreen κ h z * greenPowerKernel κ q n z.swap
      ∂AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by
  have hi := integrable_kernel_product (ContinuousMap.memLp (p := 2)
    (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ h)) (greenPowerKernel_memLp κ q n)
  rw [integral_cons (n + 1) _ (cycle_continuous κ q h n), integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  have hf : Continuous (fun v : Fin (n + 1) → UnitAddCircle => greenCycle κ q h n (Fin.cons a v)) :=
    (cycle_continuous κ q h n).comp (Continuous.finCons continuous_const continuous_id)
  dsimp only
  rw [integral_cons n _ hf]
  simp only [cycle_cons_cons, integral_const_mul, Prod.swap_prod_mk, greenPowerKernel_eq_path]

theorem weightedGreen_cycle_integral (κ : ℝ) (q h : C(UnitAddCircle, ℂ)) (n : ℕ) :
    TraceClass.trace ℂ CircleL2 (tcPowMul (fourierBasis (T := 1))
      (weightedGreenColumns κ q) (weightedGreenColumns κ h) n) =
      ∫ x : Fin (n + 2) → UnitAddCircle, greenCycle κ q h n x ∂torusProduct (n + 2) := by
  rw [tcPowMul, trace_hsProduct_comm, ← kernel_power_columns κ q n, cycle_pair_integral]
  exact trace_hsProduct_kernelColumns (fourierBasis (T := 1))
    (ContinuousMap.memLp (p := 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ h))
    (greenPowerKernel_memLp κ q n)

theorem periodic_mixed_trace (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q h : Profile) :
    mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) h) =
      ∫ x : Fin (n + 2) → UnitAddCircle, greenCycle κ q.complexWeight h.complexWeight n x ∂torusProduct (n + 2) :=
  (mixedTrace_eq_weightedGreen κ hκ n q h).trans (weightedGreen_cycle_integral κ _ _ n)

end KdV.Stage5
