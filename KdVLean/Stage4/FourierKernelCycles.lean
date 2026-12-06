import KdVLean.Stage4.FourierCycleWeights
import KdVLean.ResolventCycleTrace
import KdVLean.OperatorIdeals.KernelTrace

/-! Finite-box kernel composition followed by the legal two-factor trace. -/
noncomputable section
open KdV.OperatorIdeals MeasureTheory Filter
namespace KdV.Stage4

def kernelCycle (K : ℝ × ℝ → ℂ) {ℓ : ℕ} (x : Fin ℓ → ℝ) : ℂ :=
  ∏ i, K (x i, x (finRotate ℓ i))

def kernelPath (K : ℝ × ℝ → ℂ) (n : ℕ) (x y : ℝ) (v : Fin n → ℝ) : ℂ :=
  let w : Fin (n+1) → ℝ := Fin.snoc v y
  let w' : Fin (n+2) → ℝ := Fin.cons x w
  ∏ i : Fin (n+1), K (w' i.castSucc, w i)

theorem kernelPath_succ (K : ℝ × ℝ → ℂ) (n : ℕ) (x y z : ℝ) (v : Fin n → ℝ) :
    kernelPath K (n+1) x y (Fin.cons z v) = K (x,z) * kernelPath K n z y v := by
  simp [kernelPath, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]

theorem kernelCycle_cons_path (K : ℝ × ℝ → ℂ) (n : ℕ) (x y : ℝ) (v : Fin n → ℝ) :
    kernelCycle K (Fin.cons x (Fin.snoc v y)) = kernelPath K n x y v * K (y,x) := by
  rw [kernelCycle, Fin.prod_univ_castSucc]
  simp [kernelPath]

theorem measurable_kernelPath {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    (n : ℕ) (x y : ℝ) : Measurable (kernelPath K n x y) := by
  have hw := (Continuous.finSnoc (A := fun _ : Fin (n+1) => ℝ) continuous_id
    (continuous_const (y:=y))).measurable
  have hw' := (Continuous.finCons (A := fun _ : Fin (n+2) => ℝ) (continuous_const (y:=x))
    (Continuous.finSnoc (A := fun _ : Fin (n+1) => ℝ) continuous_id (continuous_const (y:=y)))).measurable
  exact Finset.measurable_prod _ (fun i _ => hK.comp
    (((measurable_pi_apply i.castSucc).comp hw').prodMk ((measurable_pi_apply i).comp hw)))

theorem measurable_kernelCycle {K : ℝ × ℝ → ℂ} (hK : Measurable K) (ℓ : ℕ) :
    Measurable (kernelCycle K (ℓ:=ℓ)) :=
  Finset.measurable_prod _ (fun i _ => hK.comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (finRotate ℓ i))))

variable {K : ℝ × ℝ → ℂ} {C : ℝ} {b : ℝ → ℝ}

theorem kernelPath_bound (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (n : ℕ) (x y : ℝ) (v : Fin n → ℝ) :
    ‖kernelPath K n x y v‖ ≤ C^(n+1) * ((∏ i, b (v i))*b y) := by
  unfold kernelPath
  dsimp only
  rw [norm_prod]
  calc
    _ ≤ ∏ i : Fin (n+1), C*b ((Fin.snoc v y : Fin (n+1) → ℝ) i) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
        hd ((Fin.cons x (Fin.snoc v y) : Fin (n+2) → ℝ) i.castSucc, (Fin.snoc v y : Fin (n+1) → ℝ) i))
    _ = _ := by rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc (fun i => b ((Fin.snoc v y : Fin (n+1) → ℝ) i))]; simp

theorem kernelCycle_bound (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (ℓ : ℕ) (x : Fin ℓ → ℝ) :
    ‖kernelCycle K x‖ ≤ C^ℓ * ∏ i, b (x i) := by
  rw [kernelCycle, norm_prod]
  have h := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun (i : Fin ℓ) _ => norm_nonneg (K (x i,x (finRotate ℓ i))))
    (fun i _ => hd (x i,x (finRotate ℓ i)))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Equiv.prod_comp (finRotate ℓ) (fun i => b (x i))] at h
  exact h

theorem integral_fin_insertNth_complex (n : ℕ) (i : Fin (n+1))
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : Integrable f) :
    (∫ v, f v) = ∫ a : ℝ, ∫ v : Fin n → ℝ, f (i.insertNth a v) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using hm.integrable_comp_of_integrable hf
  rw [← hm.integral_comp' f]
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Measure.volume_eq_prod] using integral_prod (fun z : ℝ × (Fin n → ℝ) =>
      f (i.insertNth z.1 z.2)) hi

theorem integrable_kernelPath (hm : Measurable K)
    (hi : Integrable b) (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (n : ℕ) (x y : ℝ) :
    Integrable (kernelPath K n x y) :=
  (((Integrable.fintype_prod (fun _ : Fin n => hi)).mul_const (b y)).const_mul (C^(n+1))).mono'
    (measurable_kernelPath hm n x y).aestronglyMeasurable (ae_of_all _ (kernelPath_bound hd n x y))

theorem integrable_kernelCycle (hm : Measurable K) (hi : Integrable b)
    (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (ℓ : ℕ) : Integrable (kernelCycle K (ℓ:=ℓ)) :=
  ((Integrable.fintype_prod (fun _ : Fin ℓ => hi)).const_mul (C^ℓ)).mono'
    (measurable_kernelCycle hm ℓ).aestronglyMeasurable (ae_of_all _ (kernelCycle_bound hd ℓ))

def iterKernel (K : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => K
  | n+1 => kernelComp volume K (iterKernel K n)

theorem iterKernel_path (hm : Measurable K)
    (hi : Integrable b) (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (n : ℕ) (x y : ℝ) :
    iterKernel K n (x,y) = ∫ v : Fin n → ℝ, kernelPath K n x y v := by
  induction n generalizing x y with
  | zero => rw [Measure.volume_pi_eq_dirac]; simp [iterKernel,kernelPath,Fin.snoc_zero]
  | succ n ih =>
    rw [integral_fin_insertNth_complex n 0 _ (integrable_kernelPath hm hi hd (n+1) x y)]
    simp [kernelPath_succ, iterKernel, kernelComp, ih, integral_const_mul]

theorem iterKernel_sm (hm : StronglyMeasurable K) (n : ℕ) : StronglyMeasurable (iterKernel K n) :=
  Nat.rec hm (fun _ ih => stronglyMeasurable_kernelComp hm ih) n

theorem iterKernel_memLp (hm : StronglyMeasurable K) (hK : MemLp K 2 (volume.prod volume))
    (n : ℕ) : MemLp (iterKernel K n) 2 (volume.prod volume) :=
  Nat.rec hK (fun j ih => kernelComp_memLp hm (iterKernel_sm hm j) hK ih) n

theorem kernelOperator_iterKernel (hm : StronglyMeasurable K) (hK : MemLp K 2 (volume.prod volume))
    (n : ℕ) : kernelOperator (iterKernel_memLp hm hK n) = (kernelOperator hK)^(n+1) := by
  induction n with
  | zero => simp [iterKernel]
  | succ n ih =>
    change kernelOperator (kernelComp_memLp hm (iterKernel_sm hm n) hK (iterKernel_memLp hm hK n)) = _
    rw [kernelOperator_kernelComp hm (iterKernel_sm hm n) hK (iterKernel_memLp hm hK n), ih]
    exact (pow_succ' _ _).symm

theorem trace_kernelCycle (hm : Measurable K) (hK : MemLp K 2 (volume.prod volume))
    (hi : Integrable b)
    (hd : ∀ z : ℝ × ℝ, ‖K z‖ ≤ C*b z.2) (n : ℕ) :
    tracePow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) n (hs_of_l2_kernel hK) =
      ∫ x : Fin (n+2) → ℝ, kernelCycle K x := by
  let D := iterKernel_memLp hm.stronglyMeasurable hK n
  have htrace : tcPow (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (hs_of_l2_kernel hK) n =
      HilbertSchmidt.product ℂ _ (hs_of_l2_kernel D) (hs_of_l2_kernel hK) := by
    apply TraceClass.inclusion_injective ℂ _
    rw [inclusion_tcPow, HilbertSchmidt.inclusion_product]
    change (HilbertSchmidt.inclusion ℂ _ (hs_of_l2_kernel hK))^(n+2) = _
    have hp : kernelOperator D = (kernelOperator hK)^(n+1) := kernelOperator_iterKernel hm.stronglyMeasurable hK n
    simp only [inclusion_hs_of_l2_kernel, hp, ← ContinuousLinearMap.mul_def,
      pow_succ (kernelOperator hK) (n+1)]
  have hcy := integrable_kernelCycle hm hi hd (n+2)
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
  have hslice : Integrable (fun z : ℝ × (Fin (n+1) → ℝ) => kernelCycle K (Fin.cons z.1 z.2))
      (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Measure.volume_eq_prod,
      Function.comp_def] using hsplit.integrable_comp_of_integrable hcy
  rw [tracePow, htrace, trace_kernel_product, integral_prod _ (integrable_kernel_product D hK),
    integral_fin_insertNth_complex (n+1) 0 _ hcy]
  apply integral_congr_ae
  filter_upwards [hslice.prod_right_ae] with x hx
  symm
  simpa [kernelCycle_cons_path, iterKernel_path hm hi hd, integral_mul_const] using
    integral_fin_insertNth_complex n (Fin.last n) (fun v => kernelCycle K (Fin.cons x v)) hx

end KdV.Stage4
