import KdVLean.Stage4.CycleTaylor

/-! Derivatives of a cycle with independent Schwartz profiles in its translated slots. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped ContDiff
namespace KdV.Stage4.TupleCycle

def value {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (h : ℝ) : ℝ :=
  ∫ x : ℝ, anchor x * ∏ i, slots i (x + h*y i)

def term {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (h : ℝ)
    (a : Fin n → ℕ) : ℝ :=
  ∫ x : ℝ, anchor x * ∏ i, iteratedDeriv (a i) (slots i : ℝ → ℝ) (x+h*y i)

def taylorSum {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile)
    (h : ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ piAntidiag univ k, (Nat.multinomial univ a : ℝ) *
    (∏ i, y i^a i) * term y anchor slots h a

private def spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (t x : ℝ) :=
  anchor x * ∏ i, iteratedDeriv (a i) (slots i : ℝ → ℝ) (x + t*y i)

private def spatialSeminorm {n : ℕ} (slots : Fin n → Profile) (a : Fin n → ℕ) :=
  ∏ i, SchwartzMap.seminorm ℝ 0 (a i) (slots i)

private theorem continuous_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (t : ℝ) :
    Continuous (spatialIntegrand y anchor slots a t) := by
  apply anchor.continuous.mul
  apply continuous_finsetProd
  intro i _
  exact (((slots i).smooth (a i)).continuous_iteratedDeriv' (a i)).comp (continuous_id.add continuous_const)

private theorem norm_spatialIntegrand_le {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (t x : ℝ) :
    ‖spatialIntegrand y anchor slots a t x‖ ≤ ‖anchor x‖ * spatialSeminorm slots a := by
  rw [spatialIntegrand, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm' ℝ 0 (a i) (slots i) (x+t*y i)

private theorem integrable_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (t : ℝ) :
    Integrable (spatialIntegrand y anchor slots a t) :=
  (anchor.integrable.norm.mul_const _).mono' (continuous_spatialIntegrand y anchor slots a t).aestronglyMeasurable
    (ae_of_all _ (norm_spatialIntegrand_le y anchor slots a t))

private theorem hasDerivAt_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (t x : ℝ) :
    HasDerivAt (fun h => spatialIntegrand y anchor slots a h x)
      (∑ j, y j * spatialIntegrand y anchor slots (Function.update a j (a j+1)) t x) t := by
  classical
  let g := fun (i : Fin n) (r : ℕ) (v : ℝ) => iteratedDeriv r (slots i : ℝ → ℝ) (x+v*y i)
  have hg (i : Fin n) : HasDerivAt (g i (a i)) (g i (a i+1) t * y i) t := by
    have hbase := (((slots i).smooth (a i+1)).differentiable_iteratedDeriv' (a i) (x+t*y i)).hasDerivAt
    have hinner := ((hasDerivAt_id t).mul_const (y i)).const_add x
    simpa [g,iteratedDeriv_succ,Function.comp_def] using hbase.comp t hinner
  have hprod := (HasDerivAt.fun_finsetProd (u := univ) (f := fun i => g i (a i)) (fun i _ => hg i)).const_mul (anchor x)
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
  change y j * (anchor x * ∏ i, g i (Function.update a j (a j+1) i) t) = _
  rw [hf]
  simp only [smul_eq_mul]
  ring

/-- One real derivative of a cycle term. Each Leibniz term is integrable and its
dominating function in x is independent of the translation parameter. -/
theorem hasDerivAt_term :
  ∀ (n : ℕ) (y : Fin n → ℝ) (anchor : Profile) (slots : Fin n → Profile) (a : Fin n → ℕ) (h : ℝ),
    HasDerivAt (fun t => term y anchor slots t a)
      (∑ j, y j * term y anchor slots h (Function.update a j (a j + 1))) h := by
  intro n y anchor slots a h
  classical
  let inc := fun j => Function.update a j (a j+1)
  let D := fun t x : ℝ => ∑ j, y j * spatialIntegrand y anchor slots (inc j) t x
  let C := ∑ j, ‖y j‖ * spatialSeminorm slots (inc j)
  have hD (t : ℝ) : Continuous (D t) := continuous_finsetSum _
    (fun j _ => continuous_const.mul (continuous_spatialIntegrand y anchor slots (inc j) t))
  have hbound (x t : ℝ) : ‖D t x‖ ≤ ‖anchor x‖ * C := by
    refine (norm_sum_le _ _).trans ?_
    rw [show ‖anchor x‖ * C = ∑ j, ‖anchor x‖ * (‖y j‖ * spatialSeminorm slots (inc j)) from mul_sum ..]
    apply sum_le_sum
    intro j _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_spatialIntegrand_le y anchor slots (inc j) t x) (norm_nonneg _)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := spatialIntegrand y anchor slots a) (F' := D) (x₀ := h) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => (continuous_spatialIntegrand y anchor slots a t).aestronglyMeasurable)
    (integrable_spatialIntegrand y anchor slots a h) (hD h).aestronglyMeasurable
    (ae_of_all _ fun x t _ => hbound x t) (anchor.integrable.norm.mul_const C)
    (ae_of_all _ fun x t _ => hasDerivAt_spatialIntegrand y anchor slots a t x)).2
  have hval : (∫ x : ℝ, D h x) = ∑ j, y j * term y anchor slots h (inc j) := by
    dsimp only [D]
    rw [integral_finsetSum _ (fun j _ => (integrable_spatialIntegrand y anchor slots (inc j) h).const_mul (y j))]
    simp only [integral_const_mul]
    rfl
  rw [hval] at hdiff
  exact hdiff



/-- A finite coefficient array acts on the signed spatial integrals by a finite sum. -/
private def cycleJet {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (h : ℝ) :
    AddMonoidAlgebra ℝ (Fin d → ℕ) →+ ℝ :=
  (Finsupp.linearCombination ℝ (term y anchor slots h)).toAddMonoidHom.comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma cycleJet_single {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (h : ℝ)
    (a : Fin d → ℕ) (r : ℝ) :
    cycleJet y anchor slots h (AddMonoidAlgebra.single a r) = r * term y anchor slots h a := by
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

private lemma hasDerivAt_cycleJet {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (h : ℝ)
    (A : AddMonoidAlgebra ℝ (Fin d → ℕ)) :
    HasDerivAt (fun t => cycleJet y anchor slots t A) (cycleJet y anchor slots h (A*cycleStep y)) h := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simpa using hasDerivAt_const h (0:ℝ)
  | add A B hA hB =>
    simpa only [map_add, add_mul] using hA.fun_add hB
  | single a r =>
    have hd := (hasDerivAt_term d y anchor slots a h).const_mul r
    simpa only [cycleJet_single, cycleStep, Finset.mul_sum, map_sum,
      AddMonoidAlgebra.single_mul_single, add_unitIndex, mul_assoc] using hd

private lemma cycleJet_pow {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (h : ℝ) (k : ℕ) :
    cycleJet y anchor slots h (cycleStep y ^ k) = taylorSum y anchor slots h k := by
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

private lemma cycle_iterated_eq_jet {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (k : ℕ) :
    iteratedDeriv k (value y anchor slots) = fun h => cycleJet y anchor slots h (cycleStep y ^ k) := by
  induction k with
  | zero =>
    funext h
    simp [iteratedDeriv_zero, AddMonoidAlgebra.one_def, cycleJet_single,
      value, term]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,pow_succ]
    funext h
    exact (hasDerivAt_cycleJet y anchor slots h _).deriv

theorem iteratedDeriv_value (d : ℕ) (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (value y anchor slots) h = taylorSum y anchor slots h k := by
  rw [cycle_iterated_eq_jet]
  exact cycleJet_pow y anchor slots h k

theorem smooth_value {d : ℕ} (y : Fin d → ℝ) (anchor : Profile) (slots : Fin d → Profile) : ContDiff ℝ ∞ (value y anchor slots) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ h
  rw [cycle_iterated_eq_jet]
  exact (hasDerivAt_cycleJet y anchor slots h _).differentiableAt

/-- Bound every differentiated slot by the same supremum through order k. -/
theorem abs_iteratedDeriv_le {d : ℕ} (y : Fin d → ℝ) (anchor : Profile)
    (slots : Fin d → Profile) (h : ℝ) (k : ℕ) (B : ℝ)
    (hB : ∀ (i : Fin d) (a : ℕ), a ≤ k → SchwartzMap.seminorm ℝ 0 a (slots i) ≤ B) :
    |iteratedDeriv k (value y anchor slots) h| ≤ (∫ x : ℝ, |anchor x|)*B^d*(∑ i, |y i|)^k := by
  classical
  let D := (∫ x : ℝ, |anchor x|)*B^d
  let w := fun a : Fin d → ℕ => (Nat.multinomial univ a : ℝ) * ∏ i, |y i|^a i
  have hw (a) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
  have hsum : (∑ a ∈ piAntidiag univ k, w a) = (∑ i, |y i|)^k :=
    (sum_pow_eq_sum_piAntidiag univ (fun i => |y i|) k).symm
  have hterm (a : Fin d → ℕ) (ha : a ∈ piAntidiag univ k) : |term y anchor slots h a| ≤ D := by
    have horder (i : Fin d) : a i ≤ k := (single_le_sum (fun j _ => Nat.zero_le (a j))
      (mem_univ i)).trans_eq (mem_piAntidiag.mp ha).1
    have hseminorm : spatialSeminorm slots a ≤ B^d := by
      simpa only [spatialSeminorm,prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin d))) => apply_nonneg (SchwartzMap.seminorm ℝ 0 (a i)) (slots i))
          (fun i _ => hB i (a i) (horder i))
    have hp := (norm_integral_le_integral_norm (spatialIntegrand y anchor slots a h)).trans
      (integral_mono (integrable_spatialIntegrand y anchor slots a h).norm (anchor.integrable.norm.mul_const _)
        (norm_spatialIntegrand_le y anchor slots a h))
    rw [integral_mul_const] at hp
    change ‖∫ x, spatialIntegrand y anchor slots a h x‖ ≤ _
    exact hp.trans (mul_le_mul_of_nonneg_left hseminorm (integral_nonneg fun _ => norm_nonneg _))
  rw [iteratedDeriv_value,taylorSum]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ piAntidiag univ k, w a * D := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.abs_prod]
      simp_rw [abs_pow]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (hw a)
    _ = _ := by rw [← sum_mul,hsum]; exact mul_comm _ _


/-- Measurability in all shifts, obtained before integrating the anchored product. -/
@[fun_prop] theorem measurable_term {d : ℕ} (anchor : Profile) (slots : Fin d → Profile)
    (z : ℝ) (a : Fin d → ℕ) : Measurable (fun y : Fin d → ℝ => term y anchor slots z a) := by
  let f (w : (Fin d → ℝ) × ℝ) := anchor w.2 * ∏ i,
    iteratedDeriv (a i) (slots i : ℝ → ℝ) (w.2+z*w.1 i)
  have hf : Continuous f := (anchor.continuous.comp continuous_snd).mul
    (continuous_finsetProd _ fun i _ =>
      (((slots i).smooth (a i)).continuous_iteratedDeriv' (a i)).comp
        (continuous_snd.add (continuous_const.mul ((continuous_apply i).comp continuous_fst))))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

@[fun_prop] theorem measurable_iterated_value {d : ℕ} (anchor : Profile) (slots : Fin d → Profile)
    (z : ℝ) (k : ℕ) :
    Measurable (fun y : Fin d → ℝ => iteratedDeriv k (value y anchor slots) z) := by
  simp_rw [iteratedDeriv_value,taylorSum]
  fun_prop

theorem weighted_integrable {d : ℕ} (hd : 0 < d) (anchor : Profile) (slots : Fin d → Profile)
    (z : ℝ) (k : ℕ) : Integrable (fun y : Fin d → ℝ =>
      Real.exp (-L y)*iteratedDeriv k (value y anchor slots) z) := by
  let B := ∑ i, cycleDerivativeBound (slots i) k
  have hlocal (i : Fin d) (a : ℕ) (ha : a ≤ k) :
      SchwartzMap.seminorm ℝ 0 a (slots i) ≤ cycleDerivativeBound (slots i) k :=
    Finset.le_sup' (f := fun j => SchwartzMap.seminorm ℝ 0 j (slots i)) (mem_range.mpr (by omega))
  have hpos (i : Fin d) : 0 ≤ cycleDerivativeBound (slots i) k :=
    (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (slots i)).trans (hlocal i 0 (Nat.zero_le _))
  have hB (i : Fin d) (a : ℕ) (ha : a ≤ k) : SchwartzMap.seminorm ℝ 0 a (slots i) ≤ B :=
    (hlocal i a ha).trans (single_le_sum (fun j _ => hpos j) (mem_univ i))
  have major := ((stage4_cycle_moments d k hd).2.2.1).const_mul ((∫ x : ℝ, |anchor x|)*B^d)
  have hexp : AEStronglyMeasurable (fun y : Fin d → ℝ => Real.exp (-L y)) volume := by
    simpa only [pow_zero,mul_one] using (stage4_cycle_moments d 0 hd).2.2.1.aestronglyMeasurable
  apply major.mono' (hexp.mul (measurable_iterated_value anchor slots z k).aestronglyMeasurable)
  refine ae_of_all _ fun y => ?_
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_le y anchor slots z k B hB)
    (Real.exp_pos _).le).trans_eq (by ring)

end KdV.Stage4.TupleCycle
