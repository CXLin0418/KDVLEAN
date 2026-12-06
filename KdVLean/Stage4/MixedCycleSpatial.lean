import KdVLean.Stage4.TupleCycle
import KdVLean.Stage4.TracePolynomials

/-! Finite profile-slot expansion of the rescaled physical cycle. -/
noncomputable section
open Finset MeasureTheory
open scoped ContDiff
namespace KdV.Stage4
def mixedF {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (z : ℝ) : ℝ :=
  (∫ x : ℝ, v x * ∏ i, q (x+z*y i)) +
    ∑ a : Fin d, ∫ x : ℝ, q x * v (x+z*y a) * ∏ i ∈ univ.erase a, q (x+z*y i)
def mixedSize (q v : Profile) (k : ℕ) : ℝ :=
  (range (k+1)).sup' nonempty_range_add_one (fun i =>
    SchwartzMap.seminorm ℝ 0 i q + SchwartzMap.seminorm ℝ 0 i v)
def mixedV (ℓ k : ℕ) (q v : Profile) : ℝ :=
  (ℓ:ℝ)*((∫ x : ℝ, |q x|)+(∫ x : ℝ, |v x|))*mixedSize q v k^(ℓ-1)
def mixedTaylorR {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (κ : ℝ) (J : ℕ) : ℝ :=
  κ⁻¹^(2*J+2)/((2*J+1).factorial:ℝ) *
    ∫ θ in (0:ℝ)..1, (1-θ)^(2*J+1)*iteratedDeriv (2*J+2) (mixedF y q v) (θ/κ)

/-- Select v in exactly the slots belonging to s, including the anchored slot at zero. -/
def slotProfile {ι : Type*} [DecidableEq ι] (q v : Profile) (s : Finset ι) (i : ι) : Profile :=
  if i ∈ s then v else q

def slotValue {d : ℕ} (y : Fin d → ℝ) (p : Fin (d+1) → Profile) (z : ℝ) :=
  TupleCycle.value y (p 0) (fun i => p i.succ) z

def subsetCycle {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (s : Finset (Fin (d+1))) (z : ℝ) :=
  slotValue y (slotProfile q v s) z

private def shiftedForm {d : ℕ} (y : Fin d → ℝ) (z : ℝ) :
    MultilinearMap ℝ (fun _ : Fin (d+1) => Profile) ℝ :=
  (stage4SpatialForm (0 : Fin (d+1) → ℕ)).compLinearMap fun i =>
    (schwartzTranslate (z*(Fin.cases 0 y i))).toLinearMap

private theorem shiftedForm_apply {d : ℕ} (y : Fin d → ℝ) (z : ℝ) (p : Fin (d+1) → Profile) :
    shiftedForm y z p = slotValue y p z := by
  rw [shiftedForm,MultilinearMap.compLinearMap_apply,stage4SpatialForm_apply]
  simp [slotValue, TupleCycle.value, Fin.prod_univ_succ]

/-- Expand the actual finite physical product before differentiating the profile. -/
theorem affine_slot_expansion {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (e z : ℝ) :
    F y (q+e • v) z = ∑ s : Finset (Fin (d+1)), e^s.card*subsetCycle y q v s z := by
  let Q : Fin (d+1) → Profile := fun _ => q
  let V : Fin (d+1) → Profile := fun _ => v
  let B := shiftedForm y z
  have he : (fun _ : Fin (d+1) => q+e • v) = e • V + Q := by
    funext i; exact add_comm _ _
  change slotValue y (fun _ => q+e • v) z = _
  rw [← shiftedForm_apply,he,MultilinearMap.map_add_univ]
  apply sum_congr rfl
  intro s _
  let w := slotProfile q v s
  have hp : s.piecewise (e • V) Q = s.piecewise (fun i => e • w i) w := by
    funext i
    by_cases h : i ∈ s <;> simp [w,slotProfile,Q,V,h]
  rw [hp,MultilinearMap.map_piecewise_smul,shiftedForm_apply]
  simp [subsetCycle,w]

theorem mixedF_eq_singletons {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (z : ℝ) :
    mixedF y q v z = ∑ i : Fin (d+1), subsetCycle y q v {i} z := by
  rw [Fin.sum_univ_succ]
  unfold mixedF
  apply congrArg₂ (fun a b : ℝ => a+b)
  · simp [subsetCycle,slotValue,slotProfile,TupleCycle.value]
  · apply sum_congr rfl
    intro j _
    unfold subsetCycle slotValue TupleCycle.value
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [← Finset.prod_erase_mul univ (fun i : Fin d =>
      slotProfile q v {j.succ} i.succ (x+z*y i)) (mem_univ j)]
    have hp : (∏ i ∈ univ.erase j, slotProfile q v {j.succ} i.succ (x+z*y i)) =
        ∏ i ∈ univ.erase j, q (x+z*y i) := by
      apply prod_congr rfl
      intro i hi
      simp [slotProfile, (mem_erase.mp hi).1]
    rw [hp]
    simp [slotProfile,Ne.symm (Fin.succ_ne_zero j)]
    ring

/-- The derivative of any finite slot expansion is its singleton coefficient sum. -/
theorem finite_slot_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Finset ι → ℝ) :
    HasDerivAt (fun e : ℝ => ∑ s : Finset ι, e^s.card*a s) (∑ i : ι, a {i}) 0 := by
  classical
  have term (s : Finset ι) :
      HasDerivAt (fun e : ℝ => e^s.card*a s) (if s.card=1 then a s else 0) 0 := by
    rcases h : s.card with _ | k
    · simpa using hasDerivAt_const (0:ℝ) (a s)
    · cases k with
      | zero => simpa [h] using (hasDerivAt_id (0:ℝ)).mul_const (a s)
      | succ k => simpa [h] using (hasDerivAt_pow s.card (0:ℝ)).mul_const (a s)
  have hd := HasDerivAt.fun_sum (u := univ) (fun s _ => term s)
  convert hd using 1
  symm
  rw [← Finset.sum_filter, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.powersetCard_one, Finset.sum_map]
  rfl

theorem mixedF_line {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (z : ℝ) :
    HasDerivAt (fun e : ℝ => F y (q+e • v) z) (mixedF y q v z) 0 := by
  simp_rw [affine_slot_expansion,mixedF_eq_singletons]
  exact finite_slot_hasDerivAt (fun s => subsetCycle y q v s z)


theorem subset_smooth {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (s : Finset (Fin (d+1))) :
    ContDiff ℝ ∞ (subsetCycle y q v s) :=
  TupleCycle.smooth_value y _ _

theorem mixed_smooth {d : ℕ} (y : Fin d → ℝ) (q v : Profile) : ContDiff ℝ ∞ (mixedF y q v) := by
  simp_rw [show mixedF y q v = fun z => ∑ i : Fin (d+1), subsetCycle y q v {i} z from
    funext (mixedF_eq_singletons y q v)]
  exact ContDiff.sum (fun _ _ => subset_smooth ..)

theorem mixed_jet {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (k : ℕ) (z : ℝ) :
    iteratedDeriv k (mixedF y q v) z = ∑ i : Fin (d+1), iteratedDeriv k (subsetCycle y q v {i}) z := by
  rw [show mixedF y q v = fun z => ∑ i : Fin (d+1), subsetCycle y q v {i} z from
    funext (mixedF_eq_singletons y q v)]
  exact iteratedDeriv_fun_sum (fun i _ => (contDiff_infty.mp (subset_smooth y q v {i}) k).contDiffAt)

theorem affine_jet_expansion {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (e : ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv k (F y (q+e • v)) z = ∑ s : Finset (Fin (d+1)),
      e^s.card * iteratedDeriv k (subsetCycle y q v s) z := by
  rw [show F y (q+e • v) = fun z => ∑ s : Finset (Fin (d+1)), e^s.card*subsetCycle y q v s z
    from funext (affine_slot_expansion y q v e)]
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul
    (contDiff_infty.mp (subset_smooth y q v i) k).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem abs_mixed_jet {d : ℕ} (y : Fin d → ℝ) (q v : Profile) (k : ℕ) (z : ℝ) :
    |iteratedDeriv k (mixedF y q v) z| ≤ mixedV (d+1) k q v*(∑ a, |y a|)^k := by
  let B := mixedSize q v k
  let A := (∫ x : ℝ, |q x|)+(∫ x : ℝ, |v x|)
  have hB (j : ℕ) (hj : j ≤ k) :
      SchwartzMap.seminorm ℝ 0 j q + SchwartzMap.seminorm ℝ 0 j v ≤ B :=
    le_sup' (f := fun i => SchwartzMap.seminorm ℝ 0 i q + SchwartzMap.seminorm ℝ 0 i v)
      (mem_range.mpr (by omega))
  have hB0 : 0 ≤ B := (add_nonneg (apply_nonneg _ q) (apply_nonneg _ v)).trans (hB 0 (Nat.zero_le _))
  have one (s : Finset (Fin (d+1))) :
      |iteratedDeriv k (subsetCycle y q v s) z| ≤ A*B^d*(∑ a, |y a|)^k := by
    have hs (i : Fin d) (j : ℕ) (hj : j ≤ k) :
        SchwartzMap.seminorm ℝ 0 j (slotProfile q v s i.succ) ≤ B := by
      unfold slotProfile
      split
      · exact (le_add_of_nonneg_left (apply_nonneg _ q)).trans (hB j hj)
      · exact (le_add_of_nonneg_right (apply_nonneg _ v)).trans (hB j hj)
    have hanchor : (∫ x : ℝ, |slotProfile q v s 0 x|) ≤ A := by
      by_cases h : (0 : Fin (d+1)) ∈ s
      · simp only [slotProfile,h,ite_true]
        exact le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)
      · simp only [slotProfile,h,ite_false]
        exact le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)
    exact (TupleCycle.abs_iteratedDeriv_le y _ _ z k B hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hanchor (pow_nonneg hB0 _))
        (pow_nonneg (sum_nonneg fun _ _ => abs_nonneg _) _))
  rw [mixed_jet]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (d+1), A*B^d*(∑ a, |y a|)^k := sum_le_sum (fun i _ => one {i})
    _ = _ := by simp [mixedV,A,B]; ring

theorem subset_weighted_integrable {d : ℕ} (hd : 0 < d) (q v : Profile)
    (s : Finset (Fin (d+1))) (k : ℕ) (z : ℝ) :
    Integrable (fun y : Fin d → ℝ => Real.exp (-L y)*iteratedDeriv k (subsetCycle y q v s) z) :=
  TupleCycle.weighted_integrable hd _ _ z k

theorem mixed_weighted_integrable {d : ℕ} (hd : 0 < d) (q v : Profile) (k : ℕ) (z : ℝ) :
    Integrable (fun y : Fin d → ℝ => Real.exp (-L y)*iteratedDeriv k (mixedF y q v) z) := by
  simp_rw [mixed_jet,mul_sum]
  exact integrable_finsetSum _ (fun i _ => subset_weighted_integrable hd q v {i} k z)


private theorem weighted_subset_jet {d : ℕ} (q v : Profile) (s : Finset (Fin (d+1)))
    (k : ℕ) (y : Fin d → ℝ) :
    Real.exp (-L y)*iteratedDeriv k (subsetCycle y q v s) 0 =
      ∑ a ∈ piAntidiag univ k,
        ((Nat.multinomial univ a : ℝ)*TupleCycle.term (0 : Fin d → ℝ) (slotProfile q v s 0)
          (fun i => slotProfile q v s i.succ) 0 a) * (Real.exp (-L y)*∏ i, (y i)^(a i)) := by
  unfold subsetCycle slotValue
  rw [TupleCycle.iteratedDeriv_value,TupleCycle.taylorSum,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [TupleCycle.term,zero_mul,add_zero]
  ring

theorem mixed_odd_integral {d : ℕ} (hd : 0 < d) (q v : Profile) (k : ℕ) (hk : Odd k) :
    (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (mixedF y q v) 0) = 0 := by
  simp_rw [mixed_jet,mul_sum]
  rw [integral_finsetSum _ (fun i _ => subset_weighted_integrable hd q v {i} k 0)]
  apply sum_eq_zero
  intro i _
  simp_rw [weighted_subset_jet]
  rw [integral_finsetSum _ (fun a _ =>
    ((stage4_cycle_moments d k hd).2.2.2.2 a).1.const_mul _)]
  apply sum_eq_zero
  intro a ha
  rw [integral_const_mul,((stage4_cycle_moments d k hd).2.2.2.2 a).2
    ((mem_piAntidiag.mp ha).1.symm ▸ hk),mul_zero]

/-- Differentiate the finite profile polynomial after integrating its absolutely integrable
coefficients. The shift derivative k and the affine profile derivative have distinct domains. -/
theorem weighted_profile_line {d : ℕ} (hd : 0 < d) (q v : Profile) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun e : ℝ => ∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (F y (q+e • v)) z)
      (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (mixedF y q v) z) 0 := by
  let a (s : Finset (Fin (d+1))) := ∫ y : Fin d → ℝ,
    Real.exp (-L y)*iteratedDeriv k (subsetCycle y q v s) z
  have expand (e : ℝ) : (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (F y (q+e • v)) z) =
      ∑ s : Finset (Fin (d+1)), e^s.card*a s := by
    simp_rw [affine_jet_expansion,mul_sum,mul_left_comm (Real.exp _) (e^_)]
    rw [integral_finsetSum _ (fun s _ => (subset_weighted_integrable hd q v s k z).const_mul _)]
    simp only [a,integral_const_mul]
  have derivSum : (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (mixedF y q v) z) =
      ∑ i : Fin (d+1), a {i} := by
    simp_rw [mixed_jet,mul_sum]
    exact integral_finsetSum _ (fun i _ => subset_weighted_integrable hd q v {i} k z)
  simp_rw [expand,derivSum]
  exact finite_slot_hasDerivAt a

theorem C_line (n r : ℕ) (q v : Profile) :
    HasDerivAt (fun e : ℝ => C (n+2) r (q+e • v))
      ((∫ y : Fin (n+1) → ℝ, Real.exp (-L y)*iteratedDeriv (2*r) (mixedF y q v) 0) /
        ((2:ℝ)^(n+2)*((2*r).factorial:ℝ))) 0 :=
  (weighted_profile_line (Nat.succ_pos n) q v (2*r) 0).div_const _

end KdV.Stage4
