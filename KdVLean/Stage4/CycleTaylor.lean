import KdVLean.Stage4.ShiftedSpatialTerms
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import KdVLean.Stage4.CycleMoments
import KdVLean.AlphaHighEnergyRemainder
import KdVLean.SchwartzFundamentals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import KdVLean.AlphaHighEnergyCycles

/-! Even value coefficients and explicit fixed-profile Taylor remainders for the direct physical trace cycle. -/

noncomputable section

/-! Differentiate a signed spatial cycle term in the real translation parameter. -/

open MeasureTheory Finset Filter KdV.Stage4

namespace KdV

private def spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t x : ℝ) :=
  q x * ∏ i, iteratedDeriv (a i) (q : ℝ → ℝ) (x + t*y i)

private def spatialSeminorm {n : ℕ} (q : Profile) (a : Fin n → ℕ) :=
  ∏ i, SchwartzMap.seminorm ℝ 0 (a i) q

private theorem continuous_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t : ℝ) :
    Continuous (spatialIntegrand y q a t) := by
  apply q.continuous.mul
  apply continuous_finsetProd
  intro i _
  exact ((q.smooth (a i)).continuous_iteratedDeriv' (a i)).comp (continuous_id.add continuous_const)

private theorem norm_spatialIntegrand_le {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t x : ℝ) :
    ‖spatialIntegrand y q a t x‖ ≤ ‖q x‖ * spatialSeminorm q a := by
  rw [spatialIntegrand, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm' ℝ 0 (a i) q (x+t*y i)

private theorem integrable_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t : ℝ) :
    Integrable (spatialIntegrand y q a t) :=
  (q.integrable.norm.mul_const _).mono' (continuous_spatialIntegrand y q a t).aestronglyMeasurable
    (ae_of_all _ (norm_spatialIntegrand_le y q a t))

private theorem hasDerivAt_spatialIntegrand {n : ℕ} (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (t x : ℝ) :
    HasDerivAt (fun h => spatialIntegrand y q a h x)
      (∑ j, y j * spatialIntegrand y q (Function.update a j (a j+1)) t x) t := by
  classical
  let g := fun (i : Fin n) (r : ℕ) (v : ℝ) => iteratedDeriv r (q : ℝ → ℝ) (x+v*y i)
  have hg (i : Fin n) : HasDerivAt (g i (a i)) (g i (a i+1) t * y i) t := by
    have hbase := ((q.smooth (a i+1)).differentiable_iteratedDeriv' (a i) (x+t*y i)).hasDerivAt
    have hinner := ((hasDerivAt_id t).mul_const (y i)).const_add x
    simpa [g,iteratedDeriv_succ,Function.comp_def] using hbase.comp t hinner
  have hprod := (HasDerivAt.fun_finsetProd (u := univ) (f := fun i => g i (a i)) (fun i _ => hg i)).const_mul (q x)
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
  change y j * (q x * ∏ i, g i (Function.update a j (a j+1) i) t) = _
  rw [hf]
  simp only [smul_eq_mul]
  ring

/-- One real derivative of a cycle term. Each Leibniz term is integrable and its
dominating function in x is independent of the translation parameter. -/
theorem stage4_hasDerivAt_shiftedSpatialTerm :
  ∀ (n : ℕ) (y : Fin n → ℝ) (q : Profile) (a : Fin n → ℕ) (h : ℝ),
    HasDerivAt (fun t => shiftedSpatialTerm y q t a)
      (∑ j, y j * shiftedSpatialTerm y q h (Function.update a j (a j + 1))) h := by
  intro n y q a h
  classical
  let inc := fun j => Function.update a j (a j+1)
  let D := fun t x : ℝ => ∑ j, y j * spatialIntegrand y q (inc j) t x
  let C := ∑ j, ‖y j‖ * spatialSeminorm q (inc j)
  have hD (t : ℝ) : Continuous (D t) := continuous_finsetSum _
    (fun j _ => continuous_const.mul (continuous_spatialIntegrand y q (inc j) t))
  have hbound (x t : ℝ) : ‖D t x‖ ≤ ‖q x‖ * C := by
    refine (norm_sum_le _ _).trans ?_
    rw [show ‖q x‖ * C = ∑ j, ‖q x‖ * (‖y j‖ * spatialSeminorm q (inc j)) from mul_sum ..]
    apply sum_le_sum
    intro j _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_spatialIntegrand_le y q (inc j) t x) (norm_nonneg _)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := spatialIntegrand y q a) (F' := D) (x₀ := h) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => (continuous_spatialIntegrand y q a t).aestronglyMeasurable)
    (integrable_spatialIntegrand y q a h) (hD h).aestronglyMeasurable
    (ae_of_all _ fun x t _ => hbound x t) (q.integrable.norm.mul_const C)
    (ae_of_all _ fun x t _ => hasDerivAt_spatialIntegrand y q a t x)).2
  have hval : (∫ x : ℝ, D h x) = ∑ j, y j * shiftedSpatialTerm y q h (inc j) := by
    dsimp only [D]
    rw [integral_finsetSum _ (fun j _ => (integrable_spatialIntegrand y q (inc j) h).const_mul (y j))]
    simp only [integral_const_mul]
    rfl
  rw [hval] at hdiff
  exact hdiff

end KdV

open Finset MeasureTheory
open scoped ContDiff
namespace KdV
open Stage4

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
    have hd := (stage4_hasDerivAt_shiftedSpatialTerm d y q a h).const_mul r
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
    iteratedDeriv k (F y q) = fun h => cycleJet y q h (cycleStep y ^ k) := by
  induction k with
  | zero =>
    funext h
    simp [iteratedDeriv_zero, AddMonoidAlgebra.one_def, cycleJet_single,
      F, shiftedSpatialTerm]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,pow_succ]
    funext h
    exact (hasDerivAt_cycleJet y q h _).deriv

theorem stage4_cycle_spatial_derivative (d : ℕ) (y : Fin d → ℝ) (q : Profile) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (F y q) h = shiftedTaylorSum y q h k := by
  rw [cycle_iterated_eq_jet]
  exact cycleJet_pow y q h k

theorem stage4_cycle_smooth {d : ℕ} (y : Fin d → ℝ) (q : Profile) : ContDiff ℝ ∞ (F y q) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ h
  rw [cycle_iterated_eq_jet]
  exact (hasDerivAt_cycleJet y q h _).differentiableAt

end KdV

open MeasureTheory Set Finset
open scoped ContDiff
namespace KdV

/-- Taylor's integral formula for θ ↦ f(θ/κ) on [0,1], including its factorial. -/
theorem stage4_scalar_taylor_integral (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (κ : ℝ) (m : ℕ) :
    f κ⁻¹ = (∑ j ∈ range (m+1), iteratedDeriv j f 0 / ((j.factorial:ℝ)*κ^j)) +
      κ⁻¹^(m+1)/(m.factorial:ℝ) *
        ∫ θ in (0:ℝ)..1, (1-θ)^m * iteratedDeriv (m+1) f (θ/κ) := by
  let g := fun θ : ℝ => f (κ⁻¹ * θ)
  let U := uIcc (0:ℝ) 1
  have hf' (j : ℕ) := contDiff_infty.mp hf j
  have hg (j : ℕ) : ContDiff ℝ j g := (hf' j).comp (contDiff_const.mul contDiff_id)
  have hd (j : ℕ) (θ : ℝ) (hθ : θ ∈ U) :
      iteratedDerivWithin j g U θ = κ⁻¹^j * iteratedDeriv j f (θ/κ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one) (hg j).contDiffAt hθ]
    simpa only [g,div_eq_inv_mul] using congrFun (iteratedDeriv_comp_const_mul (hf' j) κ⁻¹) θ
  have hp : taylorWithinEval g m U 0 1 =
      ∑ j ∈ range (m+1), iteratedDeriv j f 0 / ((j.factorial:ℝ)*κ^j) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro j _
    rw [hd j 0 left_mem_uIcc]
    simp only [sub_zero,one_pow,mul_one,smul_eq_mul, div_eq_mul_inv,
      mul_inv_rev, inv_pow]
    ring
  have hi : (∫ θ in (0:ℝ)..1, ((1-θ)^m / (m.factorial:ℝ)) • iteratedDerivWithin (m+1) g U θ) =
      κ⁻¹^(m+1)/(m.factorial:ℝ) *
        ∫ θ in (0:ℝ)..1, (1-θ)^m * iteratedDeriv (m+1) f (θ/κ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [hd _ θ hθ, smul_eq_mul]
    ring
  have h := taylor_integral_remainder (x₀:=(0:ℝ)) (x:=1) (n:=m) (hg (m+1)).contDiffOn
  change g 1 - taylorWithinEval g m U 0 1 = _ at h
  rw [hp,hi] at h
  simpa only [g,mul_one] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
end KdV

open MeasureTheory Finset
namespace KdV
open Stage4

private lemma cycle_weighted_jet {d : ℕ} (q : Profile) (k : ℕ) (y : Fin d → ℝ) :
    Real.exp (-L y)*iteratedDeriv k (F y q) 0 =
      ∑ a ∈ piAntidiag univ k, ((Nat.multinomial univ a : ℝ) *
        shiftedSpatialTerm (0 : Fin d → ℝ) q 0 a) * (Real.exp (-L y) * ∏ i, (y i)^(a i)) := by
  rw [stage4_cycle_spatial_derivative,shiftedTaylorSum,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [shiftedSpatialTerm,zero_mul,add_zero]
  ring

theorem stage4_cycle_jet_integrable {d : ℕ} (hd : 0 < d) (q : Profile) (k : ℕ) :
    Integrable (fun y : Fin d → ℝ => Real.exp (-L y)*iteratedDeriv k (F y q) 0) := by
  simp_rw [cycle_weighted_jet]
  exact integrable_finsetSum _ fun a _ =>
    ((stage4_cycle_moments d k hd).2.2.2.2 a).1.const_mul _

private lemma cycle_jet_integral {d : ℕ} (hd : 0 < d) (q : Profile) (k : ℕ) :
    (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (F y q) 0) =
      ∑ a ∈ piAntidiag univ k, ((Nat.multinomial univ a : ℝ) *
        shiftedSpatialTerm (0 : Fin d → ℝ) q 0 a) * (∫ y : Fin d → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) := by
  simp_rw [cycle_weighted_jet]
  rw [integral_finsetSum _ (fun a _ => ((stage4_cycle_moments d k hd).2.2.2.2 a).1.const_mul _)]
  simp only [integral_const_mul]

theorem stage4_cycle_odd_derivative_integral {d : ℕ} (hd : 0 < d) (q : Profile) (k : ℕ) (hk : Odd k) :
    (∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv k (F y q) 0) = 0 := by
  rw [cycle_jet_integral hd]
  apply sum_eq_zero
  intro a ha
  rw [((stage4_cycle_moments d k hd).2.2.2.2 a).2 ((mem_piAntidiag.mp ha).1.symm ▸ hk),mul_zero]

theorem stage4_cycle_spatial_coefficient (n r : ℕ) (q : Profile) :
    C (n+2) r q = (∑ a ∈ piAntidiag (univ : Finset (Fin (n+1))) (2*r),
      ((∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) /
        (∏ i, ((a i).factorial : ℝ))) *
        shiftedSpatialTerm (0 : Fin (n+1) → ℝ) q 0 a) / (2:ℝ)^(n+2) := by
  unfold C
  change (∫ y : Fin (n+1) → ℝ, _) / _ = _
  rw [cycle_jet_integral (Nat.succ_pos _),mul_comm ((2:ℝ)^(n+2)) _,← div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro a ha
  have fact : (∏ i, ((a i).factorial : ℝ)) * (Nat.multinomial univ a : ℝ) = ((2*r).factorial : ℝ) := by
    exact_mod_cast ((Nat.multinomial_spec univ a).trans (congrArg Nat.factorial (mem_piAntidiag.mp ha).1))
  have hprod : (∏ i, ((a i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by positivity
  have hk : ((2*r).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) *
    shiftedSpatialTerm (0 : Fin (n+1) → ℝ) q 0 a * fact
end KdV

open MeasureTheory Finset
namespace KdV
open Stage4

private theorem cycle_even_pairing (r : ℕ) (q : Profile) :
    (∫ x : ℝ, q x * iteratedDeriv (2*r) (q : ℝ → ℝ) x) = (-1:ℝ)^r * Q r q := by
  induction r generalizing q with
  | zero => simp [Q,pow_two]
  | succ r ih =>
    let g := schwartz_deriv q
    have hg : (g : ℝ → ℝ) = deriv (q : ℝ → ℝ) := rfl
    have hQ : Q r g = Q (r+1) q := by simp only [Q,hg,iteratedDeriv_succ']
    have h := schwartz_integral_mul_deriv_antisymm q (schwartzDerivativeOrder (2*r+1) q)
    have hd : (schwartzDerivativeOrder (2*r+1) q : ℝ → ℝ) = iteratedDeriv (2*r+1) (q : ℝ → ℝ) :=
      coe_schwartzDerivativeOrder _ _
    change (∫ x : ℝ, q x * deriv (schwartzDerivativeOrder (2*r+1) q : ℝ → ℝ) x) =
      -(∫ x : ℝ, (schwartzDerivativeOrder (2*r+1) q : ℝ → ℝ) x * deriv (q : ℝ → ℝ) x) at h
    rw [hd] at h
    calc
      _ = -(∫ x : ℝ, g x * iteratedDeriv (2*r) (g : ℝ → ℝ) x) := by
        rw [show 2*(r+1)=(2*r+1)+1 by omega,iteratedDeriv_succ]
        rw [hg,← iteratedDeriv_succ' (f:=(q : ℝ → ℝ)) (n:=2*r)]
        simpa only [mul_comm] using h
      _ = _ := by rw [ih g,hQ,pow_succ]; ring

private lemma cycle_length_two (y : Fin 1 → ℝ) : L y = 2*|y 0| := by
  simp [L,vertex,sum_range_succ,two_mul]

private lemma cycle_moment_two (r : ℕ) :
    (∫ y : Fin 1 → ℝ, Real.exp (-L y) * y 0 ^ (2*r)) =
      2 * ((2:ℝ)⁻¹)^(2*r+1) * (2*r).factorial := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp e.measurableEmbedding
    (fun t : ℝ => |t|^(2*r) * Real.exp (-(2*|t|)))
  change (∫ y : Fin 1 → ℝ, |y 0|^(2*r) * Real.exp (-(2*|y 0|))) = _ at hp
  calc
    _ = ∫ y : Fin 1 → ℝ, |y 0|^(2*r) * Real.exp (-(2*|y 0|)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [cycle_length_two, pow_abs_two_mul,mul_comm]
    _ = _ := hp.trans (stage4_laplace_abs_moment (by norm_num : (0:ℝ)<2) _)

theorem stage4_cycle_quadratic_coefficient (r : ℕ) (q : Profile) :
    C 2 r q = (-1:ℝ)^r * Q r q / (2:ℝ)^(2*r+2) := by
  classical
  have hsingle : piAntidiag (univ : Finset (Fin 1)) (2*r) = {fun _ => 2*r} := by
    ext a
    rw [mem_piAntidiag,Finset.mem_singleton]
    simp only [Fintype.sum_unique]
    constructor
    · intro ha; funext i; simpa [Subsingleton.elim i default] using ha
    · intro ha; rw [ha]; simp
  have h := stage4_cycle_spatial_coefficient 0 r q
  change C 2 r q = _ at h
  rw [hsingle, sum_singleton] at h
  change C 2 r q = ((∫ y : Fin 1 → ℝ, Real.exp (-L y) * ∏ i, y i^(2*r)) /
    (∏ _ : Fin 1, ((2*r).factorial:ℝ))) *
    shiftedSpatialTerm (0 : Fin 1 → ℝ) q 0 (fun _ => 2*r) / (2:ℝ)^2 at h
  have hmon (y : Fin 1 → ℝ) : (∏ i, y i^(2*r)) = y 0^(2*r) := Fin.prod_univ_one _
  have hfac : (∏ _ : Fin 1, ((2*r).factorial:ℝ)) = ((2*r).factorial:ℝ) := Fin.prod_univ_one _
  simp_rw [hmon,hfac] at h
  have hsp : shiftedSpatialTerm (0 : Fin 1 → ℝ) q 0 (fun _ => 2*r) =
      (∫ x : ℝ, q x * iteratedDeriv (2*r) (q : ℝ → ℝ) x) := by
    simp only [shiftedSpatialTerm, Fintype.prod_unique, zero_mul,add_zero]
  rw [hsp,cycle_even_pairing,cycle_moment_two] at h
  rw [h]
  have hf : ((2*r).factorial:ℝ) ≠ 0 := by positivity
  rw [inv_pow]
  rw [pow_succ (2:ℝ) (2*r+1), pow_succ (2:ℝ) (2*r)]
  field_simp
end KdV

open MeasureTheory Finset Set
namespace KdV.Stage4

/-- The exact remainder in eq:R. The exponent is natural and κ is positive in uses. -/
def cycleTaylorR {d : ℕ} (y : Fin d → ℝ) (q : Profile) (κ : ℝ) (J : ℕ) : ℝ :=
  κ⁻¹^(2*J+2) / ((2*J+1).factorial : ℝ) *
    ∫ θ in (0:ℝ)..1, (1-θ)^(2*J+1) * iteratedDeriv (2*J+2) (F y q) (θ/κ)

/-- Largest sup norm of derivatives through order k, in the real Schwartz seminorms. -/
def cycleDerivativeBound (q : Profile) (k : ℕ) : ℝ :=
  (range (k+1)).sup' (Finset.nonempty_range_add_one) (fun j => SchwartzMap.seminorm ℝ 0 j q)

end KdV.Stage4

namespace KdV
open Stage4

private lemma jet_seminorm_le (q : Profile) (k j : ℕ) (hj : j ≤ k) :
    SchwartzMap.seminorm ℝ 0 j q ≤ cycleDerivativeBound q k :=
  Finset.le_sup' (f := fun i => SchwartzMap.seminorm ℝ 0 i q) (mem_range.mpr (by omega))

/-- The majorant is allowed to depend on the fixed Schwartz profile, uniformly in h and y. -/
theorem stage4_fixed_cycle_derivative_bound {d : ℕ} (q : Profile) (y : Fin d → ℝ) (h : ℝ) (k : ℕ) :
    |iteratedDeriv k (F y q) h| ≤
      (∫ x : ℝ, |q x|) * (cycleDerivativeBound q k)^d * (∑ i, |y i|)^k := by
  classical
  let B := cycleDerivativeBound q k
  let D := (∫ x : ℝ, |q x|)*B^d
  let w := fun a : Fin d → ℕ => (Nat.multinomial univ a : ℝ) * ∏ i, |y i|^a i
  have hw (a) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
  have hsum : (∑ a ∈ piAntidiag univ k, w a) = (∑ i, |y i|)^k :=
    (sum_pow_eq_sum_piAntidiag univ (fun i => |y i|) k).symm
  have hterm (a : Fin d → ℕ) (ha : a ∈ piAntidiag univ k) : |shiftedSpatialTerm y q h a| ≤ D := by
    have horder (i : Fin d) : a i ≤ k := (single_le_sum (fun j _ => Nat.zero_le (a j))
      (mem_univ i)).trans_eq (mem_piAntidiag.mp ha).1
    have hseminorm : spatialSeminorm q a ≤ B^d := by
      simpa only [spatialSeminorm,prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin d))) => apply_nonneg (SchwartzMap.seminorm ℝ 0 (a i)) q)
          (fun i _ => jet_seminorm_le q k (a i) (horder i))
    have hp := (norm_integral_le_integral_norm (spatialIntegrand y q a h)).trans
      (integral_mono (integrable_spatialIntegrand y q a h).norm (q.integrable.norm.mul_const _)
        (norm_spatialIntegrand_le y q a h))
    rw [integral_mul_const] at hp
    change ‖∫ x, spatialIntegrand y q a h x‖ ≤ _
    exact hp.trans (mul_le_mul_of_nonneg_left hseminorm (integral_nonneg fun _ => norm_nonneg _))
  rw [stage4_cycle_spatial_derivative,shiftedTaylorSum]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ piAntidiag univ k, w a * D := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.abs_prod]
      simp_rw [abs_pow]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (hw a)
    _ = _ := by rw [← sum_mul,hsum]; exact mul_comm _ _

theorem stage4_cycle_value_pointwise {d : ℕ} (y : Fin d → ℝ) (q : Profile) (κ : ℝ) (J : ℕ) :
    F y q κ⁻¹ = (∑ j ∈ Finset.range (2*J+2), iteratedDeriv j (F y q) 0 /
      ((j.factorial:ℝ)*κ^j)) + cycleTaylorR y q κ J :=
  stage4_scalar_taylor_integral (F y q) (stage4_cycle_smooth y q) κ (2*J+1)

private theorem unit_taylor_weight (m : ℕ) :
    (∫ θ in (0:ℝ)..1, (1-θ)^m) = ((m:ℝ)+1)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m) 1]
  simp [integral_pow, one_div]

/-- Bound the explicit integral remainder before integrating the exponential in y. -/
theorem stage4_cycle_value_pointwise_error {d : ℕ} (y : Fin d → ℝ) (q : Profile)
    (κ : ℝ) (hκ : 0 < κ) (J : ℕ) :
    |cycleTaylorR y q κ J| ≤
      (∫ x : ℝ, |q x|) * (cycleDerivativeBound q (2*J+2))^d * (∑ i, |y i|)^(2*J+2) /
        (((2*J+2).factorial:ℝ)*κ^(2*J+2)) := by
  let m := 2*J+1
  let D := (∫ x : ℝ, |q x|)*(cycleDerivativeBound q (m+1))^d*(∑ i, |y i|)^(m+1)
  let g := fun θ : ℝ => (1-θ)^m * iteratedDeriv (m+1) (F y q) (θ/κ)
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
    (((contDiff_infty.mp (stage4_cycle_smooth y q) (m+1)).continuous_iteratedDeriv' (m+1)).comp
      (continuous_id.div_const κ))
  have hw : Continuous (fun θ : ℝ => (1-θ)^m*D) := by fun_prop
  have hab : |∫ θ in (0:ℝ)..1, g θ| ≤ (m+1:ℝ)⁻¹ * D := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..1, |g θ| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, (1-θ)^m*D := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable ..) (hw.intervalIntegrable ..)
        intro θ hθ
        rw [show |g θ| = (1-θ)^m * |iteratedDeriv (m+1) (F y q) (θ/κ)| by
          dsimp only [g]; rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ.2) _)]]
        exact mul_le_mul_of_nonneg_left (stage4_fixed_cycle_derivative_bound q y (θ/κ) (m+1))
          (pow_nonneg (sub_nonneg.mpr hθ.2) _)
      _ = _ := by rw [intervalIntegral.integral_mul_const,unit_taylor_weight]
  change |κ⁻¹^(m+1)/(m.factorial:ℝ)*(∫ θ in (0:ℝ)..1,g θ)| ≤ D / _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ κ⁻¹^(m+1)/(m.factorial:ℝ))).trans_eq
  change _ = D/(((m+1).factorial:ℝ)*κ^(m+1))
  have factorial_scale (j : ℕ) (X : ℝ) : κ⁻¹^(j+1)/(j.factorial:ℝ)*(((j:ℝ)+1)⁻¹*X) =
      X / (((j+1).factorial:ℝ)*κ^(j+1)) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  exact factorial_scale m D
end KdV

open MeasureTheory Finset
open scoped ContDiff
namespace KdV
open Stage4

private theorem sum_even_cycle_orders (v : ℕ → ℝ) (hv : ∀ i, v (2*i+1) = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), v j) = ∑ r ∈ Finset.range m, v (2*r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,sum_range_succ,sum_range_succ,hv,ih,sum_range_succ,add_zero]

private theorem cycle_integrated_remainder (n J : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ) :
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y) * cycleTaylorR y q κ J) ∧
    (T κ hκ q (n+2) q - (∑ r ∈ Finset.range (J+1), C (n+2) r q / κ^(2*n+3+2*r)) =
      (∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * cycleTaylorR y q κ J) /
        ((2:ℝ)^(n+2)*κ^(2*n+3))) := by
  let d := n+1
  let m := J+1
  let a := fun (j : ℕ) (y : Fin d → ℝ) => (Real.exp (-L y) * iteratedDeriv j (F y q) 0) /
    ((j.factorial:ℝ)*κ^j)
  let r := fun y : Fin d → ℝ => Real.exp (-L y)*cycleTaylorR y q κ J
  let v := fun j => ∫ y : Fin d → ℝ, a j y
  let f := fun y : Fin d → ℝ => Real.exp (-L y)*F y q κ⁻¹
  let den := (2:ℝ)^(n+2)*κ^(2*n+3)
  have ha (j : ℕ) : Integrable (a j) := (stage4_cycle_jet_integrable (Nat.succ_pos n) q j).div_const _
  have hs := integrable_finsetSum (Finset.range (2*m)) (fun j _ => ha j)
  have res := stage4_rescaled_cycle κ hκ q n
  have hf : Integrable f := res.1
  have hj (y : Fin d → ℝ) : f y = (∑ j ∈ Finset.range (2*m), a j y) + r y := by
    unfold f
    rw [stage4_cycle_value_pointwise y q κ J,mul_add,mul_sum]
    congr 1
    rw [show 2*m=2*J+2 by dsimp [m]; omega]
    apply sum_congr rfl
    intro j _
    dsimp [a]; ring
  have hr : Integrable r := (hf.sub hs).congr (ae_of_all _ fun y => by
    change f y - _ = r y; rw [hj]; ring)
  refine ⟨hr,?_⟩
  have hval : (∫ y, f y) = (∑ j ∈ Finset.range (2*m), v j) + ∫ y, r y := by
    simp_rw [hj]
    rw [integral_add hs hr,integral_finsetSum _ (fun j _ => ha j)]
  have hodd (i : ℕ) : v (2*i+1) = 0 := by
    dsimp only [v,a]
    rw [integral_div,stage4_cycle_odd_derivative_integral (Nat.succ_pos n) q _ ⟨i,by omega⟩,zero_div]
  have hev (i : ℕ) : v (2*i)/den = C (n+2) i q / κ^(2*n+3+2*i) := by
    dsimp only [v,a,den,C]
    rw [integral_div]
    let V := ∫ y : Fin d → ℝ, Real.exp (-L y)*iteratedDeriv (2*i) (F y q) 0
    change V/(((2*i).factorial:ℝ)*κ^(2*i))/((2:ℝ)^(n+2)*κ^(2*n+3)) =
      V/((2:ℝ)^(n+2)*((2*i).factorial:ℝ))/κ^(2*n+3+2*i)
    rw [pow_add κ (2*n+3)]
    ring
  change T κ hκ q (n+2) q - _ = (∫ y, r y)/den
  rw [res.2]
  change (∫ y, f y)/den - _ = _
  rw [hval, sum_even_cycle_orders v hodd m,add_div,sum_div]
  simp_rw [hev]
  ring

private lemma cycle_integrated_error (n J : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ) :
    |(∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * cycleTaylorR y q κ J) /
      ((2:ℝ)^(n+2)*κ^(2*n+3))| ≤
      (∫ x, |q x|) * (cycleDerivativeBound q (2*J+2))^(n+1) * moment (n+2) (2*J+2) /
        ((2:ℝ)^(n+2) * ((2*J+2).factorial : ℝ) * κ^(2*n+2*J+5)) := by
  let k := 2*J+2
  let D := (∫ x : ℝ, |q x|)*(cycleDerivativeBound q k)^(n+1)
  let E := D/((k.factorial:ℝ)*κ^k)
  let g := fun y : Fin (n+1) → ℝ => Real.exp (-L y) * (∑ i, |y i|)^k
  let r := fun y : Fin (n+1) → ℝ => Real.exp (-L y)*cycleTaylorR y q κ J
  have hg : Integrable g := (stage4_cycle_moments (n+1) k (by omega)).2.2.1
  have hr : Integrable r := (cycle_integrated_remainder n J q κ hκ).1
  have hb (y : Fin (n+1) → ℝ) : ‖r y‖ ≤ E * g y := by
    rw [Real.norm_eq_abs,show |r y| = Real.exp (-L y)*|cycleTaylorR y q κ J| by
      dsimp only [r]; rw [abs_mul,abs_of_pos (Real.exp_pos _)]]
    apply (mul_le_mul_of_nonneg_left (stage4_cycle_value_pointwise_error y q κ hκ J) (Real.exp_nonneg _)).trans_eq
    dsimp only [g,E,D,k]
    ring
  have h := (norm_integral_le_integral_norm r).trans (integral_mono hr.norm (hg.const_mul E) hb)
  rw [integral_const_mul,Real.norm_eq_abs] at h
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(n+2)*κ^(2*n+3))]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(n+2)*κ^(2*n+3))).trans_eq
  change (D/((k.factorial:ℝ)*κ^k) * moment (n+2) k) / _ = D*moment (n+2) k / _
  rw [show 2*n+2*J+5 = (2*n+3)+k by dsimp [k]; omega, pow_add]
  ring

/-- Fixed-profile even Taylor expansion of every real cycle, with its integrated remainder. -/
theorem stage4_cycle_value_taylor :
  (∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile) (h : ℝ) (k : ℕ),
    iteratedDeriv k (F y q) h = shiftedTaylorSum y q h k) ∧
  (∀ (d : ℕ) (y : Fin d → ℝ) (q : Profile), ContDiff ℝ ∞ (F y q)) ∧
  (∀ (n J : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ),
    (∀ y : Fin (n+1) → ℝ,
      F y q κ⁻¹ =
        (∑ j ∈ range (2*J+2), iteratedDeriv j (F y q) 0 /
            ((j.factorial : ℝ)*κ^j)) + cycleTaylorR y q κ J) ∧
    (∀ j : ℕ, Integrable (fun y : Fin (n+1) → ℝ =>
      Real.exp (-L y) * iteratedDeriv j (F y q) 0)) ∧
    Integrable (fun y : Fin (n+1) → ℝ => Real.exp (-L y) * cycleTaylorR y q κ J) ∧
    (T κ hκ q (n+2) q - (∑ r ∈ range (J+1), C (n+2) r q / κ^(2*n+3+2*r)) =
      (∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * cycleTaylorR y q κ J) /
        ((2:ℝ)^(n+2)*κ^(2*n+3))) ∧
    |T κ hκ q (n+2) q - (∑ r ∈ range (J+1), C (n+2) r q / κ^(2*n+3+2*r))| ≤
      (∫ x, |q x|) * (cycleDerivativeBound q (2*J+2))^(n+1) * moment (n+2) (2*J+2) /
        ((2:ℝ)^(n+2) * ((2*J+2).factorial : ℝ) * κ^(2*n+2*J+5))) ∧
  (∀ (n r : ℕ) (q : Profile),
    C (n+2) r q = (∑ a ∈ piAntidiag (univ : Finset (Fin (n+1))) (2*r),
      ((∫ y : Fin (n+1) → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) /
        (∏ i, ((a i).factorial : ℝ))) *
        shiftedSpatialTerm (0 : Fin (n+1) → ℝ) q 0 a) / (2:ℝ)^(n+2)) ∧
  (∀ (r : ℕ) (q : Profile), C 2 r q = (-1:ℝ)^r * Q r q / (2:ℝ)^(2*r+2)) := by
  refine ⟨stage4_cycle_spatial_derivative, fun _ y q => stage4_cycle_smooth y q, ?_,
    stage4_cycle_spatial_coefficient, stage4_cycle_quadratic_coefficient⟩
  intro n J q κ hκ
  obtain ⟨hr,he⟩ := cycle_integrated_remainder n J q κ hκ
  refine ⟨fun y => stage4_cycle_value_pointwise y q κ J,
    fun j => stage4_cycle_jet_integrable (Nat.succ_pos n) q j, hr, he, ?_⟩
  rw [he]
  exact cycle_integrated_error n J q κ hκ

end KdV
