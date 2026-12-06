import KdVLean.Stage4.CycleTaylor
import KdVLean.AlphaHighEnergyCoefficients
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The finite triangular regrouping and local polynomial structure of the Stage 4 trace coefficients. -/

noncomputable section

open Finset MeasureTheory
namespace KdV
open Stage4

theorem stage4_P_zero (q : Profile) : P 0 q = 0 := by
  simp [P]

private lemma cycle_sign (j ℓ : ℕ) : (-1:ℝ)^j * (-1:ℝ)^(j+ℓ) = (-1:ℝ)^ℓ := by
  rw [pow_add,← mul_assoc,← pow_add,← two_mul, pow_mul]
  norm_num

theorem stage4_P_normalized (j : ℕ) (q : Profile) :
    (-1:ℝ)^j * P j q / (2:ℝ)^(2*j+3) =
      ∑ ℓ ∈ Icc 3 (j+2), (-1:ℝ)^ℓ / (ℓ:ℝ) * C ℓ (j+2-ℓ) q := by
  have hpow : (2:ℝ)^(2*j+3) ≠ 0 := by positivity
  unfold P
  rw [mul_left_comm, mul_div_cancel_left₀ _ hpow, mul_sum]
  apply sum_congr rfl
  intro ℓ _
  rw [← cycle_sign j ℓ]
  ring

/-- The signed regrouping uses the previously proved bijection of the two triangles. -/
theorem stage4_regroup_trace_values (m : ℕ) (κ : ℝ) (_hκ : 0 < κ) (q : Profile) :
    (∑ ℓ ∈ Icc 3 (m+2), ∑ r ∈ range (m+3-ℓ),
      (-1:ℝ)^ℓ/(ℓ:ℝ)*C ℓ r q / κ^(2*ℓ-1+2*r)) =
      ∑ j ∈ Icc 1 m, (-1:ℝ)^j * P j q / ((2:ℝ)^(2*j+3)*κ^(2*j+3)) := by
  rw [stage4_regroup_coefficients]
  apply sum_congr rfl
  intro j _
  rw [← div_div, stage4_P_normalized, sum_div]
  apply sum_congr rfl
  intro ℓ hℓ
  have h := mem_Icc.mp hℓ
  rw [show 2*ℓ-1+2*(j+2-ℓ)=2*j+3 by omega]

theorem stage4_regroup_nonlinear_values (m : ℕ) (q : Profile) (κ : ℝ) (hκ : 0 < κ) :
    (∑ ℓ ∈ Icc 3 (m+2), ∑ r ∈ range (m+3-ℓ),
      (-1:ℝ)^ℓ*C ℓ r q / ((ℓ:ℝ)*κ^(2*ℓ-1+2*r))) =
    ∑ j ∈ Icc 1 m, (-1:ℝ)^j*P j q/(2*κ)^(2*j+3) := by
  convert stage4_regroup_trace_values m κ hκ q using 1
  · apply sum_congr rfl; intro ℓ _
    apply sum_congr rfl; intro r _
    ring
  · simp only [mul_pow]
end KdV

open Finset MeasureTheory
namespace KdV
open Stage4

/-- The value of a real Schwartz profile at a point is real linear. -/
private def profileEvaluation (x : ℝ) : Profile →ₗ[ℝ] ℝ where
  toFun q := q x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def spatialProduct : (n : ℕ) → (Fin (n+1) → Profile) → Profile
  | 0, p => p 0
  | n+1, p => schwartz_mul (p 0) (spatialProduct n (fun i => p i.succ))

private lemma spatialProduct_apply (n : ℕ) (p : Fin (n+1) → Profile) (x : ℝ) :
    spatialProduct n p x = ∏ i, p i x := by
  induction n with
  | zero => simp [spatialProduct]
  | succ n ih => simp only [spatialProduct,schwartz_mul_apply,ih,Fin.prod_univ_succ]

/-- A product of at least one Schwartz factor itself has Schwartz decay. -/
private def spatialProductMap (n : ℕ) : MultilinearMap ℝ (fun _ : Fin (n+1) => Profile) Profile where
  toFun := spatialProduct n
  map_update_add' p i f g := by
    ext x
    let B := (MultilinearMap.mkPiAlgebra ℝ (Fin (n+1)) ℝ).compLinearMap (fun _ => profileEvaluation x)
    have hval (u : Fin (n+1) → Profile) : B u = ∏ j, u j x := rfl
    simpa only [hval,spatialProduct_apply,add_apply] using B.map_update_add p i f g
  map_update_smul' p i c f := by
    ext x
    let B := (MultilinearMap.mkPiAlgebra ℝ (Fin (n+1)) ℝ).compLinearMap (fun _ => profileEvaluation x)
    have hval (u : Fin (n+1) → Profile) : B u = ∏ j, u j x := rfl
    simpa only [hval,spatialProduct_apply,smul_apply] using B.map_update_smul p i c f

private def spatialDerivativeMap : ℕ → Profile →ₗ[ℝ] Profile
  | 0 => LinearMap.id
  | i+1 => schwartz_deriv.toLinearMap.comp (spatialDerivativeMap i)

private lemma spatialDerivativeMap_apply (i : ℕ) (q : Profile) :
    spatialDerivativeMap i q = schwartzDerivativeOrder i q := by
  induction i with
  | zero => rfl
  | succ i ih => change schwartz_deriv (spatialDerivativeMap i q) = _
                 rw [ih]; rfl

/-- Multilinear physical integral underlying each spatial Taylor coefficient. -/
def stage4SpatialForm {n : ℕ} (a : Fin (n+1) → ℕ) :
    MultilinearMap ℝ (fun _ : Fin (n+1) => Profile) ℝ :=
  (SchwartzMap.integralCLM ℝ (volume : Measure ℝ)).toLinearMap.compMultilinearMap
    ((spatialProductMap n).compLinearMap (fun i => spatialDerivativeMap (a i)))

theorem stage4SpatialForm_apply {n : ℕ} (a : Fin (n+1) → ℕ) (p : Fin (n+1) → Profile) :
    stage4SpatialForm a p = ∫ x : ℝ, ∏ i, iteratedDeriv (a i) (p i : ℝ → ℝ) x := by
  change (∫ x : ℝ, spatialProduct n (fun i => spatialDerivativeMap (a i) (p i)) x) = _
  apply integral_congr_ae
  filter_upwards with x
  rw [spatialProduct_apply]
  apply prod_congr rfl
  intro i _
  rw [spatialDerivativeMap_apply]
  exact congrFun (coe_schwartzDerivativeOrder (a i) (p i)) x

theorem stage4_spatialTerm_eq_form {n : ℕ} (a : Fin n → ℕ) (q : Profile) :
    shiftedSpatialTerm (0 : Fin n → ℝ) q 0 a = stage4SpatialForm (Fin.cons 0 a) (fun _ => q) := by
  rw [stage4SpatialForm_apply]
  simp only [shiftedSpatialTerm, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,iteratedDeriv_zero,
    zero_mul,add_zero]
end KdV

open Finset MeasureTheory
namespace KdV.Stage4

/-- Polynomial restrictions to affine Schwartz lines and one linear derivative on directions. -/
def HasProfilePolynomial (G : Profile → ℝ) : Prop :=
  (∀ q v : Profile, ∃ p : Polynomial ℝ, ∀ ε : ℝ, G (q + ε • v) = p.eval ε) ∧
  ∀ q : Profile, ∃ D : Profile →ₗ[ℝ] ℝ, ∀ v : Profile,
    HasDerivAt (fun ε : ℝ => G (q + ε • v)) (D v) 0
end KdV.Stage4

namespace KdV
open Stage4

private lemma profilePolynomial_zero : HasProfilePolynomial (fun _ => 0) := by
  constructor
  · intro q v; exact ⟨0, by simp⟩
  · intro q; exact ⟨0,fun _ => hasDerivAt_const _ _⟩

private lemma profilePolynomial_add {F G : Profile → ℝ} (hF : HasProfilePolynomial F)
    (hG : HasProfilePolynomial G) : HasProfilePolynomial (fun q => F q + G q) := by
  constructor
  · intro q v
    obtain ⟨p,hp⟩ := hF.1 q v
    obtain ⟨r,hr⟩ := hG.1 q v
    exact ⟨p+r, fun ε => by simp [hp,hr]⟩
  · intro q
    obtain ⟨A,hA⟩ := hF.2 q
    obtain ⟨B,hB⟩ := hG.2 q
    exact ⟨A+B,fun v => (hA v).fun_add (hB v)⟩

private lemma profilePolynomial_scale {F : Profile → ℝ} (c : ℝ) (hF : HasProfilePolynomial F) :
    HasProfilePolynomial (fun q => c*F q) := by
  constructor
  · intro q v
    obtain ⟨p,hp⟩ := hF.1 q v
    exact ⟨Polynomial.C c * p, fun ε => by simp [hp]⟩
  · intro q
    obtain ⟨A,hA⟩ := hF.2 q
    exact ⟨c • A,fun v => (hA v).const_mul c⟩

private lemma profilePolynomial_sum {ι : Type*} (s : Finset ι) (f : ι → Profile → ℝ)
    (hf : ∀ i ∈ s, HasProfilePolynomial (f i)) : HasProfilePolynomial (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using profilePolynomial_zero
  | insert i s hi ih =>
    simpa only [sum_insert hi] using profilePolynomial_add (hf i (mem_insert_self ..))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

/-- Each subset of differentiated slots contributes a monomial whose degree is its cardinality. -/
private lemma affine_slots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : MultilinearMap ℝ (fun _ : ι => Profile) ℝ) (s : Finset ι)
    (q v : ι → Profile) (t : ℝ) :
    B (s.piecewise (t • v) q) = t^s.card * B (s.piecewise v q) := by
  let u := s.piecewise v q
  have he : s.piecewise (t • v) q = s.piecewise (fun i => t • u i) u := by
    ext i x
    by_cases hi : i ∈ s <;> simp [u, hi]
  rw [he, B.map_piecewise_smul]
  simp [u]

theorem stage4_diagonal_form_polynomial {ι : Type*} [Fintype ι]
    (B : MultilinearMap ℝ (fun _ : ι => Profile) ℝ) :
    HasProfilePolynomial (fun p => B (fun _ => p)) := by
  classical
  let δ : Profile →ₗ[ℝ] (ι → Profile) := LinearMap.pi fun _ => LinearMap.id
  constructor
  · intro q v
    let p : Polynomial ℝ := ∑ s : Finset ι, Polynomial.C (B (s.piecewise (δ v) (δ q))) * Polynomial.X^s.card
    refine ⟨p,fun ε => ?_⟩
    change B (δ (q+ε • v)) = _
    rw [map_add,map_smul,add_comm,B.map_add_univ]
    simp only [affine_slots,p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    apply sum_congr rfl; intro s _; ring
  · intro q
    refine ⟨(B.linearDeriv (δ q)).comp δ,?_⟩
    intro v
    let Q := δ q
    let V := δ v
    let A := B.linearDeriv Q V
    let sets := univ.filter (fun s : Finset ι => 2 ≤ s.card)
    let coeff := fun s : Finset ι => B (s.piecewise V Q)
    have he (t : ℝ) : B (δ (q+t • v)) = B Q + t*A + ∑ s ∈ sets, t^s.card*coeff s := by
      rw [map_add,map_smul, B.map_add_eq_map_add_linearDeriv_add, map_smul]
      simp only [smul_eq_mul,affine_slots]
      rfl
    have hslot (s : Finset ι) (hs : s ∈ sets) :
        HasDerivAt (fun t : ℝ => t^s.card * coeff s) 0 0 := by
      have hcard : 2 ≤ s.card := (mem_filter.mp hs).2
      simpa only [zero_pow (by omega : s.card-1 ≠ 0),mul_zero,zero_mul] using
        (hasDerivAt_pow s.card (0:ℝ)).mul_const (coeff s)
    have hsum := HasDerivAt.fun_sum hslot
    have hlin := ((hasDerivAt_id (0:ℝ)).mul_const A).const_add (B Q)
    change HasDerivAt (fun t : ℝ => B (δ (q+t • v))) A 0
    simp_rw [he]
    simpa only [id_eq,one_mul, Finset.sum_const_zero,add_zero] using hlin.fun_add hsum
end KdV

open Finset MeasureTheory
namespace KdV.Stage4
/-- The local spatial form of an even cycle coefficient, with its factorials. -/
def cycleSpatialCoefficient (ℓ r : ℕ) (q : Profile) : ℝ :=
  (∑ a ∈ piAntidiag (univ : Finset (Fin (ℓ-1))) (2*r),
    ((∫ y : Fin (ℓ-1) → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) /
      ∏ i, ((a i).factorial:ℝ)) * shiftedSpatialTerm (0 : Fin (ℓ-1) → ℝ) q 0 a) / (2:ℝ)^ℓ
end KdV.Stage4
namespace KdV
open Stage4

theorem stage4_C_eq_spatial (ℓ r : ℕ) (hℓ : 2 ≤ ℓ) (q : Profile) : C ℓ r q = cycleSpatialCoefficient ℓ r q := by
  obtain ⟨n,rfl⟩ : ∃ n, ℓ = n+2 := ⟨ℓ-2,by omega⟩
  exact stage4_cycle_spatial_coefficient n r q

theorem stage4_C_polynomial (ℓ r : ℕ) (hℓ : 2 ≤ ℓ) : HasProfilePolynomial (C ℓ r) := by
  have he : C ℓ r = fun q => ((2:ℝ)^ℓ)⁻¹ * (∑ a ∈ piAntidiag (univ : Finset (Fin (ℓ-1))) (2*r),
    ((∫ y : Fin (ℓ-1) → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) /
      ∏ i, ((a i).factorial:ℝ)) * stage4SpatialForm (Fin.cons 0 a) (fun _ => q)) := by
    funext q
    rw [stage4_C_eq_spatial ℓ r hℓ,cycleSpatialCoefficient,div_eq_inv_mul]
    simp_rw [stage4_spatialTerm_eq_form]
  rw [he]
  apply profilePolynomial_scale
  apply profilePolynomial_sum
  intro a _
  exact profilePolynomial_scale _ (stage4_diagonal_form_polynomial _)

theorem stage4_P_polynomial (m : ℕ) : HasProfilePolynomial (P m) := by
  unfold P
  apply profilePolynomial_scale
  apply profilePolynomial_sum
  intro ℓ hℓ
  exact profilePolynomial_scale _ (stage4_C_polynomial ℓ _ ((by decide : 2 ≤ 3).trans (mem_Icc.mp hℓ).1))

theorem stage4_P_directional_normalized (m : ℕ) (q v : Profile) :
    (-1:ℝ)^m/(2:ℝ)^(2*m+3)*deriv (fun ε : ℝ => P m (q+ε • v)) 0 =
      ∑ ℓ ∈ Icc 3 (m+2), (-1:ℝ)^ℓ/(ℓ:ℝ)*deriv (fun ε : ℝ => C ℓ (m+2-ℓ) (q+ε • v)) 0 := by
  let c := fun ℓ => deriv (fun ε : ℝ => C ℓ (m+2-ℓ) (q+ε • v)) 0
  have hd (ℓ : ℕ) (hℓ : ℓ ∈ Icc 3 (m+2)) :
      HasDerivAt (fun ε : ℝ => C ℓ (m+2-ℓ) (q+ε • v)) (c ℓ) 0 := by
    obtain ⟨D,hD⟩ := (stage4_C_polynomial ℓ (m+2-ℓ) ((by decide : 2 ≤ 3).trans (mem_Icc.mp hℓ).1)).2 q
    exact (hD v).differentiableAt.hasDerivAt
  have hp := (HasDerivAt.fun_sum (fun ℓ hℓ => (hd ℓ hℓ).const_mul ((-1:ℝ)^(m+ℓ)/(ℓ:ℝ)))).const_mul ((2:ℝ)^(2*m+3))
  change HasDerivAt (fun ε : ℝ => P m (q+ε • v)) _ 0 at hp
  rw [hp.deriv,← mul_assoc, div_mul_cancel₀ _ (by positivity),mul_sum]
  apply sum_congr rfl
  intro ℓ _
  change (-1:ℝ)^m*((-1:ℝ)^(m+ℓ)/(ℓ:ℝ)*c ℓ)=(-1:ℝ)^ℓ/(ℓ:ℝ)*c ℓ
  rw [← cycle_sign m ℓ]
  ring

/-- Finite regrouping and the genuine local polynomial coefficients of the trace hierarchy. -/
theorem stage4_polynomial_coefficients :
  (∀ (m : ℕ) (b : ℕ → ℕ → ℝ),
    (∑ ℓ ∈ Icc 3 (m+2), ∑ r ∈ range (m+3-ℓ), b ℓ r) =
      ∑ j ∈ Icc 1 m, ∑ ℓ ∈ Icc 3 (j+2), b ℓ (j+2-ℓ)) ∧
  (∀ q : Profile, P 0 q = 0) ∧
  (∀ (ℓ r : ℕ), 2 ≤ ℓ → ∀ q : Profile, C ℓ r q = cycleSpatialCoefficient ℓ r q) ∧
  (∀ (m : ℕ) (q : Profile), H m q = Q m q + P m q ∧
    P m q = (2:ℝ)^(2*m+3) * ∑ ℓ ∈ Icc 3 (m+2),
      (-1:ℝ)^(m+ℓ)/(ℓ:ℝ) * cycleSpatialCoefficient ℓ (m+2-ℓ) q) ∧
  (∀ (m : ℕ) (κ : ℝ), 0 < κ → ∀ q : Profile,
    (∑ ℓ ∈ Icc 3 (m+2), ∑ r ∈ range (m+3-ℓ),
      (-1:ℝ)^ℓ/(ℓ:ℝ)*C ℓ r q / κ^(2*ℓ-1+2*r)) =
      ∑ j ∈ Icc 1 m, (-1:ℝ)^j * P j q / ((2:ℝ)^(2*j+3)*κ^(2*j+3))) ∧
  (∀ (ℓ r : ℕ), 2 ≤ ℓ → HasProfilePolynomial (C ℓ r)) ∧
  (∀ m : ℕ, HasProfilePolynomial (P m)) ∧
  (∀ (m : ℕ) (q v : Profile), (-1:ℝ)^m/(2:ℝ)^(2*m+3) *
    deriv (fun ε : ℝ => P m (q + ε • v)) 0 =
      ∑ ℓ ∈ Icc 3 (m+2), (-1:ℝ)^ℓ/(ℓ:ℝ) *
        deriv (fun ε : ℝ => C ℓ (m+2-ℓ) (q + ε • v)) 0) := by
  refine ⟨stage4_regroup_coefficients, stage4_P_zero, stage4_C_eq_spatial, ?_,
    stage4_regroup_trace_values, stage4_C_polynomial, stage4_P_polynomial, stage4_P_directional_normalized⟩
  intro m q
  refine ⟨rfl,?_⟩
  unfold P
  congr 1
  apply sum_congr rfl
  intro ℓ hℓ
  rw [stage4_C_eq_spatial ℓ _ ((by decide : 2 ≤ 3).trans (mem_Icc.mp hℓ).1)]

end KdV
