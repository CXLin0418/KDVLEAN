import KdVLean.Stage4.DenseProfileExtension
import KdVLean.Stage4.LowerPolynomial
import KdVLean.Stage4.CubicCoefficient
import KdVLean.SobolevFourierTails
import KdVLean.MassHamiltonian

/-! Finite diagonal multilinear extensions in the real Sobolev completions. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace KdV.Stage4
abbrev SobForm (s : ℝ) (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => SobolevReal s) ℝ
abbrev SobTerm (s : ℝ) := Σ n : ℕ, SobForm s n
def evalSobTerms {s : ℝ} (terms : List (SobTerm s)) (u : SobolevReal s) : ℝ :=
  (terms.map (fun t => t.2 (fun _ => u))).sum
def HasSobPolynomial (s : ℝ) (G : Profile → ℝ) : Prop :=
  ∃ terms : List (SobTerm s), ∀ q : Profile, evalSobTerms terms (schwartzToSobolevReal s q) = G q


theorem evalSobTerms_smooth {s : ℝ} (terms : List (SobTerm s)) :
    ContDiff ℝ ∞ (evalSobTerms terms) := by
  induction terms with
  | nil => exact contDiff_const
  | cons t ts ih =>
    exact (t.2.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).add ih

private theorem polynomial_zero (s : ℝ) : HasSobPolynomial s (fun _ => 0) :=
  ⟨[],fun _ => rfl⟩

private theorem polynomial_add {s : ℝ} {f g : Profile → ℝ}
    (hf : HasSobPolynomial s f) (hg : HasSobPolynomial s g) : HasSobPolynomial s (fun q => f q+g q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a++b,fun q => ?_⟩
  change _ = f q+g q
  rw [← ha q,← hb q]; simp [evalSobTerms]

private theorem polynomial_scale {s : ℝ} {f : Profile → ℝ} (c : ℝ)
    (hf : HasSobPolynomial s f) : HasSobPolynomial s (fun q => c*f q) := by
  obtain ⟨t,h⟩ := hf
  let scale (a : SobTerm s) : SobTerm s := ⟨a.1,c • a.2⟩
  refine ⟨t.map scale,fun q => ?_⟩
  change _ = c*f q
  rw [← h q]
  clear h
  generalize schwartzToSobolevReal s q = u
  induction t with
  | nil => simp [evalSobTerms]
  | cons a t ih =>
    change c*a.2 (fun _ => u)+evalSobTerms (t.map scale) u =
      c*(a.2 (fun _ => u)+evalSobTerms t u)
    rw [ih,mul_add]

private theorem polynomial_sum {s : ℝ} {ι : Type*} (u : Finset ι) (f : ι → Profile → ℝ)
    (h : ∀ i ∈ u, HasSobPolynomial s (f i)) : HasSobPolynomial s (fun q => ∑ i ∈ u, f i q) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using polynomial_zero s
  | insert i u hi ih =>
    simpa only [sum_insert hi] using polynomial_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem polynomial_of_form {s : ℝ} {n : ℕ} {G : Profile → ℝ} (B : SobForm s n)
    (h : ∀ q, B (fun _ => schwartzToSobolevReal s q) = G q) : HasSobPolynomial s G :=
  ⟨[⟨n,B⟩], fun q => by simpa only [evalSobTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h q⟩

/-- Convert a product of manuscript norms before extending each slot by density. -/
private theorem extend_norm4_form (d n : ℕ) (B : MultilinearMap ℝ (fun _ : Fin n => Profile) ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ p, |B p| ≤ K*∏ i, norm4 (d:ℝ) (p i)) :
    ∃ G : SobForm d n, ∀ p : Fin n → Profile, G (fun i => schwartzToSobolevReal (d:ℝ) (p i)) = B p := by
  let c := Real.sqrt (max 1 ((4:ℝ)^(d:ℝ)))
  apply extend_profile_form (d:ℝ) n B (K*c^n) (mul_nonneg hK (pow_nonneg (Real.sqrt_nonneg _) _))
  intro p
  apply (hb p).trans
  have h := prod_le_prod₀ (s:=univ) (fun i _ => Real.sqrt_nonneg _)
    (fun i _ => (stage4_norm_comparison (d:ℝ) (p i)).2)
  apply (mul_le_mul_of_nonneg_left h hK).trans_eq
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,c,mul_assoc]

private theorem extend_spatial (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n+1)
    (a : Fin (n+1) → ℕ) (ha : (∑ i, a i) ≤ 2*d) :
    ∃ G : SobForm d (n+1), ∀ p : Fin (n+1) → Profile,
      G (fun i => schwartzToSobolevReal (d:ℝ) (p i)) = stage4SpatialForm a p := by
  apply extend_norm4_form d _ _ (shiftConstant d (n+1)) (stage4_shiftConstant_nonneg ..)
  intro p
  simpa only [stage4SpatialForm_apply,Pi.zero_apply,add_zero] using stage4_shifted_product d (n+1) hd hn a ha 0 p

theorem quadratic_sobolev_form (m : ℕ) : ∃ B : SobForm m 2, ∀ q : Profile,
    B (fun _ => schwartzToSobolevReal (m:ℝ) q) = Q m q := by
  let a := fun _ : Fin 2 => m
  have hl (q : Profile) : ‖(schwartzDerivativeOrder m q).toLp 2 (volume : Measure ℝ)‖ ≤ norm4 (m:ℝ) q := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [schwartz_real_norm_toL2_sq]
    simpa only [coe_schwartzDerivativeOrder,norm4] using stage4_derivative_sq_integral_le m m le_rfl q
  have hb (p : Fin 2 → Profile) : |stage4SpatialForm a p| ≤ 1*∏ i, norm4 (m:ℝ) (p i) := by
    let g := fun i : Fin 2 => schwartzDerivativeOrder m (p i)
    have he : inner ℝ ((g 0).toLp 2 volume) ((g 1).toLp 2 volume) = stage4SpatialForm a p := by
      rw [real_L2_inner_eq_integral,stage4SpatialForm_apply]
      apply integral_congr_ae
      filter_upwards [(g 0).coeFn_toLp 2 volume,(g 1).coeFn_toLp 2 volume] with x h0 h1
      rw [h0,h1,Fin.prod_univ_two]
      simp only [g,coe_schwartzDerivativeOrder,a]
    rw [← he,one_mul,Fin.prod_univ_two]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hl _) (hl _) (norm_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨B,h⟩ := extend_norm4_form m 2 (stage4SpatialForm a) 1 zero_le_one hb
  refine ⟨B,fun q => (h (fun _ => q)).trans ?_⟩
  simp [stage4SpatialForm_apply,Q,a,pow_two]


private theorem C_extension (d ℓ r : ℕ) (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ) (hr : r ≤ d) :
    HasSobPolynomial (d:ℝ) (C ℓ r) := by
  have he : C ℓ r = fun q => ((2:ℝ)^ℓ)⁻¹ * (∑ a ∈ piAntidiag (univ : Finset (Fin (ℓ-1))) (2*r),
    ((∫ y : Fin (ℓ-1) → ℝ, Real.exp (-L y)*∏ i, (y i)^(a i)) / ∏ i, ((a i).factorial:ℝ)) *
      stage4SpatialForm (Fin.cons 0 a) (fun _ => q)) := by
    funext q
    rw [stage4_C_eq_spatial ℓ r hℓ,cycleSpatialCoefficient,div_eq_inv_mul]
    simp_rw [stage4_spatialTerm_eq_form]
  rw [he]
  apply polynomial_scale
  apply polynomial_sum
  intro a ha
  apply polynomial_scale
  have hsum := (mem_piAntidiag.mp ha).1
  have horder : (∑ i, Fin.cons 0 a i) ≤ 2*d := by
    rw [Fin.sum_univ_succ]
    simpa using (hsum.le.trans (by omega : 2*r ≤ 2*d))
  obtain ⟨B,hB⟩ := extend_spatial d (ℓ-1) hd (by omega) (Fin.cons 0 a) horder
  exact polynomial_of_form B (fun q => hB (fun _ => q))

private theorem P_extension_many (d m : ℕ) (hd : 1 ≤ d) (hm : m-1 ≤ d) :
    HasSobPolynomial (d:ℝ) (P m) := by
  unfold P
  apply polynomial_scale
  apply polynomial_sum
  intro ℓ hℓ
  obtain ⟨hl,hu⟩ := mem_Icc.mp hℓ
  exact polynomial_scale _ (C_extension d ℓ (m+2-ℓ) hd (by omega) (by omega))

private theorem P_one_extension : HasSobPolynomial 1 (P 1) := by
  let a := fun _ : Fin 3 => (0:ℕ)
  obtain ⟨B,hB⟩ := extend_spatial 1 2 (by decide) (by decide) a (by simp [a])
  have eqP : P 1 = fun q => 2*stage4SpatialForm a (fun _ => q) := by
    funext q
    rw [stage4_P_one,stage4SpatialForm_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp [a]
  rw [eqP]
  have hc : HasSobPolynomial ((1:ℕ):ℝ) (fun q => stage4SpatialForm a (fun _ => q)) :=
    polynomial_of_form B (fun q => hB (fun _ => q))
  simpa only [Nat.cast_one] using polynomial_scale 2 hc

private theorem P_extension_order (m : ℕ) : HasSobPolynomial (m:ℝ) (P m) := by
  rcases m with _ | m
  · simpa only [Nat.cast_zero,show P 0 = fun _ => 0 from funext stage4_P_zero] using polynomial_zero 0
  · cases m with
    | zero => simpa only [Nat.zero_add,Nat.cast_one] using P_one_extension
    | succ j => exact P_extension_many _ _ (by omega) (by omega)

end KdV.Stage4

namespace KdV
open Stage4
theorem stage4_sobolev_polynomial_extensions :
  (∀ m : ℕ, ∃ B : SobForm m 2, ∀ q : Profile,
    B (fun _ => schwartzToSobolevReal (m:ℝ) q) = Q m q) ∧
  (∀ m : ℕ, 2 ≤ m → HasSobPolynomial ((m-1:ℕ):ℝ) (P m)) ∧
  HasSobPolynomial 1 (P 1) ∧ (∀ q : Profile, P 0 q = 0) ∧
  (∀ m : ℕ, HasSobPolynomial m (H m)) ∧
  (∀ (s : ℝ) (terms : List (SobTerm s)), ContDiff ℝ ∞ (evalSobTerms terms)) := by
  refine ⟨quadratic_sobolev_form,fun m hm => P_extension_many (m-1) m (by omega) le_rfl,
    P_one_extension,stage4_P_zero,?_,fun _ => evalSobTerms_smooth⟩
  intro m
  obtain ⟨B,hB⟩ := quadratic_sobolev_form m
  exact polynomial_add (polynomial_of_form B hB) (P_extension_order m)

end KdV
