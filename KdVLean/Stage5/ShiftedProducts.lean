import KdVLean.Stage5.ShiftedEmbedding
import KdVLean.Stage5.CycleDerivatives

/-! Products of shifted spatial derivatives over one full period. -/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace KdV.Stage5

/-- Redistributing excess derivatives costs at most ℓ−1 per step; two slots use L². -/
def shiftConstant (d ℓ : ℕ) : ℝ :=
  ((ℓ - 1 : ℕ) : ℝ) ^ d * periodicEmbeddingConstant ^ (ℓ - 2)

private def slot (f : Profile) (a : ℕ) (b x : ℝ) : ℝ :=
  (f.spatialDeriv a).pullback (x+b)

private theorem continuous_slot (f : Profile) (a : ℕ) (b : ℝ) : Continuous (slot f a b) :=
  (f.spatialDeriv a).smooth.continuous.comp (continuous_id.add continuous_const)

private theorem slot_periodic (f : Profile) (a : ℕ) (b : ℝ) : Function.Periodic (slot f a b) 1 :=
  fun x => congrArg ((f.spatialDeriv a).translate b).toContinuousMap (AddCircle.coe_add_period (1 : ℝ) x)

private theorem slot_deriv (f : Profile) (a : ℕ) (b x : ℝ) :
    HasDerivAt (slot f a b) (slot f (a+1) b x) x := by
  have h : HasDerivAt (iteratedDeriv a f.pullback) (iteratedDeriv (a+1) f.pullback (x+b)) (x+b) := by
    rw [iteratedDeriv_succ]
    exact ((f.spatialDeriv a).smooth.differentiable (by simp) _).hasDerivAt
  change HasDerivAt (fun t => iteratedDeriv a f.pullback (t+b)) (iteratedDeriv (a+1) f.pullback (x+b)) x
  simpa only [Function.comp_def, id_eq, mul_one] using h.comp x ((hasDerivAt_id x).add_const b)

private def productIntegral {ℓ : ℕ} (a : Fin ℓ → ℕ) (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :=
  ∫ x in (0 : ℝ)..1, ∏ j, slot (f j) (a j) (b j) x

private theorem product_cont {ℓ : ℕ} (a : Fin ℓ → ℕ) (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :
    Continuous (fun x => ∏ j, slot (f j) (a j) (b j) x) :=
  continuous_finsetProd _ fun j _ => continuous_slot (f j) (a j) (b j)

private def bump {ℓ : ℕ} (a : Fin ℓ → ℕ) (i j : Fin ℓ) : ℕ :=
  a j + if j = i then 1 else 0

private theorem sum_bump {ℓ : ℕ} (a : Fin ℓ → ℕ) (i : Fin ℓ) :
    ∑ j, bump a i j = (∑ j, a j) + 1 := by simp [bump, Finset.sum_add_distrib]

/-- Each IBP moves one excess derivative to one of precisely ℓ−1 other slots. -/
private theorem redistribute_excess {ℓ d : ℕ} (i : Fin ℓ) (T : (Fin ℓ → ℕ) → ℝ) (C : ℝ)
    (hzero : ∀ a, ∑ j, T (bump a j) = 0)
    (hbalanced : ∀ a, (∑ j, a j) ≤ 2*d → (∀ j, a j ≤ d) → |T a| ≤ C)
    (v : ℕ) (a : Fin ℓ → ℕ) (ht : (∑ j, a j) ≤ 2*d) (hi : a i = d+v) :
    |T a| ≤ ((ℓ-1 : ℕ):ℝ)^v * C := by
  classical
  induction v generalizing a with
  | zero =>
    simp only [pow_zero, one_mul]
    apply hbalanced a ht
    intro j
    by_cases hji : j = i
    · simpa [hji] using hi.le
    · have hpair := Finset.single_le_sum (f := a) (fun k _ => Nat.zero_le (a k))
          (by simp [hji] : j ∈ Finset.univ.erase i)
      have hsum := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
      omega
  | succ v ih =>
    let e := Function.update a i (a i - 1)
    have horig : bump e i = a := by
      funext j
      by_cases h : j = i
      · subst j
        simp [bump, e]
        omega
      · simp [bump,e,h]
    have hsum := (sum_bump e i).symm.trans (congrArg (fun b : Fin ℓ → ℕ => ∑ j, b j) horig)
    let s := Finset.univ.erase i
    have hcancel := Finset.sum_erase_add Finset.univ (fun j => T (bump e j)) (Finset.mem_univ i)
    rw [horig, hzero] at hcancel
    have hneg : T a = -(∑ j ∈ s, T (bump e j)) := by dsimp [s]; linarith
    calc
      |T a| = |∑ j ∈ s, T (bump e j)| := by rw [hneg,abs_neg]
      _ ≤ ∑ j ∈ s, |T (bump e j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, ((ℓ-1:ℕ):ℝ)^v * C := by
        refine Finset.sum_le_sum (fun j hj => ih _ ?_ ?_)
        · rw [sum_bump, hsum]; exact ht
        · have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [bump,e,hij]
          omega
      _ = _ := by simp [s,Finset.card_erase_of_mem,pow_succ]; ring

/-- At most two indices saturate the derivative order under Σa≤2d. -/
private theorem select_two_factors {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ)
    (a : Fin ℓ → ℕ) (ht : (∑ j, a j) ≤ 2*d) :
    ∃ u w : Fin ℓ, u ≠ w ∧ ∀ j, j ≠ u → j ≠ w → a j < d := by
  classical
  let S := Finset.univ.filter (fun j => d ≤ a j)
  have h₁ : S.card * d ≤ ∑ j ∈ S, a j :=
    S.card_nsmul_le_sum a d (fun j hj => (Finset.mem_filter.mp hj).2)
  have h₂ := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ S)
  have hc : S.card ≤ 2 := by nlinarith
  obtain ⟨v, hSv, _, hv⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hc (by simpa using hℓ)
  obtain ⟨u,w,huw,rfl⟩ := Finset.card_eq_two.mp hv
  refine ⟨u,w,huw,fun j hju hjw => ?_⟩
  by_contra! h
  have hj := hSv (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)
  simp [hju,hjw] at hj

private theorem bump_sum_zero {ℓ : ℕ} (a : Fin ℓ → ℕ) (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :
    (∑ j, productIntegral (bump a j) b f) = 0 := by
  classical
  let g := fun j => slot (f j) (a j) (b j)
  let D := fun x : ℝ => ∑ i, ∏ j, slot (f j) (bump a i j) (b j) x
  have hD : Continuous D := continuous_finsetSum _ fun i _ => product_cont (bump a i) b f
  have hd (x : ℝ) : HasDerivAt (fun t => ∏ j, g j t) (D x) x := by
    have hp := HasDerivAt.fun_finsetProd (u := univ) (f := g) (fun j _ => slot_deriv (f j) (a j) (b j) x)
    convert hp using 1
    apply sum_congr rfl
    intro i _
    rw [← prod_erase_mul univ (fun j => slot (f j) (bump a i j) (b j) x) (mem_univ i)]
    simp only [bump, smul_eq_mul]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [g, (mem_erase.mp hj).1]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun x _ => hd x) (hD.intervalIntegrable 0 1)
  have he (j) : g j 1 = g j 0 := by
    simpa only [zero_add] using slot_periodic (f j) (a j) (b j) 0
  simp only [he, sub_self] at h
  simpa only [D, intervalIntegral.integral_finsetSum
    (fun i _ => (product_cont (bump a i) b f).intervalIntegrable 0 1), productIntegral] using h

private theorem slot_L2 (d a : ℕ) (ha : a ≤ d) (f : Profile) (b : ℝ) :
    Real.sqrt (∫ x in (0 : ℝ)..1, |slot f a b x| ^ 2) ≤ norm4 d f := by
  let P := fun x : ℝ => (f.spatialDeriv a).pullback x ^ 2
  have hp : Function.Periodic P 1 := fun x => congrArg (fun z => ((f.spatialDeriv a).toContinuousMap z)^2)
    (AddCircle.coe_add_period (1 : ℝ) x)
  have hshift : (∫ x in (0 : ℝ)..1, P (x+b)) = ∫ x in (0 : ℝ)..1, P x := by
    simpa only [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 b] using hp.intervalIntegral_add_eq b 0
  simp only [sq_abs]
  change Real.sqrt (∫ x in (0 : ℝ)..1, P (x+b)) ≤ _
  rw [hshift]
  exact derivative_L2_le_shifted d a f ha

private theorem pair_bound (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, |f x| * |g x|) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, |f x|^2) * Real.sqrt (∫ x in (0 : ℝ)..1, |g x|^2) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hlp (v : ℝ → ℝ) (hv : Continuous v) : MemLp (fun x => |v x|) 2 μ :=
    (memLp_two_iff_integrable_sq hv.abs.aestronglyMeasurable).2 ((hv.abs.pow 2).intervalIntegrable 0 1).1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (μ := μ)
    (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ fun x => abs_nonneg (f x))
    (ae_of_all _ fun x => abs_nonneg (g x)) (by simpa using hlp _ hf) (by simpa using hlp _ hg)
  simpa only [intervalIntegral.integral_of_le zero_le_one, μ, Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private theorem balanced_product {ℓ d : ℕ} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ)
    (a : Fin ℓ → ℕ) (ht : (∑ j, a j) ≤ 2*d) (ha : ∀ j, a j ≤ d)
    (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :
    |productIntegral a b f| ≤ periodicEmbeddingConstant^(ℓ-2) * ∏ j, norm4 (d : ℝ) (f j) := by
  classical
  obtain ⟨u,w,huw,hlow⟩ := select_two_factors hd hℓ a ht
  let g := fun j => slot (f j) (a j) (b j)
  let R := fun j => norm4 (d : ℝ) (f j)
  let t := (Finset.univ.erase u).erase w
  have hw : w ∈ Finset.univ.erase u := mem_erase.mpr ⟨huw.symm,mem_univ _⟩
  have hR (j) : 0 ≤ R j := Real.sqrt_nonneg _
  have hK : 0 ≤ periodicEmbeddingConstant := Real.sqrt_nonneg _
  have split (F : Fin ℓ → ℝ) : (∏ j, F j) = F u * F w * ∏ j ∈ t, F j := by
    rw [← mul_prod_erase univ F (mem_univ u), ← mul_prod_erase (univ.erase u) F hw, mul_assoc]
  let c := ∏ j ∈ t, periodicEmbeddingConstant * R j
  have hc : 0 ≤ c := prod_nonneg fun j _ => mul_nonneg hK (hR j)
  have hpt (x : ℝ) : |∏ j, g j x| ≤ |g u x| * |g w x| * c := by
    rw [abs_prod, split]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => ?_)
    have hjw := mem_erase.mp hj
    have h := derivative_sup_le_shifted d (a j) (f j) (hlow _ (mem_erase.mp hjw.2).1 hjw.1)
    exact ((f j).spatialDeriv (a j)).toContinuousMap.norm_coe_le_norm ((x + b j : ℝ) : UnitAddCircle) |>.trans h
  have hg (j) : Continuous (g j) := continuous_slot _ _ _
  have hcard : t.card = ℓ-2 := by simp [t,Finset.card_erase_of_mem,hw]; omega
  calc
    |productIntegral a b f| ≤ ∫ x in (0 : ℝ)..1, |∏ j, g j x| := by
      simpa only [productIntegral, intervalIntegral.integral_of_le zero_le_one, g] using
        (abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc 0 1)) (f := fun x => ∏ j, g j x))
    _ ≤ ∫ x in (0 : ℝ)..1, |g u x| * |g w x| * c :=
      intervalIntegral.integral_mono_on zero_le_one ((product_cont a b f).abs.intervalIntegrable _ _)
        (((hg u).abs.mul (hg w).abs).mul_const c |>.intervalIntegrable _ _) (fun x _ => hpt x)
    _ = (∫ x in (0 : ℝ)..1, |g u x| * |g w x|) * c := by rw [intervalIntegral.integral_mul_const]
    _ ≤ (R u * R w) * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact (pair_bound _ _ (hg u) (hg w)).trans (mul_le_mul (slot_L2 _ _ (ha u) _ _)
        (slot_L2 _ _ (ha w) _ _) (Real.sqrt_nonneg _) (hR u))
    _ = _ := by rw [split (fun j => norm4 (d : ℝ) (f j))]; simp [c, prod_mul_distrib, hcard, R]; ring

theorem periodic_shifted_product : ∀ (d ℓ : ℕ), 1 ≤ d → 2 ≤ ℓ → ∀ a : Fin ℓ → ℕ, (∑ j, a j) ≤ 2*d →
    ∀ (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile),
      |∫ x in Set.Ico (0 : ℝ) 1, ∏ j, iteratedDeriv (a j) (f j).pullback (x + b j)| ≤
        shiftConstant d ℓ * ∏ j, norm4 (d : ℝ) (f j) := by
  intro d ℓ hd hℓ a ht b f
  classical
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let C := periodicEmbeddingConstant^(ℓ-2) * ∏ j, norm4 (d:ℝ) (f j)
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Finset.prod_nonneg (fun j _ => Real.sqrt_nonneg _))
  have hl : (1:ℝ) ≤ ((ℓ-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ ℓ-1 by omega)
  suffices h : |productIntegral a b f| ≤ ((ℓ-1:ℕ):ℝ)^d * C by
    change |productIntegral a b f| ≤ _
    calc
      _ ≤ _ := h
      _ = _ := by unfold C shiftConstant; ring
  by_cases ha : ∀ j, a j ≤ d
  · exact (balanced_product hd hℓ a ht ha b f).trans
      (le_mul_of_one_le_left hC (one_le_pow₀ hl))
  · push Not at ha
    obtain ⟨i,hi⟩ := ha
    have hai := (Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans ht
    have he := redistribute_excess i (fun e => productIntegral e b f) C
      (fun e => bump_sum_zero e b f)
      (fun e he hbal => balanced_product hd hℓ e he hbal b f)
      (a i-d) a ht (by omega)
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) hC)

/-- Apply the shifted product estimate with an undifferentiated, unshifted first slot. -/
private theorem shifted_spatial_term_le (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (B : ℝ) (q : Profile) (hB : norm4 (d:ℝ) q ≤ B) (h : ℝ) (y : Fin n → ℝ)
    (a : Fin n → ℕ) (ha : (∑ i, a i) ≤ 2*d) :
    |shiftedSpatialTerm y q h a| ≤ shiftConstant d (n+1) * B^(n+1) := by
  have horders : (∑ i, (Fin.cons 0 a) i) ≤ 2*d := by
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add] using ha
  have hp := periodic_shifted_product d (n+1) hd (by omega) (Fin.cons 0 a) horders
    (Fin.cons 0 (fun j => h*y j)) (fun _ => q)
  have hK : 0 ≤ shiftConstant d (n+1) := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hnorm : 0 ≤ norm4 (d:ℝ) q := Real.sqrt_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm hB (n+1)) hK)
  simpa only [shiftedSpatialTerm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, iteratedDeriv_zero, add_zero] using hp

/-- The entire signed multinomial sum is bounded on the prescribed lower Sobolev ball. -/
private theorem shifted_taylor_sum_bound :
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ (k : ℕ), k ≤ 2*d →
    ∀ (B : ℝ) (q : Profile), norm4 (d:ℝ) q ≤ B → ∀ (h : ℝ) (y : Fin n → ℝ),
      |shiftedTaylorSum y q h k| ≤ shiftConstant d (n+1) * B^(n+1) * (∑ i, |y i|)^k := by
  intro d n hd hn k hk B q hB h y
  classical
  let C := shiftConstant d (n+1) * B^(n+1)
  let w := fun a : Fin n → ℕ => (Nat.multinomial univ a : ℝ) * ∏ i, |y i|^(a i)
  have hw (a) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
  have hsum : (∑ a ∈ piAntidiag univ k, w a) = (∑ i, |y i|)^k :=
    (sum_pow_eq_sum_piAntidiag univ (fun i => |y i|) k).symm
  unfold shiftedTaylorSum
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ piAntidiag univ k, w a * C := by
      refine sum_le_sum (fun a ha => ?_)
      have horder : (∑ i, a i) ≤ 2*d := (mem_piAntidiag.mp ha).1.le.trans hk
      have hterm := shifted_spatial_term_le d n hd hn B q hB h y a horder
      rw [abs_mul,abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      simp_rw [abs_pow]
      exact mul_le_mul_of_nonneg_left hterm (hw a)
    _ = _ := by rw [← sum_mul, hsum]; exact mul_comm _ _

theorem uniform_cycle_derivative : ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ k : ℕ, k ≤ 2*d →
    ∀ (B : ℝ) (q : Profile), norm4 (d : ℝ) q ≤ B → ∀ (h : ℝ) (y : Fin n → ℝ),
      |iteratedDeriv k (periodicF q.toContinuousMap y) h| ≤
        shiftConstant d (n+1) * B^(n+1) * (∑ i, |y i|)^k := by
  intro d n hd hn k hk B q hB h y
  rw [cycle_spatial_derivative]
  exact shifted_taylor_sum_bound d n hd hn k hk B q hB h y

end KdV.Stage5
