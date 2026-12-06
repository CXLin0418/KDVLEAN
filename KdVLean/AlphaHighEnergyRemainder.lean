import KdVLean.AlphaQuadraticExpansion
import KdVLean.Stage4.WeightConversion
import KdVLean.WeightedResolventKernel
import KdVLean.SchwartzTranslation

/-! Shifted derivative products in the direct trace-series remainder. -/

noncomputable section
open MeasureTheory

namespace KdV
open Stage4
/-- Spatial derivatives remain real Schwartz profiles at every natural order. -/
def schwartzDerivativeOrder : ℕ → SchwartzMap ℝ ℝ → SchwartzMap ℝ ℝ
  | 0, f => f
  | n+1, f => schwartz_deriv (schwartzDerivativeOrder n f)

theorem coe_schwartzDerivativeOrder (n : ℕ) (f : SchwartzMap ℝ ℝ) :
    (schwartzDerivativeOrder n f : ℝ → ℝ) = iteratedDeriv n (f : ℝ → ℝ) := by
  induction n with
  | zero => simp [schwartzDerivativeOrder]
  | succ n ih => rw [iteratedDeriv_succ, ← ih]; rfl


private theorem moment_weight_le (i d : ℕ) (hi : i ≤ d) (ξ : ℝ) :
    ξ ^ (2 * i) ≤ (ξ ^ 2 + (2:ℝ)^2)^d := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith : ξ ^ 2 ≤ ξ ^ 2 + (2:ℝ)^2) _).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg ξ] : 1 ≤ ξ ^ 2 + (2:ℝ)^2) hi)

/-- The physical derivative norm is controlled by the manuscript shift-four norm. -/
theorem stage4_derivative_sq_integral_le (i d : ℕ) (hi : i ≤ d) (q : Profile) :
    (∫ x : ℝ, (iteratedDeriv i (q : ℝ → ℝ) x)^2) ≤ norm4 (d:ℝ) q ^ 2 := by
  rw [norm4, shiftedSobolevIntegral, Real.sq_sqrt (integral_nonneg (shiftedSobolevDensity_nonneg _ _ _)),
    (stage4_moment_plancherel i q).2]
  refine integral_mono (stage4_moment_plancherel i q).1 (WeightConversion.integrable (d:ℝ) q) (fun ξ => ?_)
  simpa only [shiftedSobolevDensity, Real.rpow_natCast] using
    mul_le_mul_of_nonneg_right (moment_weight_le i d hi ξ)
      (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)

private theorem fourier_derivative_order_sq (i : ℕ) (q : Profile) (ξ : ℝ) :
    ‖angularFourierSchwartz (schwartzComplexify (schwartzDerivativeOrder i q)) ξ‖^2 =
      ξ^(2*i) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2 := by
  induction i with
  | zero => simp [schwartzDerivativeOrder]
  | succ i ih => rw [schwartzDerivativeOrder, norm_sq_fourier_deriv_real, ih, Nat.mul_succ, pow_add]; ring

private theorem cauchy_integral {u v : ℝ → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hu2 : MemLp u 2 volume) (hv2 : MemLp v 2 volume) :
    (∫ x, u x * v x) ≤ Real.sqrt (∫ x, u x ^ 2) * Real.sqrt (∫ x, v x ^ 2) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    (integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := u) (g := v)
      (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ hu) (ae_of_all _ hv)
      (by simpa using hu2) (by simpa using hv2))

/-- The weighted Fourier Cauchy–Schwarz estimate with the exact shift 2. -/
private theorem inverse_fourier_bound (q : Profile) (x : ℝ) :
    |q x| ≤ norm4 1 q / 2 := by
  let h := angularFourierSchwartz (schwartzComplexify q)
  let w := fun ξ : ℝ => Real.sqrt (ξ^2 + (2:ℝ)^2)
  let u := fun ξ : ℝ => (w ξ)⁻¹
  let v := fun ξ : ℝ => w ξ * ‖h ξ‖
  have hw (ξ : ℝ) : 0 < w ξ := Real.sqrt_pos.2 (by positivity)
  have hu (ξ : ℝ) : (u ξ)^2 = (ξ^2 + (2:ℝ)^2)⁻¹ := by
    simp [u, w, inv_pow, Real.sq_sqrt (show 0 ≤ ξ^2 + (2:ℝ)^2 by positivity)]
  have hv (ξ : ℝ) : (v ξ)^2 = shiftedSobolevDensity 1 2 q ξ := by
    simp [v,w,h,mul_pow,Real.sq_sqrt (show 0 ≤ ξ^2 + (2:ℝ)^2 by positivity),shiftedSobolevDensity]
  have hucont : Continuous u := (by fun_prop : Continuous w).inv₀ (fun ξ => (hw ξ).ne')
  have hu2 : MemLp u 2 volume := by
    apply (memLp_two_iff_integrable_sq hucont.aestronglyMeasurable).2
    simpa only [hu] using (integrable_resolvent_weight (κ := 2) (by norm_num))
  have hv2 : MemLp v 2 volume := by
    apply (memLp_two_iff_integrable_sq (by fun_prop : Continuous v).aestronglyMeasurable).2
    simpa only [hv,Nat.cast_one] using (WeightConversion.integrable 1 q)
  have hp (ξ : ℝ) : u ξ * v ξ = ‖h ξ‖ := by simp [u,v,(hw ξ).ne']
  have hc := cauchy_integral (u := u) (v := v) (fun ξ => (inv_pos.2 (hw ξ)).le) (fun ξ => mul_nonneg (hw ξ).le (norm_nonneg (h ξ))) hu2 hv2
  simp_rw [hp,hu,hv] at hc
  rw [integral_resolvent_weight 2 (by norm_num)] at hc
  have he := angularFourierSchwartz_symm_eq_integral h x
  have he' : ‖(q x : ℂ)‖ ≤ (Real.sqrt (2*Real.pi))⁻¹ * ∫ ξ : ℝ, ‖h ξ‖ := by
    calc
      _ = ‖angularFourierSchwartz.symm h x‖ := by simp [h]
      _ = _ := congrArg norm he
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 Real.two_pi_pos))]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
        simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] using
          (norm_integral_le_integral_norm (fun ξ : ℝ => Complex.exp (((x*ξ):ℝ)*Complex.I) * h ξ))
  have hratio : (Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (Real.pi/2) = 1/2 := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    rw [show (2*Real.pi)⁻¹*(Real.pi/2) = (1/2:ℝ)^2 by field_simp [Real.pi_ne_zero], Real.sqrt_sq (by norm_num)]
  calc
    |q x| ≤ _ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using he'
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = _ := by rw [← mul_assoc, hratio]; unfold norm4 shiftedSobolevIntegral; ring


/-- The sharp pointwise derivative estimate before the two L² slots are chosen. -/
theorem stage4_derivative_pointwise_le (i d : ℕ) (hi : i < d) (q : Profile) (x : ℝ) :
    |iteratedDeriv i (q : ℝ → ℝ) x| ≤ norm4 (d:ℝ) q / 2 := by
  let g := schwartzDerivativeOrder i q
  have he (ξ : ℝ) : shiftedSobolevDensity 1 2 g ξ ≤ shiftedSobolevDensity (d:ℝ) 2 q ξ := by
    simp only [shiftedSobolevDensity,Real.rpow_one,Real.rpow_natCast,g,fourier_derivative_order_sq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ (ξ^2+2^2) * (ξ^2+2^2)^i :=
        mul_le_mul_of_nonneg_left (moment_weight_le i i le_rfl ξ) (by positivity)
      _ = (ξ^2+2^2)^(i+1) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith [sq_nonneg ξ]) hi
  have hnorm : norm4 1 g ≤ norm4 (d:ℝ) q :=
    Real.sqrt_le_sqrt (integral_mono (by simpa only [Nat.cast_one] using WeightConversion.integrable 1 g)
      (WeightConversion.integrable (d:ℝ) q) he)
  rw [← coe_schwartzDerivativeOrder]
  exact (inverse_fourier_bound g x).trans (div_le_div_of_nonneg_right hnorm (by norm_num))

/-- A nonempty product has Schwartz decay. The empty product is the constant one. -/
private theorem schwartz_product_exists {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → SchwartzMap ℝ ℝ) :
    ∃ g : SchwartzMap ℝ ℝ, ∀ x : ℝ, g x = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    by_cases h : s.Nonempty
    · obtain ⟨g, hg⟩ := ih h
      exact ⟨schwartz_mul (f i) g, fun x => by simp [hg, hi]⟩
    · exact ⟨f i, fun x => by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩


/-- The sum of the signed first-order Leibniz integrals vanishes.
Every term is integrable, including when the complementary product is empty. -/
theorem integral_product_leibniz_sum_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → SchwartzMap ℝ ℝ) :
    (∑ i ∈ s, ∫ x : ℝ,
      (∏ j ∈ s.erase i, f j x) * schwartz_deriv (f i) x) = 0 := by
  classical
  obtain ⟨g, hg⟩ := schwartz_product_exists s hs f
  have hterm (i : ι) (hi : i ∈ s) : Integrable (fun x : ℝ =>
      (∏ j ∈ s.erase i, f j x) * schwartz_deriv (f i) x) := by
    by_cases h : (s.erase i).Nonempty
    · obtain ⟨v, hv⟩ := schwartz_product_exists (s.erase i) h f
      simpa only [hv] using schwartz_mul_integrable v (schwartz_deriv (f i))
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty, one_mul] using
        (schwartz_deriv (f i)).integrable
  rw [← integral_finsetSum s hterm]
  convert integral_deriv_eq_zero g using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hd := HasDerivAt.fun_finsetProd (u := s) (f := fun i => (f i : ℝ → ℝ))
    (fun i _ => (f i).hasDerivAt x)
  rw [show (g : ℝ → ℝ) = fun y => ∏ i ∈ s, f i y from funext hg]
  simpa only [smul_eq_mul, schwartz_deriv_apply] using hd.deriv.symm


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


private def translatedDerivative (i : ℕ) (b : ℝ) (q : Profile) :=
  schwartzTranslate b (schwartzDerivativeOrder i q)

private theorem translatedDerivative_apply (i : ℕ) (b : ℝ) (q : Profile) (x : ℝ) :
    translatedDerivative i b q x = iteratedDeriv i (q : ℝ → ℝ) (x+b) := by
  rw [translatedDerivative, schwartzTranslate_apply]
  exact congrFun (coe_schwartzDerivativeOrder i q) _

private theorem deriv_translatedDerivative (i : ℕ) (b : ℝ) (q : Profile) :
    schwartz_deriv (translatedDerivative i b q) = translatedDerivative (i+1) b q := by
  ext x
  let g := schwartzDerivativeOrder i q
  change deriv (schwartzTranslate b g : ℝ → ℝ) x = schwartzTranslate b (schwartz_deriv g) x
  have he : (schwartzTranslate b g : ℝ → ℝ) = fun t => g (t+b) := funext (schwartzTranslate_apply b g)
  rw [he,schwartzTranslate_apply,schwartz_deriv_apply]
  simpa [Function.comp_def] using ((g.hasDerivAt (x+b)).comp x ((hasDerivAt_id x).add_const b)).deriv

private def productIntegral {ℓ : ℕ} (a : Fin ℓ → ℕ) (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :=
  ∫ x : ℝ, ∏ j, translatedDerivative (a j) (b j) (f j) x

private theorem bump_sum_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ → ℕ) (b : Fin ℓ → ℝ)
    (f : Fin ℓ → Profile) : (∑ j, productIntegral (bump a j) b f) = 0 := by
  classical
  let g := fun j => translatedDerivative (a j) (b j) (f j)
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  convert integral_product_leibniz_sum_zero Finset.univ hne g using 1
  refine Finset.sum_congr rfl (fun i _ => integral_congr_ae (ae_of_all _ (fun x => ?_)))
  dsimp only
  rw [← Finset.prod_erase_mul Finset.univ (fun j => translatedDerivative (bump a i j) (b j) (f j) x) (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [bump, g, (Finset.mem_erase.mp hj).1]
  · simp [bump,g,deriv_translatedDerivative]

private theorem balanced_product {ℓ d : ℕ} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ)
    (a : Fin ℓ → ℕ) (ht : (∑ j, a j) ≤ 2*d) (ha : ∀ j, a j ≤ d)
    (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile) :
    |productIntegral a b f| ≤ (2:ℝ)^((2:ℤ)-(ℓ:ℤ)) * ∏ j, norm4 (d:ℝ) (f j) := by
  classical
  obtain ⟨u,w,huw,hlow⟩ := select_two_factors hd hℓ a ht
  let g := fun j => translatedDerivative (a j) (b j) (f j)
  let R := fun j => norm4 (d:ℝ) (f j)
  let t := (Finset.univ.erase u).erase w
  have hw : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm,Finset.mem_univ _⟩
  have hR (j) : 0 ≤ R j := Real.sqrt_nonneg _
  have split (F : Fin ℓ → ℝ) : (∏ j, F j) = F u * F w * ∏ j ∈ t, F j := by
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) F hw, mul_assoc]
  let c := ∏ j ∈ t, R j / 2
  have hc : 0 ≤ c := Finset.prod_nonneg fun j _ => div_nonneg (hR j) (by norm_num)
  have hpt (x : ℝ) : |∏ j, g j x| ≤ |g u x| * |g w x| * c := by
    rw [Finset.abs_prod,split]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => ?_)
    have hmem := Finset.mem_erase.mp hj
    exact (congrArg abs (translatedDerivative_apply _ _ _ x)).le.trans
      (stage4_derivative_pointwise_le _ d (hlow _ (Finset.mem_erase.mp hmem.2).1 hmem.1) _ _)
  have hlp (i) : MemLp (fun x => |g i x|) 2 volume := (g i).memLp 2 volume |>.norm
  have hbound (j) : Real.sqrt (∫ x : ℝ, |g j x|^2) ≤ R j := by
    rw [show (∫ x : ℝ, |g j x|^2) = ∫ x : ℝ, (iteratedDeriv (a j) (f j : ℝ → ℝ) x)^2 by
      simpa only [g,translatedDerivative_apply,sq_abs] using
        integral_add_right_eq_self (fun x => (iteratedDeriv (a j) (f j : ℝ → ℝ) x)^2) (b j)]
    exact (Real.sqrt_le_sqrt (stage4_derivative_sq_integral_le _ _ (ha j) _)).trans_eq
      (Real.sqrt_sq (hR j))
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨u, Finset.mem_univ u⟩
  obtain ⟨G,hG⟩ := schwartz_product_exists Finset.univ hne g
  have hig : Integrable (fun x : ℝ => |∏ j, g j x|) := by
    simpa only [← hG,← Real.norm_eq_abs] using G.integrable.norm
  have hcard : t.card = ℓ-2 := by simp [t,Finset.card_erase_of_mem,hw]; omega
  have hpow : (2:ℝ)^((2:ℤ)-(ℓ:ℤ)) = ((2:ℝ)⁻¹)^(ℓ-2) := by
    rw [show (2:ℤ)-(ℓ:ℤ) = -((ℓ-2 : ℕ):ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  calc
    |productIntegral a b f| ≤ ∫ x : ℝ, |∏ j, g j x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, |g u x| * |g w x| * c :=
      integral_mono hig (((hlp u).integrable_mul (hlp w)).mul_const c) hpt
    _ = (∫ x : ℝ, |g u x| * |g w x|) * c := by rw [integral_mul_const]
    _ ≤ (R u * R w) * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact (cauchy_integral (fun x => abs_nonneg (g u x)) (fun x => abs_nonneg (g w x))
        (hlp u) (hlp w)).trans (mul_le_mul (hbound u) (hbound w) (Real.sqrt_nonneg _) (hR u))
    _ = _ := by rw [split (fun j => norm4 (d:ℝ) (f j)), hpow]; simp [c,div_eq_mul_inv,hcard,R]; ring

theorem stage4_shifted_product :
  ∀ (d ℓ : ℕ), 1 ≤ d → 2 ≤ ℓ → ∀ a : Fin ℓ → ℕ, (∑ j, a j) ≤ 2*d →
    ∀ (b : Fin ℓ → ℝ) (f : Fin ℓ → Profile),
      |∫ x : ℝ, ∏ j, iteratedDeriv (a j) (f j : ℝ → ℝ) (x + b j)| ≤
        shiftConstant d ℓ * ∏ j, norm4 (d:ℝ) (f j) := by
  intro d ℓ hd hℓ a ht b f
  classical
  simp_rw [← translatedDerivative_apply]
  let C := (2:ℝ)^((2:ℤ)-(ℓ:ℤ)) * ∏ j, norm4 (d:ℝ) (f j)
  have hC : 0 ≤ C := mul_nonneg (by positivity)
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
      (fun e => bump_sum_zero hℓ e b f)
      (fun e he hbal => balanced_product hd hℓ e he hbal b f)
      (a i-d) a ht (by omega)
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) hC)

end KdV
