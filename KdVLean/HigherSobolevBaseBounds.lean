import KdVLean.Stage4.IntegratedDetectors
import KdVLean.HigherSobolevBase
import KdVLean.WeightedResolventKernel
import KdVLean.HOneNorm

/-! Fourier inversion at the exponent 2/3 used in the nonnegative base range. -/
noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- The inverse weight in the Fourier Cauchy–Schwarz inequality has an integrable tail. -/
theorem stage4_integrable_two_thirds_inverse :
    Integrable (fun ξ : ℝ => (ξ^2 + 4)^(-2/3:ℝ)) := by
  have h : Integrable (fun ξ : ℝ => (1+‖ξ‖^2)^(-(4/3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  have he : -(4/3:ℝ)/2 = -2/3 := by ring
  rw [he] at h
  have cont : Continuous (fun ξ : ℝ => (ξ^2+4)^(-2/3:ℝ)) :=
    (show Continuous (fun ξ : ℝ => ξ^2+4) by fun_prop).rpow_const
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < ξ^2+4)))
  refine h.mono_nonneg cont.aestronglyMeasurable (ae_of_all _ (fun ξ => Real.rpow_nonneg (by positivity) _))
    (ae_of_all _ (fun ξ => ?_))
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

theorem stage4_sup_le_two_thirds :
    ∀ q : Profile, ‖q.toBoundedContinuousFunction‖ ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (∫ ξ : ℝ, (ξ^2+4)^(-2/3:ℝ))) * norm4 (2/3) q := by
  intro q
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  let h := angularFourierSchwartz (schwartzComplexify q)
  let w := fun ξ : ℝ => Real.sqrt ((ξ^2+4)^(2/3:ℝ))
  let u := fun ξ : ℝ => (w ξ)⁻¹
  let v := fun ξ : ℝ => w ξ * ‖h ξ‖
  have hw (ξ : ℝ) : 0 < w ξ := Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
  have ws (ξ : ℝ) : (w ξ)^2 = (ξ^2+4)^(2/3:ℝ) :=
    Real.sq_sqrt (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ ξ^2+4) _)
  have wc : Continuous w := (((continuous_id.pow 2).add continuous_const).rpow_const
    (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).sqrt
  have hu (ξ : ℝ) : (u ξ)^2 = (ξ^2+4)^(-2/3:ℝ) := by
    rw [show (-2/3:ℝ) = -(2/3) by ring, Real.rpow_neg (by positivity)]
    simp only [u, inv_pow, ws]
  have hv (ξ : ℝ) : (v ξ)^2 = shiftedSobolevDensity (2/3) 2 q ξ := by
    simp only [v, mul_pow, ws,
      shiftedSobolevDensity, h, show (2:ℝ)^2=4 by norm_num]
  have hucont : Continuous u := wc.inv₀ (fun ξ => (hw ξ).ne')
  have hu2 : MemLp u 2 volume := by
    apply (memLp_two_iff_integrable_sq hucont.aestronglyMeasurable).2
    simpa only [hu] using stage4_integrable_two_thirds_inverse
  have hv2 : MemLp v 2 volume := by
    have hvc : Continuous v := wc.mul h.continuous.norm
    apply (memLp_two_iff_integrable_sq hvc.aestronglyMeasurable).2
    simpa only [hv] using WeightConversion.integrable (2/3) q
  have hc : (∫ ξ, u ξ * v ξ) ≤ Real.sqrt (∫ ξ, u ξ ^ 2) * Real.sqrt (∫ ξ, v ξ ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := u) (g := v)
        (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
        (ae_of_all _ fun ξ => (inv_pos.2 (hw ξ)).le)
        (ae_of_all _ fun ξ => mul_nonneg (hw ξ).le (norm_nonneg (h ξ)))
        (by simpa using hu2) (by simpa using hv2))
  have hid (ξ : ℝ) : u ξ * v ξ = ‖h ξ‖ := by simp [u, v, (hw ξ).ne']
  simp_rw [hid, hu, hv] at hc
  have he := angularFourierSchwartz_symm_eq_integral h x
  calc
    ‖q.toBoundedContinuousFunction x‖ = ‖angularFourierSchwartz.symm h x‖ := by simp [h]
    _ = _ := congrArg norm he
    _ ≤ (Real.sqrt (2*Real.pi))⁻¹ * ∫ ξ : ℝ, ‖h ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 Real.two_pi_pos))]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using
        (norm_integral_le_integral_norm (fun ξ : ℝ => Complex.exp (((x*ξ):ℝ)*Complex.I) * h ξ))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq (by
      rw [mul_assoc]; rfl)

/-- In the manuscript weight the mass gains the factor 2⁻ˢ. -/
theorem stage4_mass_le_weighted_norm (s : ℝ) (hs : 0 ≤ s) (q : Profile) :
    ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ (2:ℝ)^(-s) * norm4 s q := by
  let z := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  have hp : 0 < (2:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
  have hfour : ((2:ℝ)^s)^2 = (4:ℝ)^s := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm s, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hcompare : (∫ ξ, (4:ℝ)^s * z ξ) ≤ ∫ ξ, shiftedSobolevDensity s 2 q ξ := by
    apply integral_mono ((integrable_sq_fourier_real q).const_mul _) (WeightConversion.integrable s q)
    intro ξ
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by nlinarith [sq_nonneg ξ]) hs) (sq_nonneg _)
  have hsq : ((2:ℝ)^s * ‖q.toLp 2 (volume : Measure ℝ)‖)^2 ≤ norm4 s q ^ 2 := by
    rw [mul_pow,hfour,schwartz_real_norm_toL2_sq,norm4,Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
    simpa only [shiftedSobolevIntegral,integral_const_mul,z,integral_sq_fourier_real] using hcompare
  have h := (sq_le_sq₀ (mul_nonneg hp.le (norm_nonneg _)) (Real.sqrt_nonneg _)).mp hsq
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_inv_mul]
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h)

theorem stage4_mass_le_norm4 {s : ℝ} (hs : 0 ≤ s) (q : Profile) :
    ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ norm4 s q := by
  have hpow : (2:ℝ)^(-s) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hs)
  exact (stage4_mass_le_weighted_norm s hs q).trans
    ((mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans_eq (one_mul _))

/-- Monotonicity in the source's shifted Sobolev exponent. -/
theorem stage4_norm4_mono {r s : ℝ} (hrs : r ≤ s) (q : Profile) : norm4 r q ≤ norm4 s q := by
  apply Real.sqrt_le_sqrt
  apply integral_mono (WeightConversion.integrable r q) (WeightConversion.integrable s q)
  intro ξ
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ξ]) hrs)
    (sq_nonneg _)

/-- The zero-exponent norm is precisely the physical L² norm. -/
theorem stage4_norm4_zero (q : Profile) : norm4 0 q = ‖q.toLp 2 (volume : Measure ℝ)‖ := by
  simp only [norm4, shiftedSobolevIntegral, shiftedSobolevDensity, Real.rpow_zero, one_mul,
    integral_sq_fourier_real, ← schwartz_real_norm_toL2_sq, Real.sqrt_sq (norm_nonneg _)]

end KdV

noncomputable section
open Set MeasureTheory
namespace KdV
open Stage4

/-- Integration of the base transport error, with the endpoint integrability condition visible. -/
theorem stage4_base_integral_transfer :
    ∀ (s d K D : ℝ), 0 < s → s < 1 → 2*s < d → 0 < K → 0 ≤ D →
      ∀ (p q : Profile), (∀ κ : ℝ, K ≤ κ → |I 1 κ q-I 1 κ p| ≤ D*κ^(-d)) →
      (∫ κ : ℝ in Ioi K, κ^(1+2*(s-1)) * I 1 κ q) ≤
      (∫ κ : ℝ in Ioi K, κ^(1+2*(s-1)) * I 1 κ p) + D/(d-2*s)*K^(2*s-d) := by
  intro s d K D hs hs1 hsd hK hD p q hcmp
  let a := 1+2*(s-1)
  have ha : a-d < -1 := by dsimp [a]; linarith
  have hqr (f : Profile) : IntegrableOn (fun κ : ℝ => κ^a * I 1 κ f) (Ioi K) :=
    (stage4_I_multiplier_integral 1 (s-1) K (by linarith) hK f).1
  have he := (integrableOn_Ioi_rpow_of_lt ha hK).const_mul D
  have hc : (∫ κ : ℝ in Ioi K, κ^a * I 1 κ q) ≤
      ∫ κ : ℝ in Ioi K, κ^a * I 1 κ p + D*κ^(a-d) := by
    apply setIntegral_mono_on (hqr q) ((hqr p).add he) measurableSet_Ioi
    intro κ hk
    have hp := hK.trans hk
    have hf : I 1 κ q ≤ I 1 κ p + D*κ^(-d) := by
      linarith only [le_abs_self (I 1 κ q-I 1 κ p), hcmp κ hk.le]
    calc
      _ ≤ κ^a*(I 1 κ p+D*κ^(-d)) := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hp.le _)
      _ = _ := by
        change κ^a * (I 1 κ p + D * κ^(-d)) = κ^a * I 1 κ p + D * κ^(a-d)
        rw [show a-d = a+(-d) by ring, Real.rpow_add hp a (-d)]
        ring
  rw [integral_add (hqr p) he, integral_const_mul, integral_Ioi_rpow_of_lt ha hK] at hc
  have hpow : a-d+1 = 2*s-d := by dsimp [a]; ring
  rw [hpow] at hc
  calc
    _ ≤ _ := hc
    _ = _ := by
      congr 1
      rw [show 2*s-d = -(d-2*s) by ring, div_neg]
      ring

/-- Separate the fixed low-frequency mass bound from the actual high tail. -/
theorem stage4_norm4_sq_le_mass_add_tail (s K : ℝ) (hs : 0 ≤ s) (_hK : 0 ≤ K) (q : Profile) :
    norm4 s q ^ 2 ≤ (K^2+4)^s * ‖q.toLp 2 (volume : Measure ℝ)‖^2 + tail4 s K q := by
  let high := {ξ : ℝ | K < |ξ|}
  let g := shiftedSobolevDensity s 2 q
  let z := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  have hm : MeasurableSet high := measurableSet_fourierTail K
  have hg : Integrable g := WeightConversion.integrable _ _
  have hz : Integrable z := integrable_sq_fourier_real q
  have hlo : (∫ ξ in highᶜ, g ξ) ≤ (K^2+4)^s * ‖q.toLp 2 (volume : Measure ℝ)‖^2 := by
    calc
      _ ≤ ∫ ξ in highᶜ, (K^2+4)^s * z ξ := by
        apply setIntegral_mono_on hg.integrableOn ((hz.const_mul _).integrableOn) hm.compl
        intro ξ hξ
        have hξ' : |ξ| ≤ K := le_of_not_gt hξ
        have hsquare : ξ^2 ≤ K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ' 2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (show ξ^2+2^2 ≤ K^2+4 by linarith) hs) (sq_nonneg _)
      _ = _ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [z, integral_sq_fourier_real, ← schwartz_real_norm_toL2_sq] using
          setIntegral_le_integral (s:=highᶜ) hz (ae_of_all _ (fun ξ => sq_nonneg _))) (Real.rpow_nonneg (by positivity) _)
  rw [norm4, Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
  change ∫ ξ, g ξ ≤ _
  rw [← integral_add_compl hm hg]
  change (∫ ξ in high, g ξ) + (∫ ξ in highᶜ, g ξ) ≤
    (K^2+4)^s * ‖q.toLp 2 (volume : Measure ℝ)‖^2 + ∫ ξ in high, g ξ
  exact (add_le_add (le_refl _) hlo).trans_eq (add_comm _ _)

end KdV

noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- At fixed cutoff the radius depends only on the scalar comparison and initial radius. -/
private theorem base_radius (s d K D M : ℝ) (hs : 0 < s) (hs1 : s < 1) (hd : 2*s < d)
    (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p z : Profile, norm4 s p ≤ M → ‖z.toLp 2 (volume : Measure ℝ)‖ ≤ M →
      (∀ κ : ℝ, K ≤ κ → |I 1 κ z-I 1 κ p| ≤ D*κ^(-d)) → norm4 s z ≤ B := by
  let a := s-1
  let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let C := negativeSobolevUpper a
  have h0 : (1:ℕ) ≤ 1 := by decide
  have ha : (1:ℝ)-1 < s := by simpa using hs
  have hpos := stage4_fractional_detect 1 h0 s (by simpa using hs) (by simpa using hs1)
  simp only [Nat.cast_one] at hpos
  have hc : 0 < c/5^s := div_pos hpos.1 (Real.rpow_pos_of_pos (by norm_num) _)
  have hC : 0 ≤ C := hpos.2.1.le
  let E := C*M^2 + D/(d-2*s)*K^(2*s-d)
  let L := (K^2+4)^s*M^2 + E/(c/5^s)
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, ?_⟩
  intro p z hp hz hcmp
  have det (f : Profile) := stage4_integrated_detectors 1 h0 s (by simpa using hs) (by simpa using hs1) K hK f
  simp only [Nat.cast_one] at det
  have hi := stage4_base_integral_transfer s d K D hs hs1 hd (by linarith) hD p z hcmp
  have hinit : (∫ κ : ℝ in Ioi K, κ^(1+2*a)*I 1 κ p) ≤ C*M^2 :=
    (det p).2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2) hC)
  have htail : tail4 s K z ≤ E/(c/5^s) := by
    apply (le_div_iff₀ hc).2
    rw [mul_comm]
    exact (det z).1.trans (hi.trans (add_le_add hinit le_rfl))
  have hb : (K^2+4)^s * ‖z.toLp 2 (volume : Measure ℝ)‖^2 ≤ (K^2+4)^s * M^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (Real.rpow_nonneg (by positivity) _)
  have hsq : norm4 s z ^ 2 ≤ L :=
    (stage4_norm4_sq_le_mass_add_tail s K hs.le (by linarith) z).trans (add_le_add hb htail)
  exact (Real.sqrt_sq (show 0 ≤ norm4 s z from Real.sqrt_nonneg _)).ge.trans (Real.sqrt_le_sqrt hsq)

private theorem base_small_bound (s : ℝ) (hs : 0 < s) (hs3 : s < 3/4) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Set Profile) (q : Family),
      (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
      (∀ p ∈ S, norm4 s p ≤ M) → ∀ p ∈ S, ∀ t : ℝ, norm4 s (q p t) ≤ B := by
  let K := kappaStar M
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨B,hB,hr⟩ := base_radius s (3/2) K (M^3) M hs (by linarith) (by linarith) hK (by positivity)
  refine ⟨B,hB,?_⟩
  intro S q hsol hi hinit p hp t
  have hm (u : Profile) (hu : u ∈ S) : ‖u.toLp 2 (volume : Measure ℝ)‖ ≤ M := by
    exact (stage4_mass_le_norm4 hs.le u).trans (hinit u hu)
  have mass := stage4_mass_admissibility M hM K (by linarith) le_rfl S q hsol hi hm p hp t
  apply hr p _ (hinit p hp) (mass.1.le.trans (hm p hp))
  intro κ hκ
  simpa only [neg_div] using
    (stage4_base_I_comparison M hM κ (by linarith) hκ S q hsol hi hm).1 p hp t |>.2

theorem stage4_base_orbit_bound :
    ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Set Profile) (q : Family),
        (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
        (∀ q₀ ∈ S, norm4 s q₀ ≤ M) → ∀ q₀ ∈ S, ∀ t : ℝ, norm4 s (q q₀ t) ≤ B := by
  intro s hs hs1 M hM
  let K := kappaStar M
  have hK : 1 ≤ K := le_max_left _ _
  rcases hs.eq_or_lt with rfl | hspos
  · refine ⟨M,hM,?_⟩
    intro S q hsol hi hinit p hp t
    have hm : ∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ M := by simpa only [stage4_norm4_zero] using hinit
    rw [stage4_norm4_zero, (stage4_mass_admissibility M hM K (by linarith) le_rfl S q hsol hi hm p hp t).1]
    exact hm p hp
  by_cases hs3 : s < 3/4
  · exact base_small_bound s hspos hs3 M hM
  have hlow : (2/3:ℝ) ≤ s := by linarith
  obtain ⟨B23,hB23,orb23⟩ := base_small_bound (2/3) (by norm_num) (by norm_num) M hM
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (∫ ξ : ℝ, (ξ^2+4)^(-2/3:ℝ))
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let D := c*B23
  have hD : 0 ≤ D := mul_nonneg hc hB23
  obtain ⟨B,hB,hr⟩ := base_radius s 2 K (2*D*M^2) M hspos hs1 (by linarith) hK (by positivity)
  refine ⟨B,hB,?_⟩
  intro S q hsol hi hinit p hp t
  have hm (u : Profile) (hu : u ∈ S) : ‖u.toLp 2 (volume : Measure ℝ)‖ ≤ M := by
    exact (stage4_mass_le_norm4 hs u).trans (hinit u hu)
  have hsup (u : Profile) (hu : u ∈ S) (v : ℝ) : ‖(q u v).toBoundedContinuousFunction‖ ≤ D :=
    (stage4_sup_le_two_thirds _).trans (mul_le_mul_of_nonneg_left
      (orb23 S q hsol hi (fun f hf => (stage4_norm4_mono hlow f).trans (hinit f hf)) u hu v) hc)
  have mass := stage4_mass_admissibility M hM K (by linarith) le_rfl S q hsol hi hm p hp t
  apply hr p _ (hinit p hp) (mass.1.le.trans (hm p hp))
  intro κ hκ
  have he := (stage4_base_I_comparison M hM κ (by linarith) hκ S q hsol hi hm).2 D hD hsup p hp t
  convert he using 2
  norm_num

end KdV
