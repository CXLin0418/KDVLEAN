import KdVLean.HigherSobolevIntegerEnergy
import KdVLean.AlphaQuadraticExpansion
import KdVLean.Stage4.WeightConversion
import KdVLean.HigherSobolevBaseBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform orbital Fourier tails below one derivative, including the mass endpoint. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV
open Stage4

/-- Integrating the integer detector keeps the initial cutoff independent of the orbital cutoff. -/
theorem stage4_integer_integrated_detect :
  ∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, 1 ≤ K → ∀ q : Profile,
    tail4 ((n-1:ℕ):ℝ) K q ≤ (5:ℝ)^n * I n K q ∧
    ∀ R : ℝ, 0 ≤ R → ∀ B : ℝ, (∫ x : ℝ, q x^2) ≤ B^2 →
      I n K q ≤ R^(2*n)/(4*K^2)*B^2 + tail4 ((n-1:ℕ):ℝ) R q := by
  intro n hn K hK q
  let v := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  let d := fun ξ : ℝ => ξ^(2*n)/(ξ^2+4*K^2)*v ξ
  let g := shiftedSobolevDensity ((n-1:ℕ):ℝ) 2 q
  let high := fun R : ℝ => {ξ : ℝ | R < |ξ|}
  have hm (R : ℝ) : MeasurableSet (high R) := measurableSet_fourierTail R
  have hk : 0 < K := zero_lt_one.trans_le hK
  have heq (ξ : ℝ) : ξ^(2*n)*v ξ/(ξ^2+4*K^2) = d ξ := by dsimp [d]; ring
  have hd : Integrable d := (stage4_I_integrable n K hk q).congr (ae_of_all _ heq)
  have hI : I n K q = ∫ ξ, d ξ := integral_congr_ae (ae_of_all _ heq)
  have hg : Integrable g := WeightConversion.integrable _ q
  have h0 (ξ : ℝ) : 0 ≤ d ξ := (heq ξ) ▸ stage4_I_density_nonneg n K q ξ
  have hgval (ξ : ℝ) : g ξ = (ξ^2+4)^(n-1) * v ξ := by
    simp only [g, v, shiftedSobolevDensity, Real.rpow_natCast, show (2:ℝ)^2=4 by norm_num]
  have det := stage4_integer_detect n hn K hK
  constructor
  · calc
      tail4 ((n-1:ℕ):ℝ) K q ≤ ∫ ξ in high K, (5:ℝ)^n * d ξ := by
        apply setIntegral_mono_on hg.integrableOn ((hd.const_mul _).integrableOn) (hm K)
        intro ξ hξ
        change g ξ ≤ _
        rw [hgval]
        simpa only [d, mul_assoc] using
          mul_le_mul_of_nonneg_right ((det.1 ξ).1 (le_of_lt hξ)) (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)
      _ ≤ ∫ ξ, (5:ℝ)^n*d ξ := setIntegral_le_integral (hd.const_mul _)
        (ae_of_all _ fun ξ => mul_nonneg (by positivity) (h0 ξ))
      _ = _ := by rw [integral_const_mul,hI]
  · intro R hR B hmass
    have hset : (high R)ᶜ = {ξ : ℝ | |ξ| ≤ R} := by ext ξ; simp [high]
    have hl : (∫ ξ in (high R)ᶜ, d ξ) ≤ R^(2*n)/(4*K^2)*B^2 := by
      rw [hset]
      exact (det.2 R hR).2 q B hmass
    have ht : (∫ ξ in high R, d ξ) ≤ tail4 ((n-1:ℕ):ℝ) R q := by
      apply setIntegral_mono_on hd.integrableOn hg.integrableOn (hm R)
      intro ξ _
      rw [hgval]
      exact mul_le_mul_of_nonneg_right (det.1 ξ).2 (sq_nonneg _)
    rw [hI, ← integral_add_compl (hm R) hd]
    exact (add_le_add ht hl).trans_eq (add_comm _ _)

/-- The integer endpoint for mass uses a single resolvent parameter. -/
theorem stage4_base_zero_tail_transport :
  ∀ (M : ℝ), 0 ≤ M → ∀ (S : Set Profile) (q : Family),
    (∀ p ∈ S, IsSchwartzSolution univ (q p)) → (∀ p ∈ S, q p 0 = p) →
    (∀ p ∈ S, norm4 0 p ≤ M) → ∀ (K R : ℝ), kappaStar M ≤ K → 1 ≤ R →
    ∀ p ∈ S, ∀ t : ℝ, tail4 0 K (q p t) ≤
      5 * (R^2/(4*K^2) * M^2 + tail4 0 R p + M^3 * K^(-3/2:ℝ)) := by
  intro M hM S q hsol hi hinit K R hk hR p hp t
  have hK : 1 ≤ K := (le_max_left _ _ : 1 ≤ kappaStar M).trans hk
  have hm : ∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ M := by
    simpa only [stage4_norm4_zero] using hinit
  have hms : (∫ x : ℝ, p x ^ 2) ≤ M^2 := by
    rw [← schwartz_real_norm_toL2_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm p hp) 2
  have hlow := ((stage4_integer_integrated_detect 1 le_rfl K hK p).2 R (by linarith) M hms)
  have hhigh := (stage4_integer_integrated_detect 1 le_rfl K hK (q p t)).1
  norm_num only [Nat.sub_self, Nat.cast_zero, pow_one, Nat.mul_one] at hlow hhigh
  have hc := ((stage4_base_I_comparison M hM K (by linarith) hk S q hsol hi hm).1 p hp t).2
  have htransport : I 1 K (q p t) ≤ I 1 K p + M^3*K^(-3/2:ℝ) := by
    linarith only [le_abs_self (I 1 K (q p t)-I 1 K p), hc]
  exact hhigh.trans (mul_le_mul_of_nonneg_left (htransport.trans (add_le_add hlow le_rfl)) (by norm_num))



private theorem mass_tail_errors_vanish (R M : ℝ) :
    Tendsto (fun K : ℝ => R^2/(4*K^2)*M^2 + M^3*K^(-3/2:ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun K : ℝ => K⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 := ((hinv.pow 2).const_mul (R^2/4)).mul_const (M^2)
  have h2 := (tendsto_rpow_neg_atTop (show 0 < (3/2:ℝ) by norm_num)).const_mul (M^3)
  simpa only [div_eq_mul_inv, mul_inv_rev, inv_pow, neg_mul, mul_neg, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, add_zero, mul_comm, mul_left_comm, mul_assoc] using h1.add h2

theorem stage4_base_zero_tails (M : ℝ) (hM : 0 ≤ M) (S : Set Profile) (q : Family)
    (hsol : ∀ p ∈ S, IsSchwartzSolution univ (q p)) (hi : ∀ p ∈ S, q p 0 = p)
    (hm : ∀ p ∈ S, norm4 0 p ≤ M) (ht : smallTails 0 S) :
    smallTails 0 (schwartzOrbit S q) := by
  intro ε hε
  obtain ⟨R,hR,hsmall⟩ := ht (ε/10) (by positivity)
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((mass_tail_errors_vanish R M).eventually_lt_const (by positivity : (0:ℝ)<ε/10))
  refine ⟨max L (kappaStar M), (le_max_left _ _ : 1 ≤ kappaStar M).trans (le_max_right _ _), ?_⟩
  intro K hcut z hz
  obtain ⟨p,hp,t,rfl⟩ := hz
  have he := hL K ((le_max_left _ _).trans hcut)
  have h := stage4_base_zero_tail_transport M hM S q hsol hi hm K R
    ((le_max_right _ _).trans hcut) hR p hp t
  linarith only [h,he,hsmall R le_rfl p hp]

/-- The initial resolvent multiplier in the manuscript's base split, before taking any limit. -/
theorem stage4_base_initial_split (s K R : ℝ) (hs : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K)
    (hR : 0 ≤ R) (q : Profile) :
    let v := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
    let J := ∫ ξ : ℝ, ξ^2*(ξ^2+4*K^2)^(s-1)*v ξ
    (∫ κ : ℝ in Ioi K, κ^(1+2*(s-1))*I 1 κ q) ≤
      (5:ℝ)^(1-s)*negativeSobolevUpper (s-1)*J ∧
    J ≤ R^2*(4*K^2)^(s-1)*(∫ x : ℝ, q x^2) + tail4 s R q := by
  let v := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  let g := shiftedSobolevDensity s 2 q
  let j := fun ξ : ℝ => ξ^2*(ξ^2+4*K^2)^(s-1)*v ξ
  let C := (5:ℝ)^(1-s)*negativeSobolevUpper (s-1)
  let H := {ξ : ℝ | R < |ξ|}
  have hk : 0 < K := zero_lt_one.trans_le hK
  have ha : s-1 ≤ 0 := by linarith
  have hg := WeightConversion.integrable s q
  have hv := integrable_sq_fourier_real q
  have hH : MeasurableSet H := measurableSet_fourierTail R
  have h0 (ξ : ℝ) : 0 ≤ j ξ := mul_nonneg (mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
  have hjg (ξ : ℝ) : j ξ ≤ g ξ := by
    have hwp := Real.rpow_le_rpow_of_nonpos (show 0 < ξ^2+4 by positivity)
      (show ξ^2+4 ≤ ξ^2+4*K^2 by nlinarith [sq_nonneg (K-1)]) ha
    have he : (ξ^2+4)*(ξ^2+4)^(s-1) = (ξ^2+4)^s := by
      nth_rw 1 [← Real.rpow_one (ξ^2+4)]
      rw [← Real.rpow_add (by positivity), show 1+(s-1)=s by ring]
    have hp := mul_le_mul (show ξ^2 ≤ ξ^2+4 by linarith) hwp
      (Real.rpow_nonneg (by positivity) _) (by positivity)
    rw [he] at hp
    simpa only [g,j,v,shiftedSobolevDensity,show (2:ℝ)^2=4 by norm_num] using
      mul_le_mul_of_nonneg_right hp (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖)
  have hj : Integrable j := by
    apply hg.mono_nonneg _ (ae_of_all _ h0) (ae_of_all _ hjg)
    dsimp [j,v]
    have hw : Continuous (fun ξ : ℝ => (ξ^2+4*K^2)^(s-1)) :=
      (show Continuous (fun ξ : ℝ => ξ^2+4*K^2) by fun_prop).rpow_const
        (fun ξ => Or.inl (by dsimp; positivity))
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  constructor
  · obtain ⟨_,hd,hE⟩ := stage4_I_multiplier_integral 1 (s-1) K (by linarith) hk q
    rw [hE]
    have hscalar := stage4_fractional_detect 1 le_rfl s (by simpa using hs) (by simpa using hs1)
    simp only [Nat.cast_one] at hscalar
    calc
      _ ≤ ∫ ξ, C*j ξ := by
        apply integral_mono hd (hj.const_mul C)
        intro ξ
        have hu := (hscalar.2.2 K hK ξ).2.2.1
        rw [show -(s-1)=1-s by ring] at hu
        have hm := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg ξ) (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖))
        simpa only [C,j,v,Nat.mul_one, Nat.one_mul, mul_assoc, mul_comm, mul_left_comm] using hm
      _ = _ := integral_const_mul _ _
  · have hlow (ξ : ℝ) (hξ : ξ ∈ Hᶜ) : j ξ ≤ (R^2*(4*K^2)^(s-1))*v ξ := by
      have hsquare : ξ^2 ≤ R^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) (le_of_not_gt hξ) 2
      have hw := Real.rpow_le_rpow_of_nonpos (show 0 < 4*K^2 by positivity)
        (show 4*K^2 ≤ ξ^2+4*K^2 by linarith [sq_nonneg ξ]) ha
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsquare hw (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (sq_nonneg _)
    have hl := setIntegral_mono_on hj.integrableOn (hv.const_mul (R^2*(4*K^2)^(s-1))).integrableOn hH.compl hlow
    have hl' := hl.trans (setIntegral_le_integral (hv.const_mul (R^2*(4*K^2)^(s-1)))
      (ae_of_all _ fun ξ => mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)))
    rw [integral_const_mul, integral_sq_fourier_real] at hl'
    have hhi : (∫ ξ in H, j ξ) ≤ tail4 s R q :=
      setIntegral_mono_on hj.integrableOn hg.integrableOn hH (fun ξ _ => hjg ξ)
    change (∫ ξ, j ξ) ≤ _
    rw [← integral_add_compl hH hj]
    exact (add_le_add hhi hl').trans_eq (add_comm _ _)

/-- Combine the fixed-profile spectral estimates first; the radii remain independent. -/
theorem stage4_base_fractional_tail_compare (s d D M K R : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hd : 2*s < d) (hD : 0 ≤ D) (hK : 1 ≤ K) (hR : 0 ≤ R) (p z : Profile)
    (hm : (∫ x : ℝ, p x^2) ≤ M^2)
    (hcmp : ∀ κ : ℝ, K ≤ κ → |I 1 κ z-I 1 κ p| ≤ D*κ^(-d)) :
    let a := s-1
    let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
    c/5^s * tail4 s K z ≤
      ((5:ℝ)^(1-s)*negativeSobolevUpper a)*(R^2*(4*K^2)^(s-1)*M^2) +
      ((5:ℝ)^(1-s)*negativeSobolevUpper a)*tail4 s R p +
      D/(d-2*s)*K^(2*s-d) := by
  let a := s-1
  let c := ((2:ℝ)^(2+2*a)-1)/(17*(2+2*a))
  let E := fun f : Profile => ∫ κ : ℝ in Ioi K, κ^(1+2*a)*I 1 κ f
  have det (f : Profile) := stage4_integrated_detectors 1 le_rfl s (by simpa using hs)
    (by simpa using hs1) K hK f
  simp only [Nat.cast_one, Nat.mul_one] at det
  have hE : E z ≤ E p + D/(d-2*s)*K^(2*s-d) :=
    stage4_base_integral_transfer s d K D hs hs1 hd (by linarith) hD p z hcmp
  let C := (5:ℝ)^(1-s)*negativeSobolevUpper a
  have constants := stage4_fractional_detect 1 le_rfl s (by simpa using hs) (by simpa using hs1)
  simp only [Nat.cast_one] at constants
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _) constants.2.1.le
  have hl : 0 ≤ R^2*(4*K^2)^(s-1) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have init := stage4_base_initial_split s K R hs hs1 hK hR p
  have j := init.2.trans (add_le_add (mul_le_mul_of_nonneg_left hm hl) le_rfl)
  have up := init.1.trans (mul_le_mul_of_nonneg_left j hC)
  rw [mul_add] at up
  exact (det z).1.trans (hE.trans (add_le_add up le_rfl))

/-- At fixed R the two powers in the transported base comparison vanish at infinity. -/
private theorem base_errors_vanish (s d R M D C : ℝ) (hs1 : s < 1) (hd : 2*s < d) :
    Tendsto (fun K : ℝ => C*(R^2*(4*K^2)^(s-1)*M^2) +
      D/(d-2*s)*K^(2*s-d)) atTop (𝓝 0) := by
  have hw : Tendsto (fun K : ℝ => 4*K^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ)<4)
  have h1 := (tendsto_rpow_neg_atTop (show 0 < 1-s by linarith)).comp hw
  have h2 := tendsto_rpow_neg_atTop (show 0 < d-2*s by linarith)
  have h := (((h1.const_mul (R^2)).mul_const (M^2)).const_mul C).add (h2.const_mul (D/(d-2*s)))
  simpa only [Function.comp_apply, show -(1-s)=s-1 by ring, show -(d-2*s)=2*s-d by ring,
    mul_zero, zero_mul, add_zero] using h

/-- A common comparison error yields a common all-time tail cutoff after fixing the initial cutoff. -/
private theorem fractional_tails_of_base_comparison (s d D M : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hd : 2*s < d) (hD : 0 ≤ D) (S : Set Profile) (q : Family)
    (hm : ∀ p ∈ S, (∫ x : ℝ, p x^2) ≤ M^2)
    (hcmp : ∀ κ : ℝ, kappaStar M ≤ κ → ∀ p ∈ S, ∀ t : ℝ,
      |I 1 κ (q p t)-I 1 κ p| ≤ D*κ^(-d))
    (hinit : smallTails s S) : smallTails s (schwartzOrbit S q) := by
  let a := s-1
  let c := (((2:ℝ)^(2+2*a)-1)/(17*(2+2*a)))/5^s
  let C := (5:ℝ)^(1-s)*negativeSobolevUpper a
  have det := stage4_fractional_detect 1 le_rfl s (by simpa using hs) (by simpa using hs1)
  simp only [Nat.cast_one] at det
  have hc : 0 < c := div_pos det.1 (Real.rpow_pos_of_pos (by norm_num) _)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) det.2.1
  intro ε hε
  let η := c * ε / 2
  have hη : 0 < η := half_pos (mul_pos hc hε)
  obtain ⟨R,hR,hsmall⟩ := hinit (η/C) (div_pos hη hC)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((base_errors_vanish s d R M D C hs1 hd).eventually_lt_const hη)
  refine ⟨max L (kappaStar M), (le_max_left _ _ : 1 ≤ kappaStar M).trans (le_max_right _ _), ?_⟩
  intro K hcut z hz
  obtain ⟨p,hp,t,rfl⟩ := hz
  have hstar : kappaStar M ≤ K := (le_max_right _ _).trans hcut
  have hK : 1 ≤ K := (le_max_left _ _ : 1 ≤ kappaStar M).trans hstar
  have htail := stage4_base_fractional_tail_compare s d D M K R hs hs1 hd hD hK
    (by linarith) p (q p t) (hm p hp) (fun κ hk => hcmp κ (hstar.trans hk) p hp t)
  have hhi : C * tail4 s R p < η := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (hsmall R le_rfl p hp)
  have herr := hL K ((le_max_left _ _).trans hcut)
  change c * tail4 s K (q p t) ≤ _ + C * tail4 s R p + _ at htail
  have hlt : c * tail4 s K (q p t) < c * ε := by
    dsimp [η] at hhi herr
    linarith only [htail,hhi,herr]
  exact lt_of_mul_lt_mul_left hlt hc.le

/-- Propagation of the initial Fourier tail through all supplied times below one derivative. -/
theorem stage4_base_orbit_tails :
  ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ M : ℝ, 0 ≤ M → ∀ (S : Set Profile) (q : Family),
    (∀ q₀ ∈ S, IsSchwartzSolution univ (q q₀)) → (∀ q₀ ∈ S, q q₀ 0 = q₀) →
    (∀ q₀ ∈ S, norm4 s q₀ ≤ M) → smallTails s S → smallTails s (schwartzOrbit S q) := by
  intro s hs hs1 M hM S q hsol hi hinit ht
  rcases hs.eq_or_lt with rfl | hspos
  · exact stage4_base_zero_tails M hM S q hsol hi hinit ht
  have hm : ∀ p ∈ S, ‖p.toLp 2 (volume : Measure ℝ)‖ ≤ M := fun p hp =>
    (stage4_mass_le_norm4 hspos.le p).trans (hinit p hp)
  have hms : ∀ p ∈ S, (∫ x : ℝ, p x^2) ≤ M^2 := by
    intro p hp
    rw [← schwartz_real_norm_toL2_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm p hp) 2
  by_cases hs3 : s < 3/4
  · apply fractional_tails_of_base_comparison s (3/2) (M^3) M hspos hs1
      (by linarith) (by positivity) S q hms _ ht
    intro κ hκ p hp t
    have hk : 0 < κ := zero_lt_one.trans_le ((le_max_left _ _ : 1 ≤ kappaStar M).trans hκ)
    simpa only [neg_div] using
      ((stage4_base_I_comparison M hM κ hk hκ S q hsol hi hm).1 p hp t).2
  obtain ⟨B23,hB23,orb⟩ := stage4_base_orbit_bound (2/3) (by norm_num) (by norm_num) M hM
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (∫ ξ : ℝ, (ξ^2+4)^(-2/3:ℝ))
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let D := c*B23
  have hD : 0 ≤ D := mul_nonneg hc hB23
  have hsup : ∀ p ∈ S, ∀ t : ℝ, ‖(q p t).toBoundedContinuousFunction‖ ≤ D := by
    intro p hp t
    exact (stage4_sup_le_two_thirds _).trans (mul_le_mul_of_nonneg_left
      (orb S q hsol hi (fun z hz => (stage4_norm4_mono (by linarith : (2/3:ℝ) ≤ s) z).trans
        (hinit z hz)) p hp t) hc)
  apply fractional_tails_of_base_comparison s 2 (2*D*M^2) M hspos hs1
    (by linarith) (by positivity) S q hms _ ht
  intro κ hκ p hp t
  have hk : 0 < κ := zero_lt_one.trans_le ((le_max_left _ _ : 1 ≤ kappaStar M).trans hκ)
  have cmp := (stage4_base_I_comparison M hM κ hk hκ S q hsol hi hm).2 D hD hsup p hp t
  convert cmp using 2
  norm_num

end KdV
