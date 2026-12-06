import KdVLean.Stage4.WeightConversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set
namespace KdV
open Stage4

/-- The manuscript's normalized uniform average, before integration in frequency. -/
theorem stage4_translation_interval_average (a ξ : ℝ) (ha : 0 < a) (hξ : ξ ≠ 0) :
    (∫ h in 0..a, translationPhaseSq h ξ) / a =
      2*(1-Real.sin (a*ξ)/(a*ξ)) := by
  have hc : IntervalIntegrable (fun h : ℝ => Real.cos (h*ξ)) volume 0 a :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  simp_rw [translationPhaseSq_eq_cos]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const hc, intervalIntegral.integral_const]
  have hv : ξ*(∫ h in 0..a, Real.cos (h*ξ)) = Real.sin (a*ξ) := by
    simp
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp [ha.ne',hξ]
  nlinarith [hv]

theorem stage4_translation_interval_detect (a ξ : ℝ) (ha : 0 < a) (hξ : 2/a ≤ |ξ|) :
    1 ≤ (∫ h in 0..a, translationPhaseSq h ξ) / a := by
  have hn : ξ ≠ 0 := by intro h; simp [h] at hξ; linarith [div_pos (by norm_num : (0:ℝ)<2) ha]
  have hm : 2 ≤ |a*ξ| := by
    rw [abs_mul, abs_of_pos ha, mul_comm]
    exact (div_le_iff₀ ha).mp hξ
  have ht : |Real.sin (a*ξ)/(a*ξ)| ≤ 1/2 := by
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr (mul_ne_zero ha.ne' hn)) (by norm_num : (0:ℝ)<2)]
    linarith [Real.abs_sin_le_one (a*ξ)]
  rw [stage4_translation_interval_average a ξ ha hn]
  linarith [(le_abs_self (Real.sin (a*ξ)/(a*ξ))).trans ht]


/-- The uniform-interval reverse estimate before taking the family supremum. -/
theorem stage4_interval_translation_integrable_estimate (s a : ℝ) (ha : 0 < a) (q : Profile) :
    IntervalIntegrable (fun h : ℝ => norm4 s (schwartzTranslate h q-q)^2) volume 0 a ∧
    (∫ ξ in {ξ : ℝ | 2/a ≤ |ξ|}, shiftedSobolevDensity s 2 q ξ) ≤
      (∫ h in 0..a, norm4 s (schwartzTranslate h q - q)^2) / a := by
  let H := Ioc (0:ℝ) a
  let S := {ξ : ℝ | 2/a ≤ |ξ|}
  let g := shiftedSobolevDensity s 2 q
  let f := fun p : ℝ × ℝ => translationPhaseSq p.1 p.2 * g p.2
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hg : Integrable g := WeightConversion.integrable s q
  have hfour : IntegrableOn (fun _ : ℝ => (4:ℝ)) H :=
    integrableOn_const (by simp [H,Real.volume_Ioc])
  have hf : Integrable f ((volume.restrict H).prod volume) := by
    apply (hfour.mul_prod hg).mono_nonneg
    · exact ((continuous_translationPhaseSq).mul
        ((continuous_shiftedSobolevDensity s 2 (by norm_num) q).comp continuous_snd)).aestronglyMeasurable
    · exact ae_of_all _ fun p => mul_nonneg (translationPhaseSq_nonneg _ _)
        (shiftedSobolevDensity_nonneg _ _ _ _)
    · exact ae_of_all _ fun p => mul_le_mul_of_nonneg_right (translationPhaseSq_le_four _ _)
        (shiftedSobolevDensity_nonneg _ _ _ _)
  have hh (x : ℝ) : (∫ ξ, f (x,ξ)) = norm4 s (schwartzTranslate x q-q)^2 := by
    rw [norm4, Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
    apply integral_congr_ae
    apply ae_of_all
    intro ξ
    simp only [f,g,shiftedSobolevDensity,fourier_translate_sub,translationPhaseSq,norm_mul,mul_pow]
    ring
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
    exact hf.integral_prod_left.congr (ae_of_all _ hh)
  · rw [le_div_iff₀ ha]
    calc
      _ = ∫ ξ in S, a*g ξ := by rw [integral_const_mul,mul_comm]
      _ ≤ ∫ ξ in S, ∫ h in H, f (h,ξ) := by
        apply setIntegral_mono_on ((hg.const_mul a).integrableOn) hf.integral_prod_right.integrableOn hS
        intro ξ hξ
        change a*g ξ ≤ ∫ h in H, translationPhaseSq h ξ*g ξ
        rw [integral_mul_const, ← intervalIntegral.integral_of_le ha.le]
        have hd := (le_div_iff₀ ha).mp (stage4_translation_interval_detect _ _ ha hξ)
        exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hd) (shiftedSobolevDensity_nonneg _ _ _ _)
      _ ≤ ∫ ξ, ∫ h in H, f (h,ξ) := setIntegral_le_integral hf.integral_prod_right
        (ae_of_all _ fun ξ => integral_nonneg fun h => mul_nonneg (translationPhaseSq_nonneg _ _)
          (shiftedSobolevDensity_nonneg _ _ _ _))
      _ = ∫ h in H, ∫ ξ, f (h,ξ) := (integral_integral_swap hf).symm
      _ = _ := by simp only [hh,intervalIntegral.integral_of_le ha.le,H]


/-- The uniform-interval reverse estimate before taking the family supremum. -/
theorem stage4_tail_le_interval_translation (s a : ℝ) (ha : 0 < a) (q : Profile) :
    (∫ ξ in {ξ : ℝ | 2/a ≤ |ξ|}, shiftedSobolevDensity s 2 q ξ) ≤
      (∫ h in 0..a, norm4 s (schwartzTranslate h q - q)^2) / a :=
  (stage4_interval_translation_integrable_estimate s a ha q).2

/-- Reverse direction of the source criterion using normalized Lebesgue measure on [0,a]. -/
theorem stage4_smallTails_of_interval_translations (s : ℝ) (S : Set Profile)
    (hs : smallTranslations s S) : smallTails s S := by
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := hs (Real.sqrt (ε/2)) (Real.sqrt_pos.mpr (by positivity))
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  refine ⟨max 1 (2/a), le_max_left _ _, ?_⟩
  intro K hK q hq
  have hcut : 2/a ≤ K := (le_max_right _ _).trans hK
  have ht : tail4 s K q ≤ ∫ ξ in {ξ : ℝ | 2/a ≤ |ξ|}, shiftedSobolevDensity s 2 q ξ := by
    apply setIntegral_mono_set (WeightConversion.integrable s q).integrableOn
      (ae_of_all _ (shiftedSobolevDensity_nonneg s 2 q))
    exact ae_of_all _ fun ξ (hξ : K < |ξ|) => hcut.trans hξ.le
  have hmean : (∫ h in 0..a, norm4 s (schwartzTranslate h q - q)^2) ≤
      ∫ _h in (0:ℝ)..a, ε/2 := by
    apply intervalIntegral.integral_mono_on ha.le
      (stage4_interval_translation_integrable_estimate s a ha q).1 intervalIntegrable_const
    intro h hh
    have hsmall := hmod q hq h (by rw [abs_of_nonneg hh.1]; exact hh.2.trans_lt (half_lt_self hδ))
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsmall.le 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have hv : (∫ _h in (0:ℝ)..a, ε/2) / a = ε/2 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  exact ((ht.trans (stage4_interval_translation_integrable_estimate s a ha q).2).trans
    ((div_le_div_of_nonneg_right hmean ha.le).trans_eq hv)).trans_lt (half_lt_self hε)

end KdV
