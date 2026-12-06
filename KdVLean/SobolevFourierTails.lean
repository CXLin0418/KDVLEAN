import KdVLean.Stage4.WeightConversion
import KdVLean.HOneNorm

noncomputable section
open MeasureTheory Set

namespace KdV
open Stage4

theorem stage4_norm_comparison (s : ℝ) (q : Profile) :
    Real.sqrt (min 1 ((4:ℝ)^s)) * ‖schwartzToSobolevReal s q‖ ≤ norm4 s q ∧
    norm4 s q ≤ Real.sqrt (max 1 ((4:ℝ)^s)) * ‖schwartzToSobolevReal s q‖ := by
  have h := WeightConversion.whole s q
  have hmin : (0:ℝ) ≤ min 1 ((4:ℝ)^s) := le_min zero_le_one (Real.rpow_nonneg (by norm_num) s)
  simpa only [norm4, Real.sqrt_mul hmin,
    Real.sqrt_mul (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_left 1 ((4:ℝ)^s))),
    Real.sqrt_sq (norm_nonneg _)] using
    And.intro (Real.sqrt_le_sqrt h.1) (Real.sqrt_le_sqrt h.2)

theorem stage4_translation_iff_tails :
    ∀ (s : ℝ) (S : Set Profile) (M : ℝ), (∀ q ∈ S, norm4 s q ≤ M) →
      (smallTranslations s S ↔ smallTails s S) := by
  intro s S M hM
  let l := min 1 ((4:ℝ)^s)
  let u := max 1 ((4:ℝ)^s)
  have hl : 0 < l := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) s)
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl' := Real.sqrt_pos.2 hl
  have hu' := Real.sqrt_pos.2 hu
  have hbound (q : Profile) (hq : q ∈ S) :
      ‖schwartzToSobolevReal s q‖ ≤ M / Real.sqrt l :=
    (le_div_iff₀ hl').2 (by simpa [mul_comm, l] using
      ((stage4_norm_comparison s q).1.trans (hM q hq)))
  have equiv := sobolevSpatialEquicontinuous_iff_uniformSobolevTailDecay s S _ hbound
  constructor
  · intro h
    have he : SobolevSpatialEquicontinuous s S := by
      intro ε hε
      obtain ⟨δ,hδ,hd⟩ := h (Real.sqrt l * ε) (mul_pos hl' hε)
      exact ⟨δ,hδ,fun q hq a ha => (lt_of_mul_lt_mul_left
        ((stage4_norm_comparison s _).1.trans_lt (hd q hq a ha)) hl'.le)⟩
    intro ε hε
    obtain ⟨N,hN,hn⟩ := equiv.mp he (ε/u) (div_pos hε hu)
    exact ⟨N,hN,fun K hK q hq => (WeightConversion.tail s K q).2.trans_lt
      ((mul_comm u _).trans_lt ((lt_div_iff₀ hu).mp (hn K hK q hq)))⟩
  · intro h
    have he : UniformSobolevTailDecay s S := by
      intro ε hε
      obtain ⟨N,hN,hn⟩ := h (l*ε) (mul_pos hl hε)
      exact ⟨N,hN,fun K hK q hq => lt_of_mul_lt_mul_left
        ((WeightConversion.tail s K q).1.trans_lt (hn K hK q hq)) hl.le⟩
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := equiv.mpr he (ε / Real.sqrt u) (div_pos hε hu')
    exact ⟨δ,hδ,fun q hq a ha => (stage4_norm_comparison s _).2.trans_lt
      ((mul_comm (Real.sqrt u) _).trans_lt ((lt_div_iff₀ hu').mp (hd q hq a ha)))⟩

private theorem stage4_norm_sq (s : ℝ) (q : Profile) :
    norm4 s q ^ 2 = shiftedSobolevIntegral s 2 q :=
  Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)

private theorem shifted_translate_density (s h : ℝ) (q : Profile) (ξ : ℝ) :
    shiftedSobolevDensity s 2 (schwartzTranslate h q - q) ξ =
      translationPhaseSq h ξ * shiftedSobolevDensity s 2 q ξ := by
  rw [shiftedSobolevDensity, fourier_translate_sub]
  simp [shiftedSobolevDensity, translationPhaseSq, mul_pow, mul_left_comm]

/-- The low-frequency contribution retains the restricted integral before either majorization. -/
theorem stage4_translation_restricted (s K h : ℝ) (q : Profile) :
    norm4 s (schwartzTranslate h q - q)^2 ≤
      h^2*K^2*(∫ ξ in {ξ : ℝ | K < |ξ|}ᶜ, shiftedSobolevDensity s 2 q ξ) + 4*tail4 s K q := by
  let high := {ξ : ℝ | K < |ξ|}
  have hm : MeasurableSet high := measurableSet_fourierTail K
  let g := shiftedSobolevDensity s 2 q
  let f := shiftedSobolevDensity s 2 (schwartzTranslate h q - q)
  have hf : Integrable f := WeightConversion.integrable _ _
  have hg : Integrable g := WeightConversion.integrable _ _
  have hi : (∫ ξ in high, f ξ) ≤ 4 * ∫ ξ in high, g ξ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hf.integrableOn ((hg.const_mul 4).integrableOn) hm
    exact fun ξ _ => (shifted_translate_density s h q ξ).trans_le
      (mul_le_mul_of_nonneg_right (translationPhaseSq_le_four h ξ)
        (shiftedSobolevDensity_nonneg _ _ _ _))
  have lo : (∫ ξ in highᶜ, f ξ) ≤ h^2*K^2 * ∫ ξ in highᶜ, g ξ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hf.integrableOn ((hg.const_mul _).integrableOn) hm.compl
    intro ξ hx
    have hξ : |ξ| ≤ K := le_of_not_gt hx
    have hsq : ξ^2 ≤ K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    exact (shifted_translate_density s h q ξ).trans_le (mul_le_mul_of_nonneg_right
      ((translationPhaseSq_le_mul_sq h ξ).trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg h)))
      (shiftedSobolevDensity_nonneg _ _ _ _))
  rw [stage4_norm_sq]
  change (∫ ξ, f ξ) ≤ _
  rw [← integral_add_compl hm hf]
  exact (add_le_add hi lo).trans_eq (add_comm _ _)

theorem stage4_translation_split :
    ∀ (s K : ℝ), 0 ≤ s → 1 ≤ K → ∀ (q : Profile) (h : ℝ),
      norm4 s (schwartzTranslate h q - q)^2 ≤ h^2*K^2*norm4 s q^2 + 4*tail4 s K q ∧
      norm4 s (schwartzTranslate h q - q)^2 ≤ h^2*K^2*(K^2+4)^s*Q 0 q + 4*tail4 s K q := by
  intro s K hs hK q h
  let low := {ξ : ℝ | K < |ξ|}ᶜ
  have hl : MeasurableSet low := (measurableSet_fourierTail K).compl
  let g := shiftedSobolevDensity s 2 q
  let z := fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  have hg : Integrable g := WeightConversion.integrable s q
  have hz : Integrable z := integrable_sq_fourier_real q
  have hm : (∫ ξ in low, g ξ) ≤ norm4 s q ^ 2 := by
    rw [stage4_norm_sq]
    exact setIntegral_le_integral hg (ae_of_all _ (shiftedSobolevDensity_nonneg s 2 q))
  have hz0 : (∫ ξ in low, z ξ) ≤ Q 0 q := by
    simpa [z, Q, ← integral_sq_fourier_real q] using
      (setIntegral_le_integral (s := low) hz (ae_of_all _ (fun ξ => sq_nonneg _)))
  have hw : (∫ ξ in low, g ξ) ≤ (K^2+4)^s * Q 0 q := by
    calc
      _ ≤ ∫ ξ in low, (K^2+4)^s * z ξ := by
        apply setIntegral_mono_on hg.integrableOn ((hz.const_mul _).integrableOn) hl
        intro ξ hx
        have hξ : |ξ| ≤ K := le_of_not_gt hx
        have hsq : ξ^2 ≤ K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (show ξ^2+2^2 ≤ K^2+4 by linarith) hs) (sq_nonneg _)
      _ = _ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hz0 (Real.rpow_nonneg (by positivity) _)
  have ha : 0 ≤ h^2*K^2 := by positivity
  have hsplit := stage4_translation_restricted s K h q
  refine ⟨hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hm ha) (le_refl (4*tail4 s K q))), ?_⟩
  simpa only [mul_assoc] using hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hw ha) (le_refl (4*tail4 s K q)))

end KdV
