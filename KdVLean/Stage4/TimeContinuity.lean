import KdVLean.Stage4.OrbitTails
import KdVLean.Stage4.ProfileDifference
import KdVLean.Stage4.IntervalTranslationAverage

/-! Continuity in the shifted manuscript norm and the real Sobolev completion. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV
open Stage4

/-- An indexed orbit with a continuous H⁻¹ embedding and uniform tails is Hˢ-continuous. -/
theorem stage4_continuous_from_uniform_tails (s : ℝ) (hs : 0 ≤ s) (u : ℝ → Profile)
    (hc : Continuous (fun t : ℝ => schwartzToHMinusOne (u t)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, tail4 s K (u t) < ε) :
    Continuous (fun t : ℝ => schwartzToSobolevReal s (u t)) ∧
    ∀ t₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      |t-t₀| < δ → norm4 s (u t-u t₀) < ε := by
  have hx (t₀ ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      |t-t₀| < δ → norm4 s (u t-u t₀) < ε := by
    obtain ⟨K,hK,hT⟩ := ht (ε^2/8) (by positivity)
    let w := (K^2+4)^(s+1)
    have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
    have hlow : Continuous (fun t : ℝ =>
        w * ‖schwartzToHMinusOne (u t) - schwartzToHMinusOne (u t₀)‖^2) :=
      continuous_const.mul (((hc.sub continuous_const).norm).pow 2)
    have hnear := hlow.continuousAt.eventually_lt_const (by simpa using
      (show (0:ℝ) < ε^2/2 by positivity) :
      w * ‖schwartzToHMinusOne (u t₀) - schwartzToHMinusOne (u t₀)‖^2 < ε^2/2)
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hnear
    refine ⟨δ,hδ,?_⟩
    intro t hdist
    have h1 := hd (show dist t t₀ < δ by simpa only [Real.dist_eq] using hdist)
    have h2 := stage4_difference_split s K hs hK (u t) (u t₀)
    have h3 : norm4 (-1) (u t-u t₀)^2 ≤
        ‖schwartzToHMinusOne (u t)-schwartzToHMinusOne (u t₀)‖^2 := by
      rw [norm4,Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
      simpa only [map_sub] using shiftedSobolevIntegral_le_norm_sq (-1) 2 (by norm_num)
        (by norm_num) (u t-u t₀)
    have he := mul_le_mul_of_nonneg_left h3 hw
    change w * ‖schwartzToHMinusOne (u t)-schwartzToHMinusOne (u t₀)‖^2 < ε^2/2 at h1
    change norm4 s (u t-u t₀)^2 ≤ w * norm4 (-1) (u t-u t₀)^2 + _ at h2
    have hl : norm4 s (u t-u t₀)^2 < ε^2 := by linarith [hT t,hT t₀]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hε.le).mp hl
  refine ⟨?_,hx⟩
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hx t₀ ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have hn := hd t (by simpa only [Real.dist_eq] using ht)
  have hcomp : ‖schwartzToSobolevReal s (u t-u t₀)‖^2 ≤ norm4 s (u t-u t₀)^2 := by
    have hw : (1:ℝ) ≤ 4^s := Real.one_le_rpow (by norm_num) hs
    simpa only [min_eq_left hw,one_mul,norm4,Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
      using (WeightConversion.whole s (u t-u t₀)).1
  simpa only [dist_eq_norm,map_sub] using
    ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hcomp).trans_lt hn


/-- Singleton translation continuity follows from the actual integrable Schwartz density. -/
theorem stage4_smallTranslations_singleton (s : ℝ) (p : Profile) : smallTranslations s {p} := by
  let g := shiftedSobolevDensity s 2 p
  have hg : Integrable g := WeightConversion.integrable s p
  let F (h ξ : ℝ) := translationPhaseSq h ξ * g ξ
  have hlim : Tendsto (fun h : ℝ => ∫ ξ : ℝ, F h ξ) (𝓝 0) (𝓝 0) := by
    have dct := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ : ℝ => (0:ℝ))
      (l := 𝓝 0) (μ := (volume : Measure ℝ)) (fun ξ => 4*g ξ)
    apply (show (∫ _ : ℝ, (0:ℝ)) = 0 by simp) ▸ dct
    · exact Eventually.of_forall fun h =>
        ((continuous_translationPhaseSq.comp (continuous_const.prodMk continuous_id)).mul
          (continuous_shiftedSobolevDensity s 2 (by norm_num) p)).aestronglyMeasurable
    · refine Eventually.of_forall fun h => ae_of_all _ fun ξ => ?_
      have h0 := shiftedSobolevDensity_nonneg s 2 p ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (translationPhaseSq_nonneg h ξ) h0)]
      exact mul_le_mul_of_nonneg_right (translationPhaseSq_le_four h ξ) h0
    · exact hg.const_mul 4
    · refine ae_of_all _ fun ξ => ?_
      have hc : Continuous (fun h : ℝ => translationPhaseSq h ξ * g ξ) :=
        (continuous_translationPhaseSq.comp (continuous_id.prodMk continuous_const)).mul continuous_const
      simpa only [F,translationPhaseSq,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
        sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using (hc.continuousAt (x := 0)).tendsto
  have value (h : ℝ) : norm4 s (schwartzTranslate h p - p)^2 = ∫ ξ : ℝ, F h ξ := by
    rw [norm4,Real.sq_sqrt (shiftedSobolevIntegral_nonneg _ _ _)]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    simp only [F,g,shiftedSobolevDensity,fourier_translate_sub,translationPhaseSq,norm_mul,mul_pow]
    ring
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const (sq_pos_of_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro z hz h hh
  subst z
  apply (sq_lt_sq₀ (show 0 ≤ norm4 s (schwartzTranslate h p-p) from Real.sqrt_nonneg _) hε.le).mp
  rw [value]
  exact hd (by simpa only [Real.dist_eq,sub_zero] using hh)

/-- Every supplied Section 1 trajectory is continuous at every nonnegative real Sobolev order. -/
theorem stage4_continuous_solution :
  ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ → Profile, IsSchwartzSolution univ u →
    Continuous (fun t : ℝ => schwartzToSobolevReal s (u t)) ∧
    ∀ t₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t-t₀| < δ → norm4 s (u t - u t₀) < ε := by
  intro s hs u hu
  have ht := stage4_orbit_tails s hs (norm4 s (u 0)) (Real.sqrt_nonneg _) {u 0} (fun _ => u)
    (fun _ _ => hu) (fun p hp => (mem_singleton_iff.mp hp).symm)
    (fun p hp => by rw [mem_singleton_iff.mp hp])
    (stage4_smallTails_of_interval_translations s _ (stage4_smallTranslations_singleton s _))
  apply stage4_continuous_from_uniform_tails s hs u (continuous_solution_hminusOne hu)
  intro ε he
  obtain ⟨K,hK,hall⟩ := ht ε he
  exact ⟨K,hK,fun t => hall K le_rfl (u t) ⟨u 0, mem_singleton _, t, rfl⟩⟩

end KdV
