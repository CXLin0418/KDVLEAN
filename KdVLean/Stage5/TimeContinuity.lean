import KdVLean.Stage5.SpatialAssembly
import Mathlib.Analysis.Normed.Group.Tannery

/-! Strong Sobolev time continuity from singleton orbital tails and the supplied H⁻¹ derivative. -/

noncomputable section
open Filter Set
open scoped Topology
namespace KdV.Stage5

theorem singleton_uniform_tails : ∀ (s : ℝ) (p : Profile), UniformTailDecay s {p} := by
  intro s p
  let w := fun j : ℤ => (1 + frequency j^2)^s * ‖p.coeff j‖^2
  let f := fun R : ℝ => fun j : ℤ => if R < |frequency j| then w j else 0
  have hw (j : ℤ) : 0 ≤ w j := by dsimp [w]; positivity
  have hpt (j : ℤ) : Tendsto (fun R => f R j) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |frequency j|] with R hR
    simp [f, not_lt.mpr hR]
  have hd : ∀ᶠ R in atTop, ∀ j, ‖f R j‖ ≤ w j := Eventually.of_forall fun R j => by
    by_cases hj : R < |frequency j| <;> simp [f,hj,Real.norm_of_nonneg (hw j),hw j]
  have hl := tendsto_tsum_of_dominated_convergence (smooth_weighted_summable p s) hpt hd
  have ht : Tendsto (fun R => standardTail s R p) atTop (𝓝 0) := by
    simpa only [standardTail, f, w, tsum_zero] using hl
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨max 0 K,le_max_left _ _,?_⟩
  intro r hr u hu
  rw [mem_singleton_iff.mp hu]
  exact hK r ((le_max_right _ _).trans hr)

private abbrev mode (s : ℝ) (p : Profile) (j : ℤ) :=
  (1+frequency j^2)^s*‖p.coeff j‖^2
private abbrev distanceMode (s : ℝ) (p q : Profile) (j : ℤ) :=
  (1+frequency j^2)^s*‖p.coeff j-q.coeff j‖^2

private theorem mode_diff_bound (s : ℝ) (p q : Profile) (j : ℤ) :
    distanceMode s p q j ≤ 2*mode s p j + 2*mode s q j := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (p.coeff j) (q.coeff j)) 2
  have hh : ‖p.coeff j-q.coeff j‖^2 ≤ 2*‖p.coeff j‖^2 + 2*‖q.coeff j‖^2 := by
    nlinarith [sq_nonneg (‖p.coeff j‖ - ‖q.coeff j‖)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+frequency j^2)^s)).trans_eq (by dsimp [mode]; ring)

private theorem distance_series (s : ℝ) (p q : Profile) :
    HasSum (distanceMode s p q) (‖toSobolev s p-toSobolev s q‖^2) := by
  rw [norm_sub_toSobolev_sq]
  apply Summable.hasSum
  apply (((smooth_weighted_summable p s).mul_left 2).add ((smooth_weighted_summable q s).mul_left 2)).of_nonneg_of_le
  · intro j
    dsimp [distanceMode]
    positivity
  · exact mode_diff_bound s p q

private theorem tail_series (s R : ℝ) (p : Profile) :
    HasSum (fun j => if R < |frequency j| then mode s p j else 0) (standardTail s R p) :=
  (show Summable (fun j => if R < |frequency j| then mode s p j else 0) from
    (smooth_weighted_summable p s).indicator _).hasSum

theorem time_frequency_split : ∀ (s R : ℝ), -1 ≤ s → 1 ≤ R → ∀ p q : Profile,
    ‖toSobolev s p - toSobolev s q‖^2 ≤
      (1+R^2)^(s+1)*‖toSobolev (-1) p - toSobolev (-1) q‖^2 + 2*standardTail s R p + 2*standardTail s R q := by
  intro s R hs _hR p q
  let W := (1+R^2)^(s+1)
  have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  apply hasSum_le _ (distance_series s p q) ((((distance_series (-1) p q).mul_left W).add
    ((tail_series s R p).mul_left 2)).add ((tail_series s R q).mul_left 2))
  intro j
  by_cases hj : R < |frequency j|
  · simp only [ite_eq_left hj]
    have hn : 0 ≤ W * distanceMode (-1) p q j := mul_nonneg hW (by dsimp [distanceMode]; positivity)
    linarith only [mode_diff_bound s p q j,hn]
  · have hx : frequency j^2 ≤ R^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hj) 2
    have ht := Real.rpow_le_rpow (by positivity : 0 ≤ 1+frequency j^2)
      (by linarith : 1+frequency j^2 ≤ 1+R^2) (by linarith : 0 ≤ s+1)
    have hw : (1+frequency j^2)^s ≤ W*(1+frequency j^2)^(-1 : ℝ) := calc
      _ = (1+frequency j^2)^(s+1)*(1+frequency j^2)^(-1 : ℝ) := by
        rw [← Real.rpow_add (by positivity),show s+1+ -1 = s by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (by positivity) _)
    simpa only [ite_eq_right hj, mul_zero, add_zero, distanceMode, mul_assoc] using
      mul_le_mul_of_nonneg_right hw (sq_nonneg ‖p.coeff j-q.coeff j‖)

theorem continuous_periodic_solution : ∀ s : ℝ, -1 ≤ s → ∀ q : ℝ → Profile, IsPeriodicSolution q → Continuous (fun t : ℝ => toSobolev s (q t)) := by
  intro s hs q hq
  let p := q 0
  let Q : Set Profile := {p}
  let F := fun _ : Profile => q
  have hm : ∀ u ∈ Q, ‖toSobolev s u‖ ≤ ‖toSobolev s p‖ := by
    intro u hu
    rw [mem_singleton_iff.mp hu]
  have hin := (spatialEquicontinuous_iff_uniformTailDecay s Q ⟨_,hm⟩).mpr (singleton_uniform_tails s p)
  obtain ⟨_,_,hall⟩ := spatial_orbit_all_orders s hs ‖toSobolev s p‖ (norm_nonneg _)
  have ht := ((hall Q F (fun _ _ => hq) (fun u hu => (mem_singleton_iff.mp hu).symm) hm).2 hin).1
  have hcont : Continuous (fun t : ℝ => toSobolev (-1) (q t)) :=
    continuous_iff_continuousAt.mpr fun t => ((hq t).choose_spec.1).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨R,_,hcut⟩ := ht (ε^2/8) (by positivity)
  let K := max 1 R
  have htail (t : ℝ) : standardTail s K (q t) < ε^2/8 :=
    hcut K (le_max_right _ _) (q t) ⟨p,mem_singleton p,t,rfl⟩
  let w := (1+K^2)^(s+1)
  have hlow : Continuous (fun t : ℝ => w*‖toSobolev (-1) (q t)-toSobolev (-1) (q t₀)‖^2) :=
    continuous_const.mul ((hcont.sub continuous_const).norm.pow 2)
  have hnear := hlow.continuousAt.eventually_lt_const (by simpa using (show (0 : ℝ) < ε^2/2 by positivity) :
    w*‖toSobolev (-1) (q t₀)-toSobolev (-1) (q t₀)‖^2 < ε^2/2)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro t hdist
  have h1 := hd hdist
  have h2 := time_frequency_split s K hs (le_max_left _ _) (q t) (q t₀)
  change w*‖toSobolev (-1) (q t)-toSobolev (-1) (q t₀)‖^2 < ε^2/2 at h1
  change _ ≤ w*‖toSobolev (-1) (q t)-toSobolev (-1) (q t₀)‖^2 + _ + _ at h2
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  linarith only [h1,h2,htail t,htail t₀]

end KdV.Stage5
