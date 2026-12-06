import KdVLean.HOneNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
# Physical representations of the source H¹ completion

The physical profile, its first derivative and its bounded representative are
extended from the dense real Schwartz inclusion using the proved source-norm
bounds. Agreement with Schwartz profiles and between representatives is proved.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap ENNReal Topology

namespace KdV

/-- The actual L∞ class is controlled by the source H¹ norm. -/
theorem schwartz_LInfinity_le_HOne (q : 𝓢(ℝ, ℝ)) :
    ‖q.toLp ⊤ (volume : Measure ℝ)‖ ≤ ‖schwartzToHOne q‖ := by
  rw [SchwartzMap.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  rw [eLpNorm_exponent_top q.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (schwartz_pointwise_le_HOne q))

/-- The physical real L² profile of an element of the source H¹ completion. -/
def hOneToL2 : HOne →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).toLinearMap.extendOfNorm
    schwartzToHOne.toLinearMap

@[simp]
theorem hOneToL2_schwartz (q : 𝓢(ℝ, ℝ)) :
    hOneToL2 (schwartzToHOne q) = q.toLp 2 (volume : Measure ℝ) := by
  exact LinearMap.extendOfNorm_eq
    (f := (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1)
    ⟨1, fun h => by simpa using schwartz_L2_le_HOne h⟩ q

/-- The physical L² inclusion is contractive for the source H¹ norm. -/
theorem norm_hOneToL2_le (q : HOne) : ‖hOneToL2 q‖ ≤ ‖q‖ := by
  simpa [hOneToL2] using LinearMap.norm_extendOfNorm_apply_le
    (f := (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1) 1
    (fun h => by simpa using schwartz_L2_le_HOne h) q

/-- The L² extension of the first spatial derivative from real Schwartz profiles. -/
def hOneDerivToL2 : HOne →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ((SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).comp
    schwartz_deriv).toLinearMap.extendOfNorm schwartzToHOne.toLinearMap

@[simp]
theorem hOneDerivToL2_schwartz (q : 𝓢(ℝ, ℝ)) :
    hOneDerivToL2 (schwartzToHOne q) = (schwartz_deriv q).toLp 2 (volume : Measure ℝ) := by
  exact LinearMap.extendOfNorm_eq
    (f := ((SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).comp
      schwartz_deriv).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1)
    ⟨1, fun h => by simpa using schwartz_deriv_L2_le_HOne h⟩ q

/-- The first derivative extension is controlled by the source H¹ norm. -/
theorem norm_hOneDerivToL2_le (q : HOne) : ‖hOneDerivToL2 q‖ ≤ ‖q‖ := by
  simpa [hOneDerivToL2] using LinearMap.norm_extendOfNorm_apply_le
    (f := ((SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ)).comp
      schwartz_deriv).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1) 1
    (fun h => by simpa using schwartz_deriv_L2_le_HOne h) q

/-- The bounded profile as an actual real L∞ class. -/
def hOneToLInfinity : HOne →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ ⊤ (volume : Measure ℝ)).toLinearMap.extendOfNorm
    schwartzToHOne.toLinearMap

@[simp]
theorem hOneToLInfinity_schwartz (q : 𝓢(ℝ, ℝ)) :
    hOneToLInfinity (schwartzToHOne q) = q.toLp ⊤ (volume : Measure ℝ) := by
  exact LinearMap.extendOfNorm_eq
    (f := (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ ⊤ (volume : Measure ℝ)).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1)
    ⟨1, fun h => by simpa using schwartz_LInfinity_le_HOne h⟩ q

/-- The source H¹-to-L∞ Sobolev estimate on the completed real space. -/
theorem norm_hOneToLInfinity_le (q : HOne) : ‖hOneToLInfinity q‖ ≤ ‖q‖ := by
  simpa [hOneToLInfinity] using LinearMap.norm_extendOfNorm_apply_le
    (f := (SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ ⊤ (volume : Measure ℝ)).toLinearMap)
    (e := schwartzToHOne.toLinearMap) (denseRange_schwartzToSobolevReal 1) 1
    (fun h => by simpa using schwartz_LInfinity_le_HOne h) q

/-- The source H¹ norm is the physical profile/derivative L² norm on the completion. -/
theorem hOne_norm_sq (q : HOne) :
    ‖q‖ ^ 2 = ‖hOneToL2 q‖ ^ 2 + ‖hOneDerivToL2 q‖ ^ 2 := by
  refine (denseRange_schwartzToSobolevReal 1).induction_on q ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    simpa using norm_schwartzToHOne_sq_L2 a

/-- The L∞ and L² representations are the same real function almost everywhere. -/
theorem hOneToLInfinity_ae_eq_L2 (q : HOne) :
    (hOneToLInfinity q : ℝ → ℝ) =ᵐ[volume] (hOneToL2 q : ℝ → ℝ) := by
  obtain ⟨u, hu_mem, hu⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_schwartzToSobolevReal 1) q)
  choose a ha using hu_mem
  have hseq : Tendsto (fun n : ℕ => schwartzToHOne (a n)) atTop (𝓝 q) :=
    (funext ha).symm ▸ hu
  have htop : Tendsto (fun n : ℕ => (a n).toLp ⊤ (volume : Measure ℝ))
      atTop (𝓝 (hOneToLInfinity q)) := by
    simpa [Function.comp_def] using (hOneToLInfinity.continuous.tendsto q).comp hseq
  have htwo : Tendsto (fun n : ℕ => (a n).toLp 2 (volume : Measure ℝ))
      atTop (𝓝 (hOneToL2 q)) := by
    simpa [Function.comp_def] using (hOneToL2.continuous.tendsto q).comp hseq
  have htop' : TendstoInMeasure volume (fun n : ℕ => (a n : ℝ → ℝ)) atTop
      (hOneToLInfinity q : ℝ → ℝ) :=
    (tendstoInMeasure_of_tendsto_Lp htop).congr_left (fun n => (a n).coeFn_toLp ⊤ volume)
  have htwo' : TendstoInMeasure volume (fun n : ℕ => (a n : ℝ → ℝ)) atTop
      (hOneToL2 q : ℝ → ℝ) :=
    (tendstoInMeasure_of_tendsto_Lp htwo).congr_left (fun n => (a n).coeFn_toLp 2 volume)
  exact tendstoInMeasure_ae_unique htop' htwo'

/-- The real Schwartz L² pairing is the ordinary product integral. -/
theorem schwartz_real_inner_toL2 (q h : 𝓢(ℝ, ℝ)) :
    inner ℝ (q.toLp 2 (volume : Measure ℝ)) (h.toLp 2 (volume : Measure ℝ)) =
      ∫ x : ℝ, q x * h x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume, h.coeFn_toLp 2 volume] with x hq hh
  simp [hq, hh, mul_comm]

/-- The derivative extension is the weak spatial derivative of the physical profile. -/
theorem hOne_weak_derivative (q : HOne) (φ : 𝓢(ℝ, ℝ)) :
    inner ℝ (hOneDerivToL2 q) (φ.toLp 2 (volume : Measure ℝ)) =
      -inner ℝ (hOneToL2 q) ((schwartz_deriv φ).toLp 2 (volume : Measure ℝ)) := by
  refine (denseRange_schwartzToSobolevReal 1).induction_on q ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    simpa [schwartz_real_inner_toL2, mul_comm] using
      schwartz_integral_mul_deriv_antisymm φ a

/-- The physical L² inclusion is faithful. -/
theorem hOneToL2_injective : Function.Injective hOneToL2 := by
  apply (injective_iff_map_eq_zero hOneToL2).mpr
  intro q hq
  have hinner : ∀ f : Lp ℝ 2 (volume : Measure ℝ), inner ℝ (hOneDerivToL2 q) f = 0 := by
    intro f
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top).induction_on f ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro a
      simp [hOne_weak_derivative, hq]
  have hd : hOneDerivToL2 q = 0 := inner_self_eq_zero.mp (hinner _)
  simpa [hq, hd] using hOne_norm_sq q

end KdV
