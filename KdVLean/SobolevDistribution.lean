import KdVLean.SobolevReal

/-!
# Faithful distribution realization of source Sobolev coordinates

Weighted Fourier coordinates are converted to distributions using the dual
Schwartz transform. The embedding must agree with ordinary Schwartz profiles
and be injective before the real completion supplies the D00 distribution model.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- Pointwise conjugation, as a continuous real-linear map on complex Schwartz space. -/
def schwartzConj : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp]
theorem schwartzConj_apply (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzConj q x = conj (q x) := rfl

@[simp]
theorem schwartzConj_schwartzConj (q : 𝓢(ℝ, ℂ)) :
    schwartzConj (schwartzConj q) = q := by
  ext x
  simp

@[simp]
theorem schwartzConj_smul (a : ℂ) (q : 𝓢(ℝ, ℂ)) :
    schwartzConj (a • q) = conj a • schwartzConj q := by
  ext x
  simp [smul_eq_mul]

theorem schwartzConj_surjective : Function.Surjective schwartzConj :=
  fun q => ⟨schwartzConj q, schwartzConj_schwartzConj q⟩

/-- The dual Schwartz transformation that reconstructs a distribution from weighted coordinates. -/
def sobolevTestMap (s : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) where
  toFun q := schwartzConj (weightedFourierSchwartz (-s) (schwartzConj q))
  map_add' q h := by simp
  map_smul' a q := by simp
  cont := schwartzConj.continuous.comp
    ((weightedFourierSchwartz (-s)).continuous.comp schwartzConj.continuous)

@[simp]
theorem sobolevTestMap_apply (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    sobolevTestMap s q =
      schwartzConj (weightedFourierSchwartz (-s) (schwartzConj q)) := rfl

theorem sobolevTestMap_surjective (s : ℝ) : Function.Surjective (sobolevTestMap s) := by
  exact schwartzConj_surjective.comp
    ((weightedFourierSchwartz (-s)).surjective.comp schwartzConj_surjective)

/-- Recover a tempered distribution from its source-weighted angular Fourier coordinates. -/
def weightedFourierToDistribution (s : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  (PointwiseConvergenceCLM.precomp ℂ (sobolevTestMap s)).comp
    (Lp.toTemperedDistributionCLM ℂ volume 2)

@[simp]
theorem weightedFourierToDistribution_apply (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (q : 𝓢(ℝ, ℂ)) :
    weightedFourierToDistribution s f q =
      (f : 𝓢'(ℝ, ℂ)) (sobolevTestMap s q) := rfl

theorem weightedFourierToDistribution_injective (s : ℝ) :
    Function.Injective (weightedFourierToDistribution s) := by
  intro f g hfg
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (E := ℝ) (F := ℂ) (μ := volume) (p := 2))
  ext φ
  obtain ⟨ψ, rfl⟩ := sobolevTestMap_surjective s φ
  exact congrArg (fun T : 𝓢'(ℝ, ℂ) => T ψ) hfg

/-- The source Fourier transform preserves the integrated complex inner product. -/
theorem integral_inner_angularFourierSchwartz (p q : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, inner ℂ (angularFourierSchwartz p ξ) (angularFourierSchwartz q ξ)) =
      ∫ x : ℝ, inner ℂ (p x) (q x) := by
  simpa using angularFourierL2.inner_map_map
    (p.toLp 2 (volume : Measure ℝ)) (q.toLp 2 (volume : Measure ℝ))

/-- Opposite Sobolev weights cancel in the dual pairing, with no change of Fourier scale. -/
theorem inner_weightedFourierSchwartz (s : ℝ) (p q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    inner ℂ (weightedFourierSchwartz (-s) p ξ) (weightedFourierSchwartz s q ξ) =
      inner ℂ (angularFourierSchwartz p ξ) (angularFourierSchwartz q ξ) := by
  simp [RCLike.inner_apply, mul_left_comm, mul_comm, (sobolevWeight_pos s ξ).ne']

/-- The opposite-weight Fourier pairing equals the ordinary spatial pairing. -/
theorem integral_inner_weightedFourierSchwartz (s : ℝ) (p q : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, inner ℂ (weightedFourierSchwartz (-s) p ξ)
      (weightedFourierSchwartz s q ξ)) = ∫ x : ℝ, inner ℂ (p x) (q x) := by
  simp_rw [inner_weightedFourierSchwartz]
  exact integral_inner_angularFourierSchwartz p q

/-- The distribution realization recovers the original Schwartz profile. -/
theorem weightedFourierToDistribution_toLp (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    weightedFourierToDistribution s
      ((weightedFourierSchwartz s q).toLp 2 (volume : Measure ℝ)) = (q : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [weightedFourierToDistribution_apply, Lp.toTemperedDistribution_toLp_eq]
  simpa [SchwartzMap.toTemperedDistributionCLM_apply_apply, RCLike.inner_apply',
    smul_eq_mul, mul_comm]
    using integral_inner_weightedFourierSchwartz s (schwartzConj φ) q

/-- The real Sobolev completion as a continuously embedded space of tempered distributions. -/
def sobolevRealToDistribution (s : ℝ) : SobolevReal s →L[ℝ] 𝓢'(ℝ, ℂ) :=
  ((weightedFourierToDistribution s).restrictScalars ℝ).comp (sobolevRealSubspace s).subtypeL

@[simp]
theorem sobolevRealToDistribution_apply (s : ℝ) (q : SobolevReal s) :
    sobolevRealToDistribution s q = weightedFourierToDistribution s q.val := rfl

theorem sobolevRealToDistribution_injective (s : ℝ) :
    Function.Injective (sobolevRealToDistribution s) :=
  fun _ _ h => Subtype.ext (weightedFourierToDistribution_injective s h)

/-- Embedding a real Schwartz profile into the completion preserves its actual distribution. -/
@[simp]
theorem sobolevRealToDistribution_schwartz (s : ℝ) (q : 𝓢(ℝ, ℝ)) :
    sobolevRealToDistribution s (schwartzToSobolevReal s q) =
      (schwartzComplexify q : 𝓢'(ℝ, ℂ)) := by
  exact weightedFourierToDistribution_toLp s (schwartzComplexify q)

theorem sobolevRealToDistribution_schwartz_pairing (s : ℝ) (q φ : 𝓢(ℝ, ℝ)) :
    sobolevRealToDistribution s (schwartzToSobolevReal s q) (schwartzComplexify φ) =
      ((∫ x : ℝ, φ x * q x) : ℝ) := by
  rw [sobolevRealToDistribution_schwartz]
  simp [SchwartzMap.toTemperedDistributionCLM_apply_apply, smul_eq_mul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Every completed real profile evaluates to a real number on real test functions. -/
theorem sobolevRealToDistribution_real (s : ℝ) (q : SobolevReal s) (φ : 𝓢(ℝ, ℝ)) :
    (sobolevRealToDistribution s q (schwartzComplexify φ)).im = 0 := by
  refine (denseRange_schwartzToSobolevReal s).induction_on q ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact fun a => (congrArg Complex.im
      (sobolevRealToDistribution_schwartz_pairing s a φ)).trans (Complex.ofReal_im _)

/-- Absolute integrability of the dual test-function pairing used in the realization proof. -/
theorem integrable_sobolev_test_pairing (s : ℝ) (φ q : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ => sobolevTestMap s φ ξ * weightedFourierSchwartz s q ξ) volume := by
  exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (sobolevTestMap s φ) (weightedFourierSchwartz s q)).integrable

end KdV
