import KdVLean.FourierNormalization

/-!
# Source Sobolev weights on Schwartz space

The weight acts on the angular frequency from `FourierNormalization`.
These maps will realize the source Sobolev norm before completing real profiles.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace KdV

/-- The square root of the source Sobolev norm weight. -/
def sobolevWeight (s ξ : ℝ) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- The Sobolev weight is a legitimate multiplier of Schwartz functions. -/
theorem sobolevWeight_hasTemperateGrowth (s : ℝ) :
    (sobolevWeight s).HasTemperateGrowth := by
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (s / 2)

theorem complex_sobolevWeight_hasTemperateGrowth (s : ℝ) :
    (fun ξ : ℝ => (sobolevWeight s ξ : ℂ)).HasTemperateGrowth := by
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (sobolevWeight_hasTemperateGrowth s)

theorem sobolevWeight_pos (s ξ : ℝ) : 0 < sobolevWeight s ξ := by
  exact Real.rpow_pos_of_pos (by positivity) _

@[simp]
theorem sobolevWeight_neg (s ξ : ℝ) :
    sobolevWeight (-s) ξ = (sobolevWeight s ξ)⁻¹ := by
  simpa [sobolevWeight, neg_div] using
    Real.rpow_neg (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity) (s / 2)

/-- Squaring this weight gives exactly the factor in the manuscript's norm. -/
theorem sobolevWeight_sq (s ξ : ℝ) :
    sobolevWeight s ξ ^ 2 = (1 + ξ ^ 2) ^ s := by
  rw [sobolevWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp

/-- Multiplication by the source Sobolev weight on complex Schwartz functions. -/
def sobolevWeightSchwartz (s : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ => (sobolevWeight s ξ : ℂ))

@[simp]
theorem sobolevWeightSchwartz_apply (s : ℝ) (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    sobolevWeightSchwartz s q ξ = (sobolevWeight s ξ : ℂ) * q ξ := by
  simp [sobolevWeightSchwartz, complex_sobolevWeight_hasTemperateGrowth, smul_eq_mul]

@[simp]
theorem sobolevWeightSchwartz_neg_cancel (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    sobolevWeightSchwartz (-s) (sobolevWeightSchwartz s q) = q := by
  ext ξ
  simp [(sobolevWeight_pos s ξ).ne']

/-- The source weight and its reciprocal are inverse Schwartz multipliers. -/
def sobolevWeightSchwartzEquiv (s : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (sobolevWeightSchwartz s) (sobolevWeightSchwartz (-s))
    (sobolevWeightSchwartz_neg_cancel s)
    (fun q => by simpa using sobolevWeightSchwartz_neg_cancel (-s) q)

@[simp]
theorem sobolevWeightSchwartzEquiv_apply (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    sobolevWeightSchwartzEquiv s q = sobolevWeightSchwartz s q := rfl

/-- The weighted angular Fourier transform on complex Schwartz functions. -/
def weightedFourierSchwartz (s : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  angularFourierSchwartz.trans (sobolevWeightSchwartzEquiv s)

@[simp]
theorem weightedFourierSchwartz_apply (s : ℝ) (q : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    weightedFourierSchwartz s q ξ =
      (sobolevWeight s ξ : ℂ) * angularFourierSchwartz q ξ := by
  simp [weightedFourierSchwartz]

/-- The weighted Fourier realization has exactly the source Sobolev norm. -/
theorem norm_weightedFourierSchwartz_toL2_sq (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    ‖(weightedFourierSchwartz s q).toLp 2 (volume : Measure ℝ)‖ ^ 2 =
      ∫ ξ : ℝ, (1 + ξ ^ 2) ^ s * ‖angularFourierSchwartz q ξ‖ ^ 2 := by
  simp_rw [schwartz_norm_toL2_sq, weightedFourierSchwartz_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sobolevWeight_sq]

/-- The source weighted norm integral is finite for each Schwartz profile. -/
theorem integrable_sobolev_norm_integrand (s : ℝ) (q : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ s * ‖angularFourierSchwartz q ξ‖ ^ 2) volume := by
  simpa [weightedFourierSchwartz_apply, norm_mul, mul_pow, sobolevWeight_sq] using
    ((weightedFourierSchwartz s q).memLp 2 volume).norm.integrable_sq

/-- The canonical real-linear inclusion of real profiles into complex Schwartz space. -/
def schwartzComplexify : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

@[simp]
theorem schwartzComplexify_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzComplexify q x = (q x : ℂ) := rfl

theorem schwartzComplexify_injective : Function.Injective schwartzComplexify := by
  intro q h heq
  ext x
  exact Complex.ofReal_injective (congrArg (fun f : 𝓢(ℝ, ℂ) => f x) heq)

/-- Real profiles represented by their source-weighted angular Fourier functions in L². -/
def realSchwartzWeightedFourier (s : ℝ) :
    𝓢(ℝ, ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume).comp
    (((weightedFourierSchwartz s).toContinuousLinearMap.restrictScalars ℝ).comp
      schwartzComplexify)

@[simp]
theorem realSchwartzWeightedFourier_apply (s : ℝ) (q : 𝓢(ℝ, ℝ)) :
    realSchwartzWeightedFourier s q =
      (weightedFourierSchwartz s (schwartzComplexify q)).toLp 2 (volume : Measure ℝ) := rfl

theorem realSchwartzWeightedFourier_injective (s : ℝ) :
    Function.Injective (realSchwartzWeightedFourier s) := by
  exact ((SchwartzMap.injective_toLp (E := ℝ) (F := ℂ) 2 volume).comp
    (weightedFourierSchwartz s).injective).comp schwartzComplexify_injective

theorem norm_realSchwartzWeightedFourier_sq (s : ℝ) (q : 𝓢(ℝ, ℝ)) :
    ‖realSchwartzWeightedFourier s q‖ ^ 2 =
      ∫ ξ : ℝ, (1 + ξ ^ 2) ^ s *
        ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  exact norm_weightedFourierSchwartz_toL2_sq s (schwartzComplexify q)

end KdV
