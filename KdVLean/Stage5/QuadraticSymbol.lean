import KdVLean.Stage5.Resolvent

/-! Fourier coefficients of the squared periodic free kernel and their convolution formula. -/

noncomputable section
open MeasureTheory
namespace KdV.Stage5

/-- Real Fourier eigenvalue of the free periodic resolvent. -/
def resolventWeight (κ : ℝ) (j : ℤ) : ℝ := (frequency j ^ 2 + κ ^ 2)⁻¹

/-- Coefficient of the doubled-parameter kernel in the square identity. -/
def quadraticFactor (κ : ℝ) : ℝ := (Real.cosh (κ / 2) / Real.sinh (κ / 2)) / κ

/-- Constant term left by the cross product of the two geometric image sums. -/
def meanFactor (κ : ℝ) : ℝ := (8 * κ ^ 2 * Real.sinh (κ / 2) ^ 2)⁻¹

/-- Scalar weight multiplying a single squared Fourier coefficient in the quadratic trace. -/
def quadraticWeight (κ : ℝ) (j : ℤ) : ℝ :=
  quadraticFactor κ * resolventWeight (2 * κ) j + if j = 0 then meanFactor κ else 0

/-- The periodized Green kernel is real-valued in its complex Fourier realization. -/
theorem periodicGreen_real (κ : ℝ) : 0 < κ → ∀ z : UnitAddCircle,
    (starRingEnd ℂ) (periodicGreen κ z) = periodicGreen κ z := by
  intro hκ z
  let x := AddCircle.equivIco (1 : ℝ) 0 z
  have hx : x.val ∈ Set.Icc (0 : ℝ) 1 := ⟨x.property.1, by simpa only [zero_add] using x.property.2.le⟩
  rw [← (AddCircle.coe_equivIco (a := (0 : ℝ)) (y := z)), periodicGreen_on_period κ hκ x.val hx]
  exact Complex.conj_ofReal _

/-- Fourier expansion of the squared kernel keeps its extra constant exclusively in the mean. -/
theorem fourierCoeff_periodicGreen_square (κ : ℝ) : 0 < κ → ∀ j : ℤ,
    fourierCoeff (fun z => periodicGreen κ z ^ 2) j = (quadraticWeight κ j : ℂ) := by
  intro hκ j
  let A : ℂ := (Real.cosh (κ / 2) / Real.sinh (κ / 2) / κ : ℝ)
  let B : ℂ := ((8 * κ ^ 2 * Real.sinh (κ / 2) ^ 2)⁻¹ : ℝ)
  let G := periodicGreen (2 * κ)
  have he : (fun z => periodicGreen κ z ^ 2) = A • ⇑G + B • ⇑(fourier (T := (1 : ℝ)) 0) := by
    funext z
    simpa only [G, A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fourier_zero, mul_one] using periodicGreen_square κ hκ z
  have hi : Integrable (A • ⇑G) AddCircle.haarAddCircle :=
    (G.continuous.const_smul A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₀ : Integrable (B • ⇑(fourier (T := (1 : ℝ)) 0)) AddCircle.haarAddCircle :=
    ((fourier 0).continuous.const_smul B).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he, fourierCoeff.add hi hi₀, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul,
    fourierCoeff_fourier, show fourierCoeff G j = (resolventWeight (2 * κ) j : ℂ) from fourierCoeff_periodicGreen (2 * κ) (by positivity) j]
  by_cases hj : j = 0 <;> simp [hj, quadraticWeight, quadraticFactor, meanFactor, A, B]

private theorem shifted_coeff (G : C(UnitAddCircle, ℂ)) (n j : ℤ) :
    fourierCoeff (fourier (-j) * G : C(UnitAddCircle, ℂ)) n = fourierCoeff G (n + j) := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  change fourier (-n) x * (fourier (-j) x * G x) = fourier (-(n + j)) x * G x
  rw [← mul_assoc, ← fourier_add, neg_add]

/-- The convolution of two resolvent symbols is the Fourier coefficient of the squared Green kernel. -/
theorem resolvent_correlation (κ : ℝ) : 0 < κ → ∀ j : ℤ,
    HasSum (fun n : ℤ => resolventWeight κ (n + j) * resolventWeight κ n) (quadraticWeight κ j) := by
  intro hκ j
  let G := periodicGreen κ
  let P := fourier (T := (1 : ℝ)) (-j) * G
  let g : CircleL2 := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G
  let p : CircleL2 := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P
  let e := (fourierBasis (T := 1)).repr
  have hg (n : ℤ) : e g n = (resolventWeight κ n : ℂ) :=
    (fourierBasis_repr g n).trans ((fourierCoeff_toLp G n).trans (fourierCoeff_periodicGreen κ hκ n))
  have hp (n : ℤ) : e p n = (resolventWeight κ (n + j) : ℂ) :=
    (fourierBasis_repr p n).trans ((fourierCoeff_toLp P n).trans ((shifted_coeff G n j).trans (fourierCoeff_periodicGreen κ hκ (n + j))))
  have hseries := lp.hasSum_inner (𝕜 := ℂ) (e g) (e p)
  have he : inner ℂ g p = fourierCoeff (fun z => periodicGreen κ z ^ 2) j := by
    rw [L2.inner_def, fourierCoeff]
    apply integral_congr_ae
    have hg' : (g : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] G := ContinuousMap.coeFn_toLp _ G
    have hp' : (p : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] P := ContinuousMap.coeFn_toLp _ P
    filter_upwards [hg', hp'] with z hG hP
    change inner ℂ (g z) (p z) = _
    change g z = G z at hG
    change p z = P z at hP
    rw [hG, hP]
    change inner ℂ (periodicGreen κ z) (fourier (-j) z * periodicGreen κ z) = _
    simp [RCLike.inner_apply, periodicGreen_real κ hκ, smul_eq_mul, sq, mul_assoc]
  rw [e.inner_map_map, he, fourierCoeff_periodicGreen_square κ hκ j] at hseries
  apply Complex.hasSum_ofReal.mp
  simpa only [RCLike.inner_apply, hg, hp, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm] using hseries

end KdV.Stage5
