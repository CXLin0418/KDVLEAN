import KdVLean.SchwartzFourier
import KdVLean.SchwartzCalculus

/-!
# The physical H¹ norm for real Schwartz profiles

This P01 prerequisite connects the exact source Fourier norm from D00 to the
spatial square integrals of a profile and its first derivative. It supplies the
estimates needed to extend the physical H¹ representations to the completion.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace KdV

/-- Real-profile Plancherel with the exact source angular normalization. -/
theorem integral_sq_fourier_real (q : 𝓢(ℝ, ℝ)) :
    (∫ ξ : ℝ, ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) =
      ∫ x : ℝ, q x ^ 2 := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    integral_norm_sq_angularFourierSchwartz (schwartzComplexify q)

/-- The squared Fourier modulus of the spatial derivative, with no extra 2π. -/
theorem norm_sq_fourier_deriv_real (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    ‖angularFourierSchwartz (schwartzComplexify (schwartz_deriv q)) ξ‖ ^ 2 =
      ξ ^ 2 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  simp [schwartz_deriv, fourier_deriv_schwartz, mul_pow]

/-- Absolute integrability of the Fourier square modulus. -/
theorem integrable_sq_fourier_real (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2)
      volume :=
  ((angularFourierSchwartz (schwartzComplexify q)).memLp 2 volume).norm.integrable_sq

/-- Absolute integrability of the derivative contribution to the H¹ norm. -/
theorem integrable_frequency_sq_fourier_real (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : ℝ => ξ ^ 2 *
      ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) volume := by
  exact (integrable_sq_fourier_real (schwartz_deriv q)).congr
    (Filter.Eventually.of_forall (norm_sq_fourier_deriv_real q))

/-- Plancherel for the spatial derivative of a real Schwartz profile. -/
theorem integral_frequency_sq_fourier_real (q : 𝓢(ℝ, ℝ)) :
    (∫ ξ : ℝ, ξ ^ 2 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) =
      ∫ x : ℝ, deriv (q : ℝ → ℝ) x ^ 2 := by
  simp_rw [← norm_sq_fourier_deriv_real]
  exact integral_sq_fourier_real (schwartz_deriv q)

/-- The exact source H¹ norm is the sum of the two spatial square integrals. -/
theorem norm_schwartzToHOne_sq (q : 𝓢(ℝ, ℝ)) :
    ‖schwartzToHOne q‖ ^ 2 =
      (∫ x : ℝ, q x ^ 2) + ∫ x : ℝ, deriv (q : ℝ → ℝ) x ^ 2 := by
  rw [norm_schwartzToSobolevReal_sq]
  simp_rw [Real.rpow_one, add_mul, one_mul]
  rw [integral_add (integrable_sq_fourier_real q) (integrable_frequency_sq_fourier_real q),
    integral_sq_fourier_real, integral_frequency_sq_fourier_real]

/-- The actual real L² class of a Schwartz profile has its spatial integral norm. -/
theorem schwartz_real_norm_toL2_sq (q : 𝓢(ℝ, ℝ)) :
    ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 = ∫ x : ℝ, q x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume] with x hx
  simp [hx, pow_two]

/-- The H¹ norm identity expressed using the actual real L² classes. -/
theorem norm_schwartzToHOne_sq_L2 (q : 𝓢(ℝ, ℝ)) :
    ‖schwartzToHOne q‖ ^ 2 = ‖q.toLp 2 (volume : Measure ℝ)‖ ^ 2 +
      ‖(schwartz_deriv q).toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  simpa [schwartz_real_norm_toL2_sq] using norm_schwartzToHOne_sq q

/-- The physical L² norm is bounded by the source H¹ norm. -/
theorem schwartz_L2_le_HOne (q : 𝓢(ℝ, ℝ)) :
    ‖q.toLp 2 (volume : Measure ℝ)‖ ≤ ‖schwartzToHOne q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_schwartzToHOne_sq_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The physical first derivative has L² norm bounded by the source H¹ norm. -/
theorem schwartz_deriv_L2_le_HOne (q : 𝓢(ℝ, ℝ)) :
    ‖(schwartz_deriv q).toLp 2 (volume : Measure ℝ)‖ ≤ ‖schwartzToHOne q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_schwartzToHOne_sq_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A Schwartz profile has a zero boundary term at positive spatial infinity. -/
theorem schwartz_integral_Ioi_deriv (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (∫ y : ℝ in Set.Ioi x, deriv (q : ℝ → ℝ) y) = -q x := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _ => q.hasDerivAt y) (schwartz_deriv_integrable q).integrableOn
    (q.tendsto_cocompact.mono_left atTop_le_cocompact)

/-- The derivative of the profile square is dominated by its H¹ energy density. -/
theorem schwartz_square_deriv_bound (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ‖deriv (fun y : ℝ => q y * q y) x‖ ≤ q x ^ 2 + deriv (q : ℝ → ℝ) x ^ 2 := by
  change ‖deriv ((q : ℝ → ℝ) * (q : ℝ → ℝ)) x‖ ≤ _
  rw [((q.hasDerivAt x).mul (q.hasDerivAt x)).deriv, Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [sq_nonneg (q x + deriv (q : ℝ → ℝ) x)]
  · nlinarith [sq_nonneg (q x - deriv (q : ℝ → ℝ) x)]

/-- The pointwise Sobolev bound follows from decay and the physical energy identity. -/
theorem schwartz_sq_le_HOne_sq (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    q x ^ 2 ≤ ‖schwartzToHOne q‖ ^ 2 := by
  have hboundary := schwartz_integral_Ioi_deriv (schwartz_mul q q) x
  have henergy : Integrable (fun y : ℝ => q y ^ 2 + deriv (q : ℝ → ℝ) y ^ 2) volume :=
    (q.memLp 2 volume).integrable_sq.add ((schwartz_deriv q).memLp 2 volume).integrable_sq
  calc
    q x ^ 2 = ‖∫ y : ℝ in Set.Ioi x, deriv (schwartz_mul q q : ℝ → ℝ) y‖ := by
      simp [hboundary, ← pow_two, Real.norm_eq_abs]
    _ ≤ ∫ y : ℝ in Set.Ioi x, ‖deriv (schwartz_mul q q : ℝ → ℝ) y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in Set.Ioi x, q y ^ 2 + deriv (q : ℝ → ℝ) y ^ 2 :=
      integral_mono (schwartz_deriv_integrable (schwartz_mul q q)).norm.integrableOn
        henergy.integrableOn (schwartz_square_deriv_bound q)
    _ ≤ ∫ y : ℝ, q y ^ 2 + deriv (q : ℝ → ℝ) y ^ 2 :=
      setIntegral_le_integral henergy
        (Filter.Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = ‖schwartzToHOne q‖ ^ 2 := by
      rw [integral_add (f := fun y : ℝ => q y ^ 2)
        (g := fun y : ℝ => deriv (q : ℝ → ℝ) y ^ 2) (q.memLp 2 volume).integrable_sq
        ((schwartz_deriv q).memLp 2 volume).integrable_sq, norm_schwartzToHOne_sq]

/-- The pointwise H¹ bound for a real Schwartz profile. -/
theorem schwartz_pointwise_le_HOne (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ‖q x‖ ≤ ‖schwartzToHOne q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [Real.norm_eq_abs] using schwartz_sq_le_HOne_sq q x

/-- The bounded-continuous representative has norm controlled by the source H¹ norm. -/
theorem schwartz_BCF_le_HOne (q : 𝓢(ℝ, ℝ)) :
    ‖q.toBoundedContinuousFunction‖ ≤ ‖schwartzToHOne q‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (schwartz_pointwise_le_HOne q)

end KdV
