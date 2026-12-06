import KdVLean.NegativeSobolevSpectralTransport
import KdVLean.NegativeSobolevMultiplier

/-!
S3-05, direct integration route. Product integrability is proved before Fubini,
using a power-tail times the squared Schwartz Fourier transform as a majorant.
No bound on an evolved family is used in this profile-wise finiteness argument.
-/

noncomputable section

open MeasureTheory Set Filter

namespace KdV

def negativeSobolevProduct (s : ℝ) (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) : ℝ :=
  negativeSobolevKernel s p.2 p.1 *
    ‖angularFourierSchwartz (schwartzComplexify q) p.2‖ ^ 2

def integratedSpectralEnergy (s K : ℝ) (q : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ κ : ℝ in Ioi K, κ ^ (1 + 2 * s) * spectralEnergy κ q

def negativeSobolevTransportConstant (s : ℝ) : ℝ :=
  2 * negativeSobolevUpper s / negativeSobolevLower s

theorem measurable_negativeSobolevProduct (s : ℝ) (q : SchwartzMap ℝ ℝ) :
    Measurable (negativeSobolevProduct s q) := by
  unfold negativeSobolevProduct negativeSobolevKernel
  fun_prop

theorem integrable_fourier_norm_sq (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) := by
  simpa only [Real.rpow_zero, one_mul] using
    integrable_sobolev_norm_integrand 0 (schwartzComplexify q)

/-- Absolute product integrability precedes every exchange of integration. -/
theorem integrable_negativeSobolevProduct (s K : ℝ) (hs : s < 0) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (negativeSobolevProduct s q) ((volume.restrict (Ioi K)).prod volume) :=
  (((integrableOn_Ioi_rpow_of_lt (show 2 * s - 1 < -1 by linarith) hK).div_const 4).mul_prod
    (integrable_fourier_norm_sq q)).mono_nonneg
    (measurable_negativeSobolevProduct s q).aestronglyMeasurable
    (((Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Ioi)).mono
      (fun p hp => mul_nonneg (negativeSobolevKernel_nonneg s p.2 p.1 (hK.trans hp).le)
        (sq_nonneg _)))
    (((Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Ioi)).mono
      (fun p hp => mul_le_mul_of_nonneg_right
        (negativeSobolevKernel_le_power s p.2 p.1 (hK.trans hp)) (sq_nonneg _)))

theorem integral_negativeSobolevProduct_frequency (s κ : ℝ) (q : SchwartzMap ℝ ℝ) :
    (∫ ξ : ℝ, negativeSobolevProduct s q (κ, ξ)) =
      κ ^ (1 + 2 * s) * spectralEnergy κ q := by
  simp only [negativeSobolevProduct, negativeSobolevKernel, spectralEnergy,
    div_mul_eq_mul_div, mul_div_assoc, integral_const_mul]

theorem integral_negativeSobolevProduct_parameter (s K ξ : ℝ) (q : SchwartzMap ℝ ℝ) :
    (∫ κ : ℝ in Ioi K, negativeSobolevProduct s q (κ, ξ)) =
      negativeSobolevMultiplier s K ξ *
        ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  simp only [negativeSobolevProduct, integral_mul_const, negativeSobolevMultiplier]

theorem integrable_integratedSpectralEnergy (s K : ℝ) (hs : s < 0) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) :
    IntegrableOn (fun κ : ℝ => κ ^ (1 + 2 * s) * spectralEnergy κ q) (Ioi K) := by
  simpa only [IntegrableOn, integral_negativeSobolevProduct_frequency] using
    (integrable_negativeSobolevProduct s K hs hK q).integral_prod_left

theorem integrable_negativeSobolevMultiplier_density (s K : ℝ) (hs : s < 0) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => negativeSobolevMultiplier s K ξ *
      ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) := by
  simpa only [integral_negativeSobolevProduct_parameter] using
    (integrable_negativeSobolevProduct s K hs hK q).integral_prod_right

/-- Fubini identifies the finite spectral integral with the multiplier integral. -/
theorem integratedSpectralEnergy_eq_multiplier (s K : ℝ) (hs : s < 0) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) :
    integratedSpectralEnergy s K q = ∫ ξ : ℝ, negativeSobolevMultiplier s K ξ *
      ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  simpa only [integratedSpectralEnergy, integral_negativeSobolevProduct_frequency,
    integral_negativeSobolevProduct_parameter] using
    integral_integral_swap (f := fun κ ξ : ℝ => negativeSobolevProduct s q (κ, ξ))
      (integrable_negativeSobolevProduct s K hs hK q)

theorem integratedSpectralEnergy_lower (s K : ℝ) (hs : s < 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) :
    negativeSobolevLower s * shiftedSobolevIntegral s K q ≤ integratedSpectralEnergy s K q := by
  rw [integratedSpectralEnergy_eq_multiplier s K hs (zero_lt_one.trans_le hK),
    shiftedSobolevIntegral, ← integral_const_mul]
  exact integral_mono
    ((integrable_shiftedSobolevDensity s K hs.le hK q).const_mul _)
    (integrable_negativeSobolevMultiplier_density s K hs (zero_lt_one.trans_le hK) q)
    (fun ξ => by
      simpa only [shiftedSobolevDensity, mul_assoc] using
        mul_le_mul_of_nonneg_right
          (negativeSobolevMultiplier_lower s K ξ hs (zero_lt_one.trans_le hK))
          (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖))

theorem integratedSpectralEnergy_upper (s K : ℝ) (hs : -1 < s) (hs0 : s < 0) (hK : 1 ≤ K)
    (q : SchwartzMap ℝ ℝ) :
    integratedSpectralEnergy s K q ≤ negativeSobolevUpper s * shiftedSobolevIntegral s K q := by
  rw [integratedSpectralEnergy_eq_multiplier s K hs0 (zero_lt_one.trans_le hK),
    shiftedSobolevIntegral, ← integral_const_mul]
  exact integral_mono
    (integrable_negativeSobolevMultiplier_density s K hs0 (zero_lt_one.trans_le hK) q)
    ((integrable_shiftedSobolevDensity s K hs0.le hK q).const_mul _)
    (fun ξ => by
      simpa only [shiftedSobolevDensity, mul_assoc] using
        mul_le_mul_of_nonneg_right
          (negativeSobolevMultiplier_upper s K ξ hs hs0 (zero_lt_one.trans_le hK))
          (sq_nonneg ‖angularFourierSchwartz (schwartzComplexify q) ξ‖))

theorem negativeSobolevTransportConstant_pos (s : ℝ) (hs : -1 < s) (hs0 : s < 0) :
    0 < negativeSobolevTransportConstant s :=
  div_pos (mul_pos (by norm_num) (negativeSobolevUpper_pos s hs hs0))
    (negativeSobolevLower_pos s hs0)

/-- A pointwise spectral comparison may be integrated because both sides are finite. -/
theorem integratedSpectralEnergy_le_two (s K : ℝ) (hs : s < 0) (hK : 0 < K)
    (p q : SchwartzMap ℝ ℝ)
    (h : ∀ κ ∈ Ioi K, spectralEnergy κ p ≤ 2 * spectralEnergy κ q) :
    integratedSpectralEnergy s K p ≤ 2 * integratedSpectralEnergy s K q :=
  (integral_mono_ae (integrable_integratedSpectralEnergy s K hs hK p)
    ((integrable_integratedSpectralEnergy s K hs hK q).const_mul 2)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun κ hκ => by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (h κ hκ)
        (Real.rpow_nonneg (hK.trans hκ).le (1 + 2 * s))))).trans_eq
    (integral_const_mul 2 _)

theorem shiftedSobolevIntegral_le_of_spectralEnergy (s K : ℝ)
    (hs : -1 < s) (hs0 : s < 0) (hK : 1 ≤ K) (p q : SchwartzMap ℝ ℝ)
    (h : ∀ κ ∈ Ioi K, spectralEnergy κ p ≤ 2 * spectralEnergy κ q) :
    shiftedSobolevIntegral s K p ≤
      negativeSobolevTransportConstant s * shiftedSobolevIntegral s K q :=
  calc
    shiftedSobolevIntegral s K p ≤
        (2 * (negativeSobolevUpper s * shiftedSobolevIntegral s K q)) /
          negativeSobolevLower s :=
      (le_div_iff₀' (negativeSobolevLower_pos s hs0)).mpr
        ((integratedSpectralEnergy_lower s K hs0 hK p).trans
          ((integratedSpectralEnergy_le_two s K hs0 (zero_lt_one.trans_le hK) p q h).trans
            (mul_le_mul_of_nonneg_left (integratedSpectralEnergy_upper s K hs hs0 hK q)
              (by norm_num))))
    _ = negativeSobolevTransportConstant s * shiftedSobolevIntegral s K q := by
      simp only [negativeSobolevTransportConstant, div_mul_eq_mul_div, mul_assoc]

/-- Direct S3-05: one initial threshold gives shifted transport at every real time. -/
theorem sobolev_family_shifted_transport (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M K : ℝ) (hlarge : initialKappa M ≤ K)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ,
      shiftedSobolevIntegral s K (q q₀ t) ≤
        negativeSobolevTransportConstant s * shiftedSobolevIntegral s K q₀ :=
  fun q₀ hq₀ t => shiftedSobolevIntegral_le_of_spectralEnergy s K hs hs0
    ((one_le_initialKappa M).trans hlarge) _ _
    (fun κ hκ => sobolev_family_spectralEnergy_le s hs.le Q M κ
      (hlarge.trans hκ.le) q hsol hinit hbound q₀ hq₀ t)

theorem integratedSpectralEnergy_nonneg (s K : ℝ) (hK : 0 < K)
    (q : SchwartzMap ℝ ℝ) : 0 ≤ integratedSpectralEnergy s K q :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun κ hκ =>
    mul_nonneg (Real.rpow_nonneg (hK.trans hκ).le _) (spectralEnergy_nonneg κ q)))

theorem integratedSpectralEnergy_eq_Ici (s K : ℝ) (q : SchwartzMap ℝ ℝ) :
    integratedSpectralEnergy s K q =
      ∫ κ : ℝ in Ici K, κ ^ (1 + 2 * s) * spectralEnergy κ q :=
  integral_Ici_eq_integral_Ioi.symm

end KdV
