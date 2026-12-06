import KdVLean.NegativeSobolevTransport
import KdVLean.HMinusOneOrbitBounds

/-! S3-06: an explicit uniform Sobolev bound from direct shifted transport. -/

noncomputable section

open Set

namespace KdV

def sobolevOrbitBound (s M : ℝ) : ℝ :=
  Real.sqrt (negativeSobolevTransportConstant s) * initialKappa M ^ (-s) * M

theorem sobolevOrbitBound_nonneg (s M : ℝ) (hM : 0 ≤ M) : 0 ≤ sobolevOrbitBound s M :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (initialKappa_pos M).le _)) hM

/-- The guide's exact squared bound, uniform over the initial family and all real times. -/
theorem sobolev_family_norm_sq_le (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ^ 2 ≤
      negativeSobolevTransportConstant s * initialKappa M ^ (-2 * s) * M ^ 2 :=
  fun q₀ hq₀ t => calc
    ‖schwartzToSobolevReal s (q q₀ t)‖ ^ 2 ≤
        initialKappa M ^ (-2 * s) * shiftedSobolevIntegral s (initialKappa M) (q q₀ t) :=
      norm_sobolev_sq_le_shifted s _ hs0.le (one_le_initialKappa M) _
    _ ≤ initialKappa M ^ (-2 * s) * (negativeSobolevTransportConstant s * M ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((sobolev_family_shifted_transport s hs hs0 Q M (initialKappa M) le_rfl
          q hsol hinit hbound q₀ hq₀ t).trans
          (mul_le_mul_of_nonneg_left
            ((shiftedSobolevIntegral_le_norm_sq s _ hs0.le (one_le_initialKappa M) q₀).trans
              (pow_le_pow_left₀ (norm_nonneg _) (hbound q₀ hq₀) 2))
            (negativeSobolevTransportConstant_pos s hs hs0).le))
        (Real.rpow_nonneg (initialKappa_pos M).le _)
    _ = negativeSobolevTransportConstant s * initialKappa M ^ (-2 * s) * M ^ 2 := by ring

theorem sobolevOrbitBound_sq (s M : ℝ) (hs : -1 < s) (hs0 : s < 0) :
    sobolevOrbitBound s M ^ 2 =
      negativeSobolevTransportConstant s * initialKappa M ^ (-2 * s) * M ^ 2 := by
  simp only [sobolevOrbitBound, mul_pow,
    Real.sq_sqrt (negativeSobolevTransportConstant_pos s hs hs0).le,
    ← Real.rpow_mul_natCast (initialKappa_pos M).le (-s) 2, Nat.cast_ofNat,
    show -s * (2 : ℝ) = -2 * s by ring]

/-- Taking square roots does not divide by the initial radius, so zero is included. -/
theorem sobolev_family_norm_le (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ q₀ ∈ Q, ∀ t : ℝ, ‖schwartzToSobolevReal s (q q₀ t)‖ ≤ sobolevOrbitBound s M :=
  fun q₀ hq₀ t => (sq_le_sq₀ (norm_nonneg _) (sobolevOrbitBound_nonneg s M hM)).mp
    ((sobolev_family_norm_sq_le s hs hs0 Q M q hsol hinit hbound q₀ hq₀ t).trans_eq
      (sobolevOrbitBound_sq s M hs hs0).symm)

theorem sobolev_schwartzOrbit_norm_le (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    ∀ p ∈ schwartzOrbit Q q, ‖schwartzToSobolevReal s p‖ ≤ sobolevOrbitBound s M :=
  fun _ ⟨q₀, hq₀, t, hp⟩ => hp ▸ sobolev_family_norm_le s hs hs0 Q M hM
    q hsol hinit hbound q₀ hq₀ t

/-- S3-06: boundedness in the actual real Sobolev space. -/
theorem sobolev_isBounded_schwartzOrbit (s : ℝ) (hs : -1 < s) (hs0 : s < 0)
    (Q : Set (SchwartzMap ℝ ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (q : SchwartzMap ℝ ℝ → ℝ → SchwartzMap ℝ ℝ)
    (hsol : ∀ q₀ ∈ Q, IsSchwartzSolution univ (q q₀))
    (hinit : ∀ q₀ ∈ Q, q q₀ 0 = q₀)
    (hbound : ∀ q₀ ∈ Q, ‖schwartzToSobolevReal s q₀‖ ≤ M) :
    Bornology.IsBounded (schwartzToSobolevReal s '' schwartzOrbit Q q) :=
  isBounded_iff_forall_norm_le.mpr ⟨sobolevOrbitBound s M,
    fun _ ⟨p, hp, hpEq⟩ => hpEq ▸ sobolev_schwartzOrbit_norm_le s hs hs0 Q M hM
      q hsol hinit hbound p hp⟩

end KdV
