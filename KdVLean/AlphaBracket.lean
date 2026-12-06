import KdVLean.AlphaPartialSumLimit
import KdVLean.BracketEndpointDecay
import KdVLean.PoissonKdV

/-!
# Vanishing of the actual alpha differential on the KdV vector field

The two independently proved limits of the same finite partial sums agree.
The Poisson bracket uses the proved Hamiltonian gradient and real differential.
-/

noncomputable section

open scoped SchwartzMap

namespace KdV

/-- C04: the differential of the actual trace-series alpha annihilates the KdV velocity. -/


/- 
Translation: Let κ be a real number, with hκ proving that κ > 0,
and let q be a real-valued Schwartz function on ℝ.

The map schwartzToHMinusOne regards a Schwartz function as an element of H^{-1}(ℝ). The hypothesis hq states that the image schwartzToHMinusOne q belongs to alphaDomain κ hκ, the admissible
set for alpha at the fixed parameter κ.

The conclusion says that the real Fréchet derivative of
alpha(κ, ·) at q, applied to the KdV direction -q''' + 6*q*q',
is zero. Both q and the KdV direction are viewed as elements
of H^{-1}(ℝ) using schwartzToHMinusOne.

The proof uses two previously established limits of the same
approximating sequence B_N. The lemma tendsto_B_fderiv_kdv
shows that B_N converges to the derivative appearing in the
conclusion, while tendsto_B_zero shows that B_N converges to zero.

Since a convergent real sequence has a unique limit, this
derivative must equal zero.
-/
theorem alpha_fderiv_kdv_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q)
      (schwartzToHMinusOne (schwartzKdVVelocity q)) = 0 := by
  exact tendsto_nhds_unique (tendsto_B_fderiv_kdv κ hκ q hq) (tendsto_B_zero κ hκ q hq)

/-- C04: the Poisson bracket of the actual trace-series alpha with the KdV Hamiltonian is zero. -/
theorem alpha_poisson_kdv_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (hq : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    poissonKdV schwartzToHMinusOne (alpha κ hκ) q = 0 := by
  rw [poisson_kdv_eq_differential (alpha_hasFDerivAt κ hκ (schwartzToHMinusOne q) hq),
    ← alpha_fderiv κ hκ (schwartzToHMinusOne q) hq]
  exact alpha_fderiv_kdv_eq_zero κ hκ q hq

end KdV
