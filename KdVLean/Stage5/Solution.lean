import KdVLean.Stage5.Sobolev

/-! The supplied periodic KdV trajectory and the uniform conditions on a family of profiles. -/

noncomputable section

namespace KdV.Stage5

/-- At each real time the same smooth periodic velocity gives both Sobolev derivatives. -/
def IsPeriodicSolution (q : ℝ → Profile) : Prop :=
  ∀ t : ℝ, ∃ v : Profile,
    HasDerivAt (fun τ : ℝ => toSobolev (-1) (q τ)) (toSobolev (-1) v) t ∧
    HasDerivAt (fun τ : ℝ => toSobolev 1 (q τ)) (toSobolev 1 v) t ∧
    ∀ x : ℝ, v.pullback x = -((q t).spatialDeriv 3).pullback x +
      6 * (q t).pullback x * ((q t).spatialDeriv 1).pullback x

def orbit (Q : Set Profile) (q : Profile → ℝ → Profile) : Set Profile :=
  {v | ∃ u ∈ Q, ∃ t : ℝ, q u t = v}

/-- Squared standard Sobolev mass at frequencies strictly beyond the cutoff. -/
def standardTail (s R : ℝ) (q : Profile) : ℝ :=
  ∑' j : ℤ, if R < |frequency j| then (1 + frequency j ^ 2) ^ s * ‖q.coeff j‖ ^ 2 else 0

def UniformTailDecay (s : ℝ) (F : Set Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ u ∈ F, standardTail s r u < ε

def SpatialEquicontinuous (s : ℝ) (F : Set Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ →
    ‖toSobolev s (u.translate h) - toSobolev s u‖ < ε

end KdV.Stage5
