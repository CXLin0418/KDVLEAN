import KdVLean.NegativeSobolevOrbitEquicontinuity

/-! Independent Stage 4 freeze. Definitions only. No instance of a target proposition is supplied. -/
noncomputable section

open KdV MeasureTheory Set
open scoped BigOperators

namespace KdV.Stage4

abbrev Profile := SchwartzMap ℝ ℝ
abbrev Family := Profile → ℝ → Profile

def norm4 (s : ℝ) (q : Profile) : ℝ := Real.sqrt (shiftedSobolevIntegral s 2 q)

def tail4 (s R : ℝ) (q : Profile) : ℝ :=
  ∫ ξ : ℝ in {ξ | R < |ξ|}, shiftedSobolevDensity s 2 q ξ

def smallTails (s : ℝ) (S : Set Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧ ∀ K : ℝ, R ≤ K → ∀ u ∈ S, tail4 s K u < ε

def smallTranslations (s : ℝ) (S : Set Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ h : ℝ, |h| < δ →
    norm4 s (schwartzTranslate h u - u) < ε

def Q (m : ℕ) (q : Profile) : ℝ := ∫ x : ℝ, (iteratedDeriv m (q : ℝ → ℝ) x) ^ 2

def I (n : ℕ) (κ : ℝ) (q : Profile) : ℝ :=
  ∫ ξ : ℝ, ξ ^ (2*n) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
    (ξ ^ 2 + 4 * κ ^ 2)

def N (κ : ℝ) (hκ : 0 < κ) (q : Profile) : ℝ :=
  ∑' k : ℕ, alphaTerm κ hκ (k+1) (schwartzToHMinusOne q)

def vertex {d : ℕ} (y : Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => if hj : j < d then y ⟨j, hj⟩ else 0

def L {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), |vertex y j - vertex y (j+1)|

def F {d : ℕ} (y : Fin d → ℝ) (q : Profile) (h : ℝ) : ℝ :=
  ∫ x : ℝ, q x * ∏ j, q (x + h * y j)

def C (ℓ r : ℕ) (q : Profile) : ℝ :=
  (∫ y : Fin (ℓ-1) → ℝ, Real.exp (-L y) * iteratedDeriv (2*r) (F y q) 0) /
    ((2:ℝ)^ℓ * (Nat.factorial (2*r) : ℝ))

def P (m : ℕ) (q : Profile) : ℝ :=
  (2:ℝ)^(2*m+3) * ∑ ℓ ∈ Finset.Icc 3 (m+2), (-1:ℝ)^(m+ℓ) / (ℓ:ℝ) * C ℓ (m+2-ℓ) q

def H (m : ℕ) (q : Profile) : ℝ := Q m q + P m q

def mathcalN (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (q : Profile) : ℝ :=
  N κ hκ q - ∑ j ∈ Finset.Ico 1 n,
    (-1:ℝ)^j * P j q / ((2:ℝ)^(2*j+3) * κ^(2*j+3))

def shiftConstant (d ℓ : ℕ) : ℝ := (2:ℝ)^((2:ℤ) - (ℓ:ℤ)) * ((ℓ-1:ℕ):ℝ)^d

def moment (ℓ k : ℕ) : ℝ :=
  ∫ y : Fin (ℓ-1) → ℝ, Real.exp (-L y) * (∑ j, |y j|)^k

def E (n : ℕ) (B : ℝ) : ℝ :=
  (∑ ℓ ∈ Finset.Icc 3 (n+1),
    let k := 2*(n+2-ℓ)
    shiftConstant (n-1) ℓ * moment ℓ k * B^ℓ /
      ((ℓ:ℝ) * (2:ℝ)^ℓ * (Nat.factorial k : ℝ))) +
    3 * B^(n+2) / ((2:ℝ)^(n+3) * ((n:ℝ)+2))

def kappaStar (B₀ : ℝ) : ℝ := max 1 ((3*B₀/2)^(2/3:ℝ))

end KdV.Stage4

