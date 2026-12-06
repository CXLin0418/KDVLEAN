import KdVLean.HOneEmbedding
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mass and the KdV Hamiltonian on real H¹

The functionals use the physical profile and weak derivative of the existing
source-normalized H¹ completion. The cubic term uses the proved H¹-to-L∞ bound.
Spatial second derivatives enter only in the Schwartz variational formula.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap ENNReal

namespace KdV

/-- Pointwise multiplication of two H¹ profiles, as a continuous bilinear L²-valued map. -/
def hOneMulL2 : HOne →L[ℝ] HOne →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2).bilinearComp
    hOneToLInfinity hOneToL2

/-- The bilinear product is the actual pointwise product almost everywhere. -/
theorem hOneMulL2_ae_eq (q h : HOne) :
    (hOneMulL2 q h : ℝ → ℝ) =ᵐ[volume] fun x => hOneToL2 q x * hOneToL2 h x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (r := 2) (hOneToLInfinity q) (hOneToL2 h), hOneToLInfinity_ae_eq_L2 q] with x hp hq
  simpa [hOneMulL2, hq] using hp

/-- Commutativity holds for the actual H¹ product. -/
theorem hOneMulL2_comm (q h : HOne) : hOneMulL2 q h = hOneMulL2 h q := by
  apply Lp.ext
  filter_upwards [hOneMulL2_ae_eq q h, hOneMulL2_ae_eq h q] with x hqh hhq
  rw [hqh, hhq, mul_comm]

/-- On Schwartz profiles the completed product is the original Schwartz product. -/
@[simp]
theorem hOneMulL2_schwartz (q h : 𝓢(ℝ, ℝ)) :
    hOneMulL2 (schwartzToHOne q) (schwartzToHOne h) =
      (schwartz_mul q h).toLp 2 (volume : Measure ℝ) := by
  apply Lp.ext
  filter_upwards [hOneMulL2_ae_eq (schwartzToHOne q) (schwartzToHOne h),
    q.coeFn_toLp 2 volume, h.coeFn_toLp 2 volume,
    (schwartz_mul q h).coeFn_toLp 2 volume] with x hp hq hh hmul
  simpa [hq, hh, hmul] using hp

/-- The real L² inner product is the product integral. -/
theorem real_L2_inner_eq_integral (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ f g = ∫ x : ℝ, f x * g x := by
  simp [L2.inner_def, mul_comm]

/-- The cubic pairing agrees with the absolutely integrable product of physical profiles. -/
theorem hOneMulL2_inner_eq_integral (q h k : HOne) :
    inner ℝ (hOneMulL2 q h) (hOneToL2 k) =
      ∫ x : ℝ, hOneToL2 q x * hOneToL2 h x * hOneToL2 k x := by
  rw [real_L2_inner_eq_integral]
  exact integral_congr_ae ((hOneMulL2_ae_eq q h).mul (EventuallyEq.rfl))

/-- Products of three H¹ physical profiles are integrable. -/
theorem hOne_triple_integrable (q h k : HOne) :
    Integrable (fun x : ℝ => hOneToL2 q x * hOneToL2 h x * hOneToL2 k x) volume := by
  exact ((Lp.memLp (hOneMulL2 q h)).integrable_mul (Lp.memLp (hOneToL2 k))).congr
    ((hOneMulL2_ae_eq q h).mul EventuallyEq.rfl)

/-- Symmetry of the integrable cubic pairing in its last two arguments. -/
theorem hOneMulL2_inner_swap (q h k : HOne) :
    inner ℝ (hOneMulL2 q h) (hOneToL2 k) =
      inner ℝ (hOneMulL2 q k) (hOneToL2 h) := by
  rw [hOneMulL2_inner_eq_integral, hOneMulL2_inner_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_right_comm _ _ _)

/-- The mass of the physical H¹ profile. -/
def mass (q : HOne) : ℝ := (1 / 2 : ℝ) * inner ℝ (hOneToL2 q) (hOneToL2 q)

/-- The mass differential, a continuous real linear functional. -/
def massDifferential (q : HOne) : HOne →L[ℝ] ℝ :=
  (innerSL ℝ (hOneToL2 q)).comp hOneToL2

/-- The completed mass is the source's actual square integral. -/
theorem mass_eq_integral (q : HOne) :
    mass q = (1 / 2 : ℝ) * ∫ x : ℝ, (hOneToL2 q x) ^ 2 := by
  rw [mass, real_L2_inner_eq_integral]
  simp [pow_two]

/-- The mass has the genuine real Fréchet derivative represented by the physical profile. -/
theorem mass_hasFDerivAt (q : HOne) : HasFDerivAt mass (massDifferential q) q := by
  convert (hOneToL2.hasFDerivAt.inner ℝ hOneToL2.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
  · rfl
  · ext h
    change inner ℝ (hOneToL2 q) (hOneToL2 h) =
      (1 / 2 : ℝ) * (inner ℝ (hOneToL2 q) (hOneToL2 h) +
        inner ℝ (hOneToL2 h) (hOneToL2 q))
    linarith [real_inner_comm (hOneToL2 q) (hOneToL2 h)]

/-- The actual mass is C¹ on the real H¹ Banach space. -/
theorem mass_contDiff : ContDiff ℝ 1 mass := by
  exact (contDiff_const (c := (1 / 2 : ℝ))).mul
    (hOneToL2.contDiff.inner ℝ hOneToL2.contDiff)

/-- The mass differential pairs the actual physical profiles. -/
theorem massDifferential_eq_integral (q h : HOne) :
    massDifferential q h = ∫ x : ℝ, hOneToL2 q x * hOneToL2 h x := by
  exact real_L2_inner_eq_integral _ _

/-- The mass agrees exactly with the source definition on Schwartz profiles. -/
theorem mass_schwartz (q : 𝓢(ℝ, ℝ)) :
    mass (schwartzToHOne q) = (1 / 2 : ℝ) * ∫ x : ℝ, q x ^ 2 := by
  rw [mass, hOneToL2_schwartz, schwartz_real_inner_toL2]
  simp [pow_two]

/-- The source mass variation is the actual Fréchet derivative on Schwartz directions. -/
theorem mass_fderiv_schwartz (q h : 𝓢(ℝ, ℝ)) :
    fderiv ℝ mass (schwartzToHOne q) (schwartzToHOne h) = ∫ x : ℝ, q x * h x := by
  rw [(mass_hasFDerivAt (schwartzToHOne q)).fderiv]
  simpa [massDifferential] using schwartz_real_inner_toL2 q h

/-- The quadratic physical product has its continuous bilinear derivative. -/
theorem hOneMulL2_self_hasFDerivAt (q : HOne) :
    HasFDerivAt (fun p : HOne => hOneMulL2 p p) ((2 : ℝ) • hOneMulL2 q) q := by
  convert hOneMulL2.hasFDerivAt_of_bilinear (hasFDerivAt_id q) (hasFDerivAt_id q) using 1
  · rfl
  · ext1 h
    change (2 : ℝ) • hOneMulL2 q h = hOneMulL2 q h + hOneMulL2 h q
    rw [hOneMulL2_comm h q, two_smul ℝ]

/-- The quadratic physical product is C¹. -/
theorem hOneMulL2_self_contDiff : ContDiff ℝ 1 (fun q : HOne => hOneMulL2 q q) := by
  exact hOneMulL2.contDiff.clm_apply contDiff_id

/-- The KdV Hamiltonian, using the physical first weak derivative and cubic term. -/
def hamiltonian (q : HOne) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (hOneDerivToL2 q) (hOneDerivToL2 q) +
    inner ℝ (hOneMulL2 q q) (hOneToL2 q)

/-- The Hamiltonian differential uses only first weak derivatives on H¹. -/
def hamiltonianDifferential (q : HOne) : HOne →L[ℝ] ℝ :=
  (innerSL ℝ (hOneDerivToL2 q)).comp hOneDerivToL2 +
    (3 : ℝ) • (innerSL ℝ (hOneMulL2 q q)).comp hOneToL2

/-- The KdV Hamiltonian has a genuine real Fréchet derivative on all of H¹. -/
theorem hamiltonian_hasFDerivAt (q : HOne) :
    HasFDerivAt hamiltonian (hamiltonianDifferential q) q := by
  convert ((hOneDerivToL2.hasFDerivAt.inner ℝ hOneDerivToL2.hasFDerivAt).const_mul
    (1 / 2 : ℝ)).add ((hOneMulL2_self_hasFDerivAt q).inner ℝ hOneToL2.hasFDerivAt) using 1
  · rfl
  · ext h
    change inner ℝ (hOneDerivToL2 q) (hOneDerivToL2 h) +
        3 * inner ℝ (hOneMulL2 q q) (hOneToL2 h) =
      (1 / 2 : ℝ) * (inner ℝ (hOneDerivToL2 q) (hOneDerivToL2 h) +
        inner ℝ (hOneDerivToL2 h) (hOneDerivToL2 q)) +
      (inner ℝ (hOneMulL2 q q) (hOneToL2 h) +
        inner ℝ ((2 : ℝ) • hOneMulL2 q h) (hOneToL2 q))
    rw [real_inner_smul_left, hOneMulL2_inner_swap q h q]
    linarith [real_inner_comm (hOneDerivToL2 q) (hOneDerivToL2 h)]

/-- The actual KdV Hamiltonian is C¹ on the real H¹ Banach space. -/
theorem hamiltonian_contDiff : ContDiff ℝ 1 hamiltonian := by
  exact ((contDiff_const (c := (1 / 2 : ℝ))).mul
    (hOneDerivToL2.contDiff.inner ℝ hOneDerivToL2.contDiff)).add
    (hOneMulL2_self_contDiff.inner ℝ hOneToL2.contDiff)

/-- The physical cubic term is integrable for every H¹ profile. -/
theorem hOne_cubic_integrable (q : HOne) :
    Integrable (fun x : ℝ => (hOneToL2 q x) ^ 3) volume := by
  simpa [pow_succ, pow_two] using hOne_triple_integrable q q q

/-- The Hamiltonian density is integrable on the full real H¹ space. -/
theorem hamiltonian_integrable (q : HOne) :
    Integrable (fun x : ℝ => (1 / 2 : ℝ) * (hOneDerivToL2 q x) ^ 2 +
      (hOneToL2 q x) ^ 3) volume := by
  exact ((Lp.memLp (hOneDerivToL2 q)).integrable_sq.const_mul (1 / 2 : ℝ)).add
    (hOne_cubic_integrable q)

/-- The constructed Hamiltonian is exactly the source energy integral. -/
theorem hamiltonian_eq_integral (q : HOne) :
    hamiltonian q = ∫ x : ℝ, (1 / 2 : ℝ) * (hOneDerivToL2 q x) ^ 2 +
      (hOneToL2 q x) ^ 3 := by
  rw [hamiltonian, real_L2_inner_eq_integral, hOneMulL2_inner_eq_integral]
  rw [integral_add ((Lp.memLp (hOneDerivToL2 q)).integrable_sq.const_mul (1 / 2 : ℝ))
    (hOne_cubic_integrable q), integral_const_mul]
  simp [pow_succ]

/-- The Hamiltonian agrees with the source's explicit spatial-derivative formula. -/
theorem hamiltonian_schwartz (q : 𝓢(ℝ, ℝ)) :
    hamiltonian (schwartzToHOne q) =
      ∫ x : ℝ, (1 / 2 : ℝ) * (deriv (q : ℝ → ℝ) x) ^ 2 + q x ^ 3 := by
  rw [hamiltonian_eq_integral]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume, (schwartz_deriv q).coeFn_toLp 2 volume] with x hq hd
  simp [hq, hd]

/-- The Hamiltonian differential density is integrable for every H¹ direction. -/
theorem hamiltonianDifferential_integrable (q h : HOne) :
    Integrable (fun x : ℝ => hOneDerivToL2 q x * hOneDerivToL2 h x +
      3 * (hOneToL2 q x) ^ 2 * hOneToL2 h x) volume := by
  simpa [Pi.add_def, Pi.mul_def, pow_two, mul_assoc] using
    ((Lp.memLp (hOneDerivToL2 q)).integrable_mul (Lp.memLp (hOneDerivToL2 h))).add
      ((hOne_triple_integrable q q h).const_mul (3 : ℝ))

/-- The Hamiltonian differential has the source's first-derivative integral form on H¹. -/
theorem hamiltonianDifferential_eq_integral (q h : HOne) :
    hamiltonianDifferential q h = ∫ x : ℝ,
      hOneDerivToL2 q x * hOneDerivToL2 h x + 3 * (hOneToL2 q x) ^ 2 * hOneToL2 h x := by
  change inner ℝ (hOneDerivToL2 q) (hOneDerivToL2 h) +
    3 * inner ℝ (hOneMulL2 q q) (hOneToL2 h) = _
  rw [real_L2_inner_eq_integral, hOneMulL2_inner_eq_integral, ← integral_const_mul]
  rw [← integral_add (f := fun x : ℝ => hOneDerivToL2 q x * hOneDerivToL2 h x)
    (g := fun x : ℝ => 3 * (hOneToL2 q x * hOneToL2 q x * hOneToL2 h x))
    ((Lp.memLp (hOneDerivToL2 q)).integrable_mul (Lp.memLp (hOneDerivToL2 h)))
    ((hOne_triple_integrable q q h).const_mul (3 : ℝ))]
  simp [pow_two, mul_assoc]

/-- The variational representative of the Hamiltonian at a real Schwartz profile. -/
def hamiltonianGradient (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  -schwartz_deriv (schwartz_deriv q) + (3 : ℝ) • schwartz_mul q q

/-- The source's explicit Schwartz variational representative. -/
@[simp]
theorem hamiltonianGradient_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    hamiltonianGradient q x = -deriv (deriv (q : ℝ → ℝ)) x + 3 * q x ^ 2 := by
  change -deriv (deriv (q : ℝ → ℝ)) x + 3 * (q x * q x) = _
  rw [pow_two]

/-- The Schwartz Hamiltonian gradient represents the continuous differential. -/
theorem hamiltonianDifferential_schwartz (q h : 𝓢(ℝ, ℝ)) :
    hamiltonianDifferential (schwartzToHOne q) (schwartzToHOne h) =
      ∫ x : ℝ, hamiltonianGradient q x * h x := by
  rw [← schwartz_real_inner_toL2]
  change inner ℝ (hOneDerivToL2 (schwartzToHOne q)) (hOneDerivToL2 (schwartzToHOne h)) +
    3 * inner ℝ (hOneMulL2 (schwartzToHOne q) (schwartzToHOne q)) (hOneToL2 (schwartzToHOne h)) =
      inner ℝ ((SchwartzMap.toLpCLM ℝ (E := ℝ) ℝ 2 (volume : Measure ℝ))
        (-schwartz_deriv (schwartz_deriv q) + (3 : ℝ) • schwartz_mul q q))
        (h.toLp 2 (volume : Measure ℝ))
  rw [map_add, map_neg, map_smul, inner_add_left, inner_neg_left, real_inner_smul_left]
  simpa [real_inner_comm] using hOne_weak_derivative (schwartzToHOne h) (schwartz_deriv q)

/-- The explicit source variation is the actual Fréchet derivative on Schwartz directions. -/
theorem hamiltonian_fderiv_schwartz (q h : 𝓢(ℝ, ℝ)) :
    fderiv ℝ hamiltonian (schwartzToHOne q) (schwartzToHOne h) =
      ∫ x : ℝ, (-deriv (deriv (q : ℝ → ℝ)) x + 3 * q x ^ 2) * h x := by
  simpa [(hamiltonian_hasFDerivAt (schwartzToHOne q)).fderiv] using
    hamiltonianDifferential_schwartz q h

end KdV
