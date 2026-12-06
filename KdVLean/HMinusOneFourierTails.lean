import KdVLean.SchwartzTranslation
import KdVLean.FreeKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stage 2 S2-05: weighted Fourier tails and translation estimates

All profiles are real Schwartz functions embedded in the inherited H-minus-one
space. The density uses the unitary angular Fourier transform and the weight
`(1 + ξ²)⁻¹`. Frequency and translation integrals use Lebesgue measure.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KdV

/-- The nonnegative density of the squared H-minus-one norm. -/
def schwartzFourierDensity (q : SchwartzMap ℝ ℝ) (ξ : ℝ) : ℝ :=
  ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 / (1 + ξ ^ 2)

/-- The weighted Fourier mass strictly beyond a real frequency cutoff. -/
def fourierTail (N : ℝ) (q : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ ξ : ℝ in {ξ | N < |ξ|}, schwartzFourierDensity q ξ

/-- Squared Fourier multiplier of the spatial translation difference. -/
def translationPhaseSq (h ξ : ℝ) : ℝ :=
  ‖Complex.exp ((h * ξ : ℝ) * Complex.I) - 1‖ ^ 2

/-- Positivity of the actual Fourier density. -/
theorem schwartzFourierDensity_nonneg (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    0 ≤ schwartzFourierDensity q ξ :=
  div_nonneg (sq_nonneg _) (by positivity)

/-- The density is integrable before any restriction or splitting is used. -/
theorem integrable_schwartzFourierDensity (q : SchwartzMap ℝ ℝ) :
    Integrable (schwartzFourierDensity q) := by
  change Integrable (fun ξ : ℝ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
    (1 + ξ ^ 2))
  simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using
    integrable_sobolev_norm_integrand (-1) (schwartzComplexify q)

/-- The density integrates to the inherited squared norm with no change of normalization. -/
theorem norm_schwartzToHMinusOne_sq_eq_integral_density (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToHMinusOne q‖ ^ 2 = ∫ ξ : ℝ, schwartzFourierDensity q ξ := by
  simpa only [schwartzFourierDensity, Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using
    norm_schwartzToSobolevReal_sq (-1) q

/-- Continuity supplies all measurability requirements for the density. -/
theorem continuous_schwartzFourierDensity (q : SchwartzMap ℝ ℝ) :
    Continuous (schwartzFourierDensity q) :=
  ((angularFourierSchwartz (schwartzComplexify q)).continuous.norm.pow 2).div
    (continuous_const.add (continuous_id.pow 2)) (fun ξ => by positivity)

/-- The strict tail region is measurable for every real cutoff. -/
theorem measurableSet_fourierTail (N : ℝ) : MeasurableSet {ξ : ℝ | N < |ξ|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

/-- Every weighted tail is nonnegative. -/
theorem fourierTail_nonneg (N : ℝ) (q : SchwartzMap ℝ ℝ) : 0 ≤ fourierTail N q :=
  integral_nonneg (schwartzFourierDensity_nonneg q)

/-- A tail is bounded by the entire squared norm. -/
theorem fourierTail_le_norm_sq (N : ℝ) (q : SchwartzMap ℝ ℝ) :
    fourierTail N q ≤ ‖schwartzToHMinusOne q‖ ^ 2 :=
  (setIntegral_le_integral (integrable_schwartzFourierDensity q)
    (ae_of_all _ (schwartzFourierDensity_nonneg q))).trans_eq
    (norm_schwartzToHMinusOne_sq_eq_integral_density q).symm

/-- Increasing the cutoff decreases the tail. -/
theorem fourierTail_antitone (q : SchwartzMap ℝ ℝ) : Antitone (fun N => fourierTail N q) :=
  fun _ _ hNM => setIntegral_mono_set (integrable_schwartzFourierDensity q).integrableOn
    (ae_of_all _ (schwartzFourierDensity_nonneg q))
    (ae_of_all _ (fun _ hξ => hNM.trans_lt hξ))

/-- The phase multiplier is nonnegative. -/
theorem translationPhaseSq_nonneg (h ξ : ℝ) : 0 ≤ translationPhaseSq h ξ := sq_nonneg _

/-- Joint continuity of the multiplier supplies product measurability. -/
theorem continuous_translationPhaseSq :
    Continuous (fun p : ℝ × ℝ => translationPhaseSq p.1 p.2) := by
  unfold translationPhaseSq
  fun_prop

/-- The phase difference is uniformly bounded at every frequency and translation. -/
theorem translationPhaseSq_le_four (h ξ : ℝ) : translationPhaseSq h ξ ≤ 4 := by
  have hn : ‖Complex.exp ((h * ξ : ℝ) * Complex.I) - 1‖ ≤ 2 := by
    simpa only [Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two] using
      norm_sub_le (Complex.exp ((h * ξ : ℝ) * Complex.I)) 1
  simpa only [translationPhaseSq, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The phase estimate used in the low-frequency region. -/
theorem translationPhaseSq_le_mul_sq (h ξ : ℝ) : translationPhaseSq h ξ ≤ h ^ 2 * ξ ^ 2 := by
  have hn : ‖Complex.exp ((h * ξ : ℝ) * Complex.I) - 1‖ ≤ |h * ξ| := by
    simpa [mul_comm, Real.norm_eq_abs, -Complex.ofReal_mul] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := h * ξ))
  simpa only [translationPhaseSq, sq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The exact scalar identity used in exponential averaging. -/
theorem translationPhaseSq_eq_cos (h ξ : ℝ) :
    translationPhaseSq h ξ = 2 * (1 - Real.cos (h * ξ)) := by
  simpa [translationPhaseSq, Complex.exp_re] using Complex.norm_sub_one_sq_eq_of_norm_eq_one
    (Complex.norm_exp_ofReal_mul_I (h * ξ))

/-- Linearity and the inherited translation formula identify the difference multiplier. -/
theorem fourier_translate_sub (h : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    angularFourierSchwartz (schwartzComplexify (schwartzTranslate h q - q)) ξ =
      (Complex.exp ((h * ξ : ℝ) * Complex.I) - 1) *
        angularFourierSchwartz (schwartzComplexify q) ξ := by
  simp only [map_sub, sub_apply, fourier_translate, sub_mul, one_mul]

/-- The density of a translation difference is the phase multiplier times the original density. -/
theorem schwartzFourierDensity_translate_sub (h : ℝ) (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    schwartzFourierDensity (schwartzTranslate h q - q) ξ =
      translationPhaseSq h ξ * schwartzFourierDensity q ξ := by
  simp only [schwartzFourierDensity, fourier_translate_sub, norm_mul, mul_pow,
    translationPhaseSq, mul_div_assoc]

/-- All frequency integrals for a fixed translation are finite. -/
theorem integrable_translationPhaseSq_density (h : ℝ) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => translationPhaseSq h ξ * schwartzFourierDensity q ξ) :=
  (integrable_schwartzFourierDensity (schwartzTranslate h q - q)).congr
    (ae_of_all _ (schwartzFourierDensity_translate_sub h q))

/-- Formula (5.1): the genuine translation norm in Fourier variables. -/
theorem norm_translate_sub_sq_eq_integral (h : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 =
      ∫ ξ : ℝ, translationPhaseSq h ξ * schwartzFourierDensity q ξ := by
  simpa only [schwartzFourierDensity_translate_sub] using
    norm_schwartzToHMinusOne_sq_eq_integral_density (schwartzTranslate h q - q)

/-- A finite low/high-frequency comparison, reusable for translation and resolvent multipliers. -/
theorem integral_mul_density_le_split (q : SchwartzMap ℝ ℝ) (f : ℝ → ℝ)
    (N a b : ℝ) (ha : 0 ≤ a)
    (hf : Integrable (fun ξ : ℝ => f ξ * schwartzFourierDensity q ξ))
    (hlow : ∀ ξ : ℝ, |ξ| ≤ N → f ξ ≤ a)
    (hhigh : ∀ ξ : ℝ, N < |ξ| → f ξ ≤ b) :
    (∫ ξ : ℝ, f ξ * schwartzFourierDensity q ξ) ≤
      a * ‖schwartzToHMinusOne q‖ ^ 2 + b * fourierTail N q := by
  have hi := (integrable_schwartzFourierDensity q).indicator (measurableSet_fourierTail N)
  have hb : ∀ ξ : ℝ, f ξ * schwartzFourierDensity q ξ ≤
      a * schwartzFourierDensity q ξ +
        b * {ξ : ℝ | N < |ξ|}.indicator (schwartzFourierDensity q) ξ := fun ξ => by
    by_cases hξ : N < |ξ|
    · rw [indicator_of_mem (show ξ ∈ {ξ : ℝ | N < |ξ|} from hξ)]
      exact (mul_le_mul_of_nonneg_right (hhigh ξ hξ) (schwartzFourierDensity_nonneg q ξ)).trans
        (le_add_of_nonneg_left (mul_nonneg ha (schwartzFourierDensity_nonneg q ξ)))
    · rw [indicator_of_notMem (show ξ ∉ {ξ : ℝ | N < |ξ|} from hξ), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hlow ξ (not_lt.mp hξ)) (schwartzFourierDensity_nonneg q ξ)
  have hineq := integral_mono hf
    (((integrable_schwartzFourierDensity q).const_mul a).add (hi.const_mul b)) hb
  simpa only [Pi.add_apply, integral_add ((integrable_schwartzFourierDensity q).const_mul a) (hi.const_mul b),
    integral_const_mul, integral_indicator (measurableSet_fourierTail N),
    ← norm_schwartzToHMinusOne_sq_eq_integral_density, fourierTail] using hineq

/-- The low/high-frequency estimate for one real Schwartz profile. -/
theorem norm_translate_sub_sq_le (h N : ℝ) (hN : 0 ≤ N) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤
      h ^ 2 * N ^ 2 * ‖schwartzToHMinusOne q‖ ^ 2 + 4 * fourierTail N q := by
  rw [norm_translate_sub_sq_eq_integral]
  refine integral_mul_density_le_split q (translationPhaseSq h) N (h ^ 2 * N ^ 2) 4
    (by positivity) (integrable_translationPhaseSq_density h q) ?_
    (fun ξ _ => translationPhaseSq_le_four h ξ)
  intro ξ hξ
  exact (translationPhaseSq_le_mul_sq h ξ).trans (mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ξ) hN).mpr hξ) (sq_nonneg h))

/-- Formula (5.3), with the same bound B for every member of a bounded family. -/
theorem norm_translate_sub_sq_le_bound (h N B : ℝ) (hN : 0 ≤ N)
    (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToHMinusOne q‖ ≤ B) :
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤
      h ^ 2 * N ^ 2 * B ^ 2 + 4 * fourierTail N q :=
  (norm_translate_sub_sq_le h N hN q).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      (show 0 ≤ h ^ 2 * N ^ 2 by positivity)) le_rfl)

/-- The exponential probability weight, expressed using the inherited free kernel. -/
def translationWeight (N h : ℝ) : ℝ := N ^ 2 * freeKernel N h

/-- The averaging weight is integrable for a positive frequency scale. -/
theorem integrable_translationWeight (N : ℝ) (hN : 0 < N) :
    Integrable (translationWeight N) :=
  (integrable_freeKernel N hN).const_mul (N ^ 2)

/-- Continuity of the averaging weight, including its cusp at zero. -/
theorem continuous_translationWeight (N : ℝ) : Continuous (translationWeight N) :=
  (continuous_freeKernel N).const_mul (N ^ 2)

/-- The averaging weight is nonnegative at every translation. -/
theorem translationWeight_nonneg (N : ℝ) (hN : 0 < N) (h : ℝ) :
    0 ≤ translationWeight N h :=
  mul_nonneg (sq_nonneg N) (freeKernel_pos N hN h).le

/-- The inherited-kernel definition is exactly the guide's exponential density. -/
theorem translationWeight_eq (N : ℝ) (hN : 0 < N) (h : ℝ) :
    translationWeight N h = (N / 2) * Real.exp (-N * |h|) := by
  simp only [translationWeight, freeKernel]
  field_simp

/-- The averaging density is even. -/
theorem translationWeight_even (N : ℝ) : Function.Even (translationWeight N) :=
  fun h => congrArg (fun x : ℝ => N ^ 2 * x) (freeKernel_even N h)

/-- Absolute integrability permits taking the real part of the inherited Fourier identity. -/
theorem integrable_freeKernel_cos (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    Integrable (fun h : ℝ => freeKernel N h * Real.cos (h * ξ)) := by
  simpa [Complex.mul_re, Complex.exp_re, mul_comm] using
    (integrable_freeKernel_phase N hN ξ).re

/-- The real part of the exact free-kernel Fourier transform. -/
theorem integral_freeKernel_cos (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    (∫ h : ℝ, freeKernel N h * Real.cos (h * ξ)) = (N ^ 2 + ξ ^ 2)⁻¹ := by
  have hi := (integral_re (integrable_freeKernel_phase N hN ξ)).trans
    (congrArg Complex.re (integral_freeKernel_phase N hN ξ))
  simpa [Complex.mul_re, Complex.exp_re, mul_comm, add_comm,
    -Complex.ofReal_inv, -Complex.ofReal_add, -Complex.ofReal_pow] using hi

/-- The rescaled real Fourier integrand is integrable. -/
theorem integrable_translationWeight_cos (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    Integrable (fun h : ℝ => translationWeight N h * Real.cos (h * ξ)) := by
  simpa only [translationWeight, mul_assoc] using (integrable_freeKernel_cos N hN ξ).const_mul (N ^ 2)

/-- The cosine transform of the averaging weight. -/
theorem integral_translationWeight_cos (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    (∫ h : ℝ, translationWeight N h * Real.cos (h * ξ)) = N ^ 2 / (N ^ 2 + ξ ^ 2) := by
  simp only [translationWeight, mul_assoc, integral_const_mul,
    integral_freeKernel_cos N hN ξ, div_eq_mul_inv]

/-- Formula (5.4): the positive-scale averaging weight has total mass one. -/
theorem integral_translationWeight (N : ℝ) (hN : 0 < N) :
    (∫ h : ℝ, translationWeight N h) = 1 := by
  simpa [hN.ne'] using integral_translationWeight_cos N hN 0

/-- The averaged phase integral is absolutely integrable. -/
theorem integrable_translationWeight_phaseSq (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    Integrable (fun h : ℝ => translationWeight N h * translationPhaseSq h ξ) :=
  ((integrable_translationWeight N hN).mul_const 4).mono_nonneg
    ((continuous_translationWeight N).mul
      (continuous_translationPhaseSq.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (ae_of_all _ (fun h => mul_nonneg (translationWeight_nonneg N hN h)
      (translationPhaseSq_nonneg h ξ)))
    (ae_of_all _ (fun h => mul_le_mul_of_nonneg_left (translationPhaseSq_le_four h ξ)
      (translationWeight_nonneg N hN h)))

/-- Formula (5.6): exponential averaging detects high frequencies. -/
theorem integral_translationWeight_phaseSq (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    (∫ h : ℝ, translationWeight N h * translationPhaseSq h ξ) =
      2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2) := by
  have heq : (fun h : ℝ => translationWeight N h * translationPhaseSq h ξ) =
      (fun h : ℝ => 2 * translationWeight N h -
        2 * (translationWeight N h * Real.cos (h * ξ))) := funext fun h => by
    rw [translationPhaseSq_eq_cos]
    ring
  rw [heq, integral_sub ((integrable_translationWeight N hN).const_mul 2)
    ((integrable_translationWeight_cos N hN ξ).const_mul 2), integral_const_mul,
    integral_const_mul, integral_translationWeight N hN, integral_translationWeight_cos N hN ξ]
  field_simp
  ring

/-- The weight mass on a positive half-line. -/
theorem integral_translationWeight_Ioi (N : ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ h : ℝ in Ioi δ, translationWeight N h) = Real.exp (-N * δ) / 2 := by
  have heq : ∀ h ∈ Ioi δ, translationWeight N h = (N / 2) * Real.exp (-N * h) :=
    fun h hh => by rw [translationWeight_eq N hN, abs_of_nonneg (hδ.trans hh.le)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos hN) δ]
  field_simp

/-- Reflection gives the same mass on the negative half-line. -/
theorem integral_translationWeight_Iic_neg (N : ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ h : ℝ in Iic (-δ), translationWeight N h) = Real.exp (-N * δ) / 2 := by
  rw [← integral_comp_neg_Ioi δ (translationWeight N)]
  simpa only [translationWeight, freeKernel, abs_neg] using integral_translationWeight_Ioi N hN δ hδ

/-- Formula (5.5): exact mass of translations outside a fixed neighborhood of zero. -/
theorem integral_translationWeight_abs_ge (N : ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    (∫ h : ℝ in {h | δ ≤ |h|}, translationWeight N h) = Real.exp (-N * δ) := by
  have hs : {h : ℝ | δ ≤ |h|} = Iic (-δ) ∪ Ici δ := by
    ext h
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs, le_neg, or_comm]
  have hd : Disjoint (Iic (-δ)) (Ici δ) := disjoint_left.mpr
    (fun h hh hl => by linarith [show h ≤ -δ from hh, show δ ≤ h from hl])
  rw [hs, setIntegral_union hd measurableSet_Ici
    (integrable_translationWeight N hN).integrableOn (integrable_translationWeight N hN).integrableOn,
    integral_Ici_eq_integral_Ioi, integral_translationWeight_Iic_neg N hN δ hδ.le,
    integral_translationWeight_Ioi N hN δ hδ.le]
  ring

/-- The joint integrand whose two orders of integration give the averaging identity. -/
def translationAverageIntegrand (N : ℝ) (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) : ℝ :=
  translationWeight N p.1 * translationPhaseSq p.1 p.2 * schwartzFourierDensity q p.2

/-- Joint continuity, hence measurability, holds before using Fubini. -/
theorem continuous_translationAverageIntegrand (N : ℝ) (q : SchwartzMap ℝ ℝ) :
    Continuous (translationAverageIntegrand N q) :=
  (((continuous_translationWeight N).comp continuous_fst).mul continuous_translationPhaseSq).mul
    ((continuous_schwartzFourierDensity q).comp continuous_snd)

/-- The joint averaging integrand is nonnegative. -/
theorem translationAverageIntegrand_nonneg (N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) : 0 ≤ translationAverageIntegrand N q p :=
  mul_nonneg (mul_nonneg (translationWeight_nonneg N hN p.1)
    (translationPhaseSq_nonneg p.1 p.2)) (schwartzFourierDensity_nonneg q p.2)

/-- The explicit product majorant for the joint averaging integrand. -/
theorem translationAverageIntegrand_le (N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (p : ℝ × ℝ) :
    translationAverageIntegrand N q p ≤ 4 * translationWeight N p.1 * schwartzFourierDensity q p.2 := by
  simpa only [translationAverageIntegrand, mul_comm (translationWeight N p.1) 4] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (translationPhaseSq_le_four p.1 p.2)
        (translationWeight_nonneg N hN p.1)) (schwartzFourierDensity_nonneg q p.2)

/-- Product integrability is established explicitly before exchanging integrals. -/
theorem integrable_translationAverageIntegrand (N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) :
    Integrable (translationAverageIntegrand N q) (volume.prod volume) :=
  (((integrable_translationWeight N hN).const_mul 4).mul_prod
    (integrable_schwartzFourierDensity q)).mono_nonneg
    (continuous_translationAverageIntegrand N q).aestronglyMeasurable
    (ae_of_all _ (translationAverageIntegrand_nonneg N hN q))
    (ae_of_all _ (translationAverageIntegrand_le N hN q))

/-- Integrating frequency first recovers the squared translation norm. -/
theorem integral_translationAverageIntegrand_frequency (N : ℝ) (q : SchwartzMap ℝ ℝ) (h : ℝ) :
    (∫ ξ : ℝ, translationAverageIntegrand N q (h, ξ)) =
      translationWeight N h * ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 := by
  simp only [translationAverageIntegrand, mul_assoc, integral_const_mul,
    ← norm_translate_sub_sq_eq_integral]

/-- Integrating translation first gives the explicit frequency detector. -/
theorem integral_translationAverageIntegrand_translation (N : ℝ) (hN : 0 < N)
    (q : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    (∫ h : ℝ, translationAverageIntegrand N q (h, ξ)) =
      (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * schwartzFourierDensity q ξ := by
  simp only [translationAverageIntegrand, integral_mul_const,
    integral_translationWeight_phaseSq N hN ξ]

/-- The weighted squared translation norm is an integrable function of translation. -/
theorem integrable_translationWeight_norm_sq (N : ℝ) (hN : 0 < N) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun h : ℝ => translationWeight N h *
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2) := by
  simpa only [integral_translationAverageIntegrand_frequency] using
    (integrable_translationAverageIntegrand N hN q).integral_prod_left

/-- The frequency-detector integral is finite by product integrability. -/
theorem integrable_phaseAverage_density (N : ℝ) (hN : 0 < N) (q : SchwartzMap ℝ ℝ) :
    Integrable (fun ξ : ℝ => (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * schwartzFourierDensity q ξ) := by
  simpa only [integral_translationAverageIntegrand_translation N hN q] using
    (integrable_translationAverageIntegrand N hN q).integral_prod_right

/-- Fubini identifies the averaged translation norm with the frequency-detector integral. -/
theorem integral_translationWeight_norm_sq (N : ℝ) (hN : 0 < N) (q : SchwartzMap ℝ ℝ) :
    (∫ h : ℝ, translationWeight N h *
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2) =
      ∫ ξ : ℝ, (2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2)) * schwartzFourierDensity q ξ := by
  have hs := integral_integral_swap
    (f := fun h ξ : ℝ => translationAverageIntegrand N q (h, ξ))
    (integrable_translationAverageIntegrand N hN q)
  simpa only [integral_translationAverageIntegrand_frequency,
    integral_translationAverageIntegrand_translation N hN q] using hs

/-- Formula (5.8): the averaged multiplier is at least one on the tail region. -/
theorem one_le_phaseAverage (N : ℝ) (hN : 0 < N) (ξ : ℝ) (hξ : N < |ξ|) :
    1 ≤ 2 * ξ ^ 2 / (N ^ 2 + ξ ^ 2) := by
  have hs : N ^ 2 ≤ ξ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hN.le (abs_nonneg ξ)).mpr hξ.le
  apply (le_div_iff₀ (show 0 < N ^ 2 + ξ ^ 2 by positivity)).mpr
  linarith

/-- Formula (5.9): the Fourier tail is bounded by the averaged translation norm. -/
theorem fourierTail_le_translationAverage (N : ℝ) (hN : 0 < N) (q : SchwartzMap ℝ ℝ) :
    fourierTail N q ≤ ∫ h : ℝ, translationWeight N h *
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 := by
  rw [integral_translationWeight_norm_sq N hN q]
  refine (setIntegral_mono_on (integrable_schwartzFourierDensity q).integrableOn
    (integrable_phaseAverage_density N hN q).integrableOn (measurableSet_fourierTail N)
    (fun ξ hξ => le_mul_of_one_le_left (schwartzFourierDensity_nonneg q ξ)
      (one_le_phaseAverage N hN ξ hξ))).trans ?_
  exact setIntegral_le_integral (integrable_phaseAverage_density N hN q)
    (ae_of_all _ (fun ξ => mul_nonneg (by positivity) (schwartzFourierDensity_nonneg q ξ)))

/-- The triangle inequality gives a bound valid for every translation. -/
theorem norm_translate_sub_le (h : ℝ) (q : SchwartzMap ℝ ℝ) :
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ≤ 2 * ‖schwartzToHMinusOne q‖ := by
  simpa only [map_sub, norm_translate, two_mul] using
    norm_sub_le (schwartzToHMinusOne (schwartzTranslate h q)) (schwartzToHMinusOne q)

/-- Formula (5.11): the coarse squared translation bound is uniform over a bounded family. -/
theorem norm_translate_sub_sq_le_four_bound (h B : ℝ) (q : SchwartzMap ℝ ℝ)
    (hq : ‖schwartzToHMinusOne q‖ ≤ B) :
    ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤ 4 * B ^ 2 := by
  have hn := (norm_translate_sub_le h q).trans
    (mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 by norm_num))
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The quantitative tail estimate from a local translation bound and a global norm bound. -/
theorem fourierTail_le_of_translate_bound (N : ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ)
    (B a : ℝ) (ha : 0 ≤ a) (q : SchwartzMap ℝ ℝ) (hq : ‖schwartzToHMinusOne q‖ ≤ B)
    (hsmall : ∀ h : ℝ, |h| < δ →
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤ a) :
    fourierTail N q ≤ a + 4 * B ^ 2 * Real.exp (-N * δ) := by
  have hm : MeasurableSet {h : ℝ | δ ≤ |h|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hi := (integrable_translationWeight N hN).indicator hm
  have hb : ∀ h : ℝ, translationWeight N h *
      ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤
      a * translationWeight N h +
        (4 * B ^ 2) * {h : ℝ | δ ≤ |h|}.indicator (translationWeight N) h := fun h => by
    by_cases hfar : δ ≤ |h|
    · rw [indicator_of_mem (show h ∈ {h : ℝ | δ ≤ |h|} from hfar)]
      have hhbound : translationWeight N h *
          ‖schwartzToHMinusOne (schwartzTranslate h q - q)‖ ^ 2 ≤
          (4 * B ^ 2) * translationWeight N h := by
        simpa only [mul_comm (translationWeight N h) (4 * B ^ 2)] using
          mul_le_mul_of_nonneg_left (norm_translate_sub_sq_le_four_bound h B q hq)
            (translationWeight_nonneg N hN h)
      exact hhbound.trans (le_add_of_nonneg_left
        (mul_nonneg ha (translationWeight_nonneg N hN h)))
    · rw [indicator_of_notMem (show h ∉ {h : ℝ | δ ≤ |h|} from hfar), mul_zero,
        add_zero]
      simpa only [mul_comm (translationWeight N h) a] using
        mul_le_mul_of_nonneg_left (hsmall h (not_le.mp hfar))
          (translationWeight_nonneg N hN h)
  have hineq := integral_mono (integrable_translationWeight_norm_sq N hN q)
    (((integrable_translationWeight N hN).const_mul a).add (hi.const_mul (4 * B ^ 2))) hb
  simp only [Pi.add_apply, integral_add ((integrable_translationWeight N hN).const_mul a)
    (hi.const_mul (4 * B ^ 2)), integral_const_mul, integral_indicator hm,
    integral_translationWeight N hN, integral_translationWeight_abs_ge N hN δ hδ,
    mul_one] at hineq
  exact (fourierTail_le_translationAverage N hN q).trans hineq

end KdV
