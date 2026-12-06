import KdVLean.Stage5.WindingError
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Periodic sandwich and its exact power trace for bounded continuous real weights. -/

noncomputable section
open MeasureTheory KdV.OperatorIdeals
namespace KdV.Stage5

private def complexWeightOf (w : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => (w z : ℂ), Complex.continuous_ofReal.comp w.continuous⟩

/-- Hilbert–Schmidt columns of √R₀ M_w √R₀ on complex periodic L². -/
def continuousSandwich (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) :
    HilbertSchmidtColumns ℤ CircleL2 :=
  leftMultiply ((circleSqrtR0 κ hκ).comp (continuousMultiplier (complexWeightOf w)))
    (ofOperator (fourierBasis (T := 1)) (circleSqrtR0 κ hκ) (circleSqrtR0_hilbertSchmidt κ hκ))

private lemma sandwich_operator (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) :
    toOperator (fourierBasis (T := 1)) (continuousSandwich κ hκ w) =
      circleSqrtR0 κ hκ * (continuousMultiplier (complexWeightOf w) * circleSqrtR0 κ hκ) := by
  simp only [continuousSandwich, toOperator_leftMultiply, toOperator_ofOperator, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

private lemma root_symmetric (κ : ℝ) (hκ : 0 < κ) : (circleSqrtR0 κ hκ).IsSymmetric := by
  intro f g
  change inner ℂ (circleSqrtR0 κ hκ f) g = inner ℂ f (circleSqrtR0 κ hκ g)
  let e := (fourierBasis (T := 1)).repr
  rw [← e.inner_map_map (circleSqrtR0 κ hκ f) g, ← e.inner_map_map f (circleSqrtR0 κ hκ g),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  simp [e, fourierBasis_repr, circleSqrtR0_coeff, RCLike.inner_apply, mul_assoc, mul_left_comm]

private lemma multiplier_symmetric (w : C(UnitAddCircle, ℝ)) : (continuousMultiplier (complexWeightOf w)).IsSymmetric := by
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousMultiplier_apply_ae (complexWeightOf w) f,
    continuousMultiplier_apply_ae (complexWeightOf w) g] with x hf hg
  change inner ℂ ((continuousMultiplier (complexWeightOf w) f : CircleL2) x) (g x) =
    inner ℂ (f x) ((continuousMultiplier (complexWeightOf w) g : CircleL2) x)
  rw [hf, hg]
  simp [RCLike.inner_apply, complexWeightOf, mul_comm, mul_left_comm]

private lemma sandwich_symmetric (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) :
    (toOperator (fourierBasis (T := 1)) (continuousSandwich κ hκ w)).IsSymmetric := by
  rw [sandwich_operator]
  intro f g
  exact (root_symmetric κ hκ _ _).trans ((multiplier_symmetric w _ _).trans (root_symmetric κ hκ _ _))

theorem continuousSandwich_positive : ∀ (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)), (∀ x, 0 ≤ w x) →
    (toOperator (fourierBasis (T := 1)) (continuousSandwich κ hκ w)).IsPositive := by
  intro κ hκ w hw
  refine ⟨sandwich_symmetric κ hκ w, ?_⟩
  intro f
  let g := circleSqrtR0 κ hκ f
  let M := continuousMultiplier (complexWeightOf w)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sandwich_operator]
  change 0 ≤ RCLike.re (inner ℂ (circleSqrtR0 κ hκ (M g)) f)
  rw [show inner ℂ (circleSqrtR0 κ hκ (M g)) f = inner ℂ (M g) g from root_symmetric κ hκ _ _]
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) (M g) g)]
  apply integral_nonneg_of_ae
  filter_upwards [continuousMultiplier_apply_ae (complexWeightOf w) g] with x hx
  change 0 ≤ (inner ℂ ((M g : CircleL2) x) (g x)).re
  change (M g : CircleL2) x = (w x : ℂ) * g x at hx
  rw [hx, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal]
  rw [← mul_assoc, mul_comm (g x), mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul]
  exact mul_nonneg (hw x) (Complex.normSq_nonneg _)

set_option maxHeartbeats 750000 in
private lemma trace_rotation (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) (n : ℕ) :
    TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (continuousSandwich κ hκ w) n) =
    TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (weightedGreenColumns κ (complexWeightOf w)) n) := by
  let b := fourierBasis (T := (1 : ℝ))
  let S := circleSqrtR0 κ hκ
  let M := continuousMultiplier (complexWeightOf w)
  let R := circleR0 κ hκ
  let B := weightedGreenColumns κ (complexWeightOf w)
  let A := continuousSandwich κ hκ w
  let T := hsProduct b (hsPowSucc b B n)
    (leftMultiply M (ofOperator b S (circleSqrtR0_hilbertSchmidt κ hκ)))
  have hR : S * S = R := circleSqrtR0_sq κ hκ
  have hB : toOperator b B = M * R := weightedGreen_toOperator κ hκ _
  have hT : TraceClass.inclusion ℂ CircleL2 T = (M * R) ^ (n + 1) * (M * S) := by
    simp only [T, inclusion_hsProduct, toOperator_hsPowSucc, toOperator_leftMultiply, toOperator_ofOperator, hB,
      ContinuousLinearMap.mul_def]
  have hleft : tcPow b A n = TraceClass.leftMultiply S T := by
    apply TraceClass.inclusion_injective ℂ CircleL2
    rw [tcPow, inclusion_tcPowMul, TraceClass.inclusion_leftMultiply, hT,
      show toOperator b A = S * (M * S) from sandwich_operator κ hκ w, ← hR]
    change (S * (M * S)) ^ (n + 1) * (S * (M * S)) = S * ((M * (S * S)) ^ (n + 1) * (M * S))
    rw [← mul_assoc, mul_pow_mul]
    simp only [mul_assoc]
  have hright : tcPow b B n = TraceClass.rightMultiply S T := by
    apply TraceClass.inclusion_injective ℂ CircleL2
    rw [tcPow, inclusion_tcPowMul, TraceClass.inclusion_rightMultiply, hT, hB]
    change (M * R) ^ (n + 1) * (M * R) = ((M * R) ^ (n + 1) * (M * S)) * S
    rw [mul_assoc, mul_assoc M S S, hR]
  change TraceClass.trace ℂ CircleL2 (tcPow b A n) = TraceClass.trace ℂ CircleL2 (tcPow b B n)
  rw [hleft, hright, TraceClass.trace_rightMultiply_eq_left]

theorem continuousSandwich_trace : ∀ (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) (n : ℕ),
    TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (continuousSandwich κ hκ w) n) =
      (cycleIntegral κ w w n : ℂ) := by
  intro κ hκ w n
  rw [trace_rotation, tcPow, weightedGreen_cycle_integral, cycleIntegral, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hc (z : UnitAddCircle) : (greenValue κ z : ℂ) = periodicGreen κ z :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (periodicGreen_real κ hκ z)).symm
  have hlast : (Fin.snoc (fun _ : Fin (n + 1) => w) w : Fin (n + 2) → C(UnitAddCircle, ℝ)) = fun _ => w := by
    funext i
    cases i using Fin.lastCases <;> simp
  have hfirst : (Fin.cons (complexWeightOf w) (fun _ : Fin (n + 1) => complexWeightOf w) :
      Fin (n + 2) → C(UnitAddCircle, ℂ)) = fun _ => complexWeightOf w := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [greenCycle, hfirst, lastCycle, markedCycle, hlast, Bool.false_eq_true, ite_false,
    Complex.ofReal_prod, Complex.ofReal_mul, hc]
  apply Finset.prod_congr rfl
  intro i _
  exact mul_comm _ _

private lemma green_square_integral (κ : ℝ) (hκ : 0 < κ) :
    (∫ z, ‖periodicGreen κ z‖ ^ 2 ∂AddCircle.haarAddCircle) = quadraticWeight κ 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← fourierCoeff_periodicGreen_square κ hκ 0, fourierCoeff]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hc : (greenValue κ z : ℂ) = periodicGreen κ z :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (periodicGreen_real κ hκ z)).symm
  simp [← hc]

private lemma kernel_columns_square (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℝ)) :
    ‖weightedGreenColumns κ (complexWeightOf w)‖ ^ 2 =
      quadraticWeight κ 0 * ∫ z, w z ^ 2 ∂AddCircle.haarAddCircle := by
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let K := weightedGreen κ (complexWeightOf w)
  have hi : Integrable (fun z => ‖K z‖ ^ 2) (μ.prod μ) :=
    (K.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [weightedGreenColumns, norm_kernelColumns_sq]
  change (∫ z, ‖K z‖ ^ 2 ∂μ.prod μ) = _
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hz (y : UnitAddCircle) : ‖K (x, y)‖ ^ 2 = w x ^ 2 * ‖periodicGreen κ (x - y)‖ ^ 2 := by
    simp [K, weightedGreen, complexWeightOf, mul_pow]
  simp only [hz, integral_const_mul]
  rw [integral_sub_left_eq_self (fun z => ‖periodicGreen κ z‖ ^ 2) μ x,
    green_square_integral κ hκ, mul_comm]

private lemma quadratic_zero_bound (κ : ℝ) (hκ : 1 ≤ κ) : quadraticWeight κ 0 ≤ 5 / (4 * κ ^ 3) := by
  have hk : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hs := Real.sinh_pos_iff.mpr (show 0 < κ / 2 by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * κ ^ 3)).mpr
  convert (periodic_coth_comparison κ hκ).2 using 1
  unfold quadraticWeight quadraticFactor meanFactor resolventWeight frequency
  simp only [Int.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, ↓reduceIte]
  field_simp
  ring

theorem continuousSandwich_l2 : ∀ (κ : ℝ) (hκ : 1 ≤ κ) (w : C(UnitAddCircle, ℝ)),
    ‖continuousSandwich κ (lt_of_lt_of_le zero_lt_one hκ) w‖ ^ 2 ≤
      5 / (4 * κ ^ 3) * (∫ z, w z ^ 2 ∂AddCircle.haarAddCircle) := by
  intro κ hκ w
  let hk : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  let b := fourierBasis (T := (1 : ℝ))
  let A := continuousSandwich κ hk w
  let B := weightedGreenColumns κ (complexWeightOf w)
  have ht := trace_tcPow_zero b A (sandwich_symmetric κ hk w).isSelfAdjoint
  have h := norm_trace_tcPow_le b B 0
  change ‖TraceClass.trace ℂ CircleL2 (tcPow b B 0)‖ ≤ _ at h
  rw [← show TraceClass.trace ℂ CircleL2 (tcPow b A 0) =
    TraceClass.trace ℂ CircleL2 (tcPow b B 0) from trace_rotation κ hk w 0, ht] at h
  change ‖((‖A‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖B‖ ^ 2 * ‖toOperator b B‖ ^ 0 at h
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖A‖), pow_zero, mul_one] at h
  exact h.trans ((kernel_columns_square κ hk w).le.trans (mul_le_mul_of_nonneg_right
    (quadratic_zero_bound κ hκ) (integral_nonneg fun z => sq_nonneg (w z))))

end KdV.Stage5
