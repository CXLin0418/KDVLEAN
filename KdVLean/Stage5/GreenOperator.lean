import KdVLean.Stage5.HSComparison
import KdVLean.OperatorIdeals.KernelComposition

/-! Periodic Green kernel operators on unit-circle Haar L². -/

noncomputable section
open MeasureTheory KdV.OperatorIdeals
namespace KdV.Stage5

/-- Kernel of multiplication by a continuous weight after the free periodic resolvent. -/
def weightedGreen (κ : ℝ) (w : C(UnitAddCircle, ℂ)) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ⟨fun z => w z.1 * periodicGreen κ (z.1 - z.2),
    (w.continuous.comp continuous_fst).mul ((periodicGreen κ).continuous.comp (continuous_fst.sub continuous_snd))⟩

/-- The Hilbert–Schmidt columns of the integral operator built from the product Haar kernel. -/
def weightedGreenColumns (κ : ℝ) (w : C(UnitAddCircle, ℂ)) : HilbertSchmidtColumns ℤ CircleL2 :=
  kernelColumns (fourierBasis (T := 1))
    (ContinuousMap.memLp (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ w))

/-- A real smooth profile as a complex continuous kernel weight. -/
def Profile.complexWeight (q : Profile) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => (q.toContinuousMap z : ℂ), Complex.continuous_ofReal.comp q.toContinuousMap.continuous⟩

/-- Multiplication by a continuous complex weight as an operator on periodic L². -/
def continuousMultiplier (w : C(UnitAddCircle, ℂ)) : CircleL2 →L[ℂ] CircleL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL AddCircle.haarAddCircle ⊤ 2 2
    (((BoundedContinuousFunction.mkOfCompact w).memLp_top (μ := AddCircle.haarAddCircle)).toLp _)

/-- Evenness of the periodized kernel follows from reflection of its integer images. -/
theorem periodicGreen_even (κ : ℝ) : 0 < κ → ∀ x : UnitAddCircle, periodicGreen κ (-x) = periodicGreen κ x := by
  intro hκ x
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    change periodicGreen κ ((-a : ℝ) : UnitAddCircle) = periodicGreen κ (a : UnitAddCircle)
    rw [← (periodicGreen_hasSum κ hκ (-a)).tsum_eq, ← (periodicGreen_hasSum κ hκ a).tsum_eq]
    rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => (freeKernel κ (-a + j) : ℂ))]
    apply tsum_congr
    intro j
    simp only [Equiv.neg_apply, Int.cast_neg, ← neg_add, freeKernel_even κ (a + j)]

/-- Multiplication acts pointwise almost everywhere on any periodic L² input. -/
theorem continuousMultiplier_apply_ae (w : C(UnitAddCircle, ℂ)) (f : CircleL2) :
    (continuousMultiplier w f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] (fun x => w x * f x) := by
  let W := BoundedContinuousFunction.mkOfCompact w
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((W.memLp_top (μ := AddCircle.haarAddCircle)).toLp _) f,
    (W.memLp_top (μ := AddCircle.haarAddCircle)).coeFn_toLp] with x hmul hw
  rw [hw] at hmul
  exact hmul

/-- On smooth real profiles the continuous multiplier is the original multiplication operator. -/
theorem continuousMultiplier_profile (q : Profile) : continuousMultiplier q.complexWeight = profileMultiplier q :=
  rfl

private theorem character_sub (n : ℤ) (x z : UnitAddCircle) :
    fourier n (x - z) = fourier n x * fourier (-n) z := by
  simp only [sub_eq_add_neg, fourier_apply, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
    neg_zsmul, Circle.coe_mul]

/-- The continuous resolvent kernel acts with the sampled real-line multiplier on every character. -/
theorem weightedGreen_character (κ : ℝ) : 0 < κ → ∀ (w : C(UnitAddCircle, ℂ)) (n : ℤ) (x : UnitAddCircle),
    kernelApply AddCircle.haarAddCircle (weightedGreen κ w) (fourier n) x =
      w x * (resolventWeight κ n : ℂ) * fourier n x := by
  intro hκ w n x
  let f := fun y : UnitAddCircle => w x * periodicGreen κ (x - y) * fourier n y
  change (∫ y, f y ∂AddCircle.haarAddCircle) = _
  rw [← integral_sub_left_eq_self f AddCircle.haarAddCircle x]
  have hp (z : UnitAddCircle) : f (x - z) =
      (w x * fourier n x) * (fourier (-n) z * periodicGreen κ z) := by
    dsimp only [f]
    rw [sub_sub_cancel, character_sub]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  have hc : (∫ z, fourier (-n) z * periodicGreen κ z ∂AddCircle.haarAddCircle) =
      (resolventWeight κ n : ℂ) := fourierCoeff_periodicGreen κ hκ n
  rw [hc]
  ring

private theorem resolvent_basis (κ : ℝ) (hκ : 0 < κ) (n : ℤ) :
    circleR0 κ hκ ((fourierBasis (T := 1)) n) =
      (resolventWeight κ n : ℂ) • ((fourierBasis (T := 1)) n) := by
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext m
  rw [fourierBasis_repr, circleR0_coeff, ← fourierBasis_repr, map_smul, HilbertBasis.repr_self]
  change (resolventWeight κ m : ℂ) * lp.single (E := fun _ : ℤ => ℂ) 2 n 1 m =
    (resolventWeight κ n : ℂ) * lp.single (E := fun _ : ℤ => ℂ) 2 n 1 m
  by_cases h : m = n
  · rw [h]
  · rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 n 1 h]
    simp

private theorem kernel_on_basis (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℂ)) (n : ℤ) :
    toOperator (fourierBasis (T := 1)) (weightedGreenColumns κ w) ((fourierBasis (T := 1)) n) =
      continuousMultiplier w (circleR0 κ hκ ((fourierBasis (T := 1)) n)) := by
  let e := (fourierBasis (T := 1)) n
  have he : (e : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] fourier n := by
    dsimp only [e]
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 n
  let hK := ContinuousMap.memLp (p := 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ w)
  rw [weightedGreenColumns, toOperator_kernelColumns, kernelOperator_apply, resolvent_basis]
  apply Lp.ext
  filter_upwards [kernelLp_coeFn hK e,
    continuousMultiplier_apply_ae w ((resolventWeight κ n : ℂ) • e),
    Lp.coeFn_smul (resolventWeight κ n : ℂ) e, he] with x hx hM hsm hfour
  rw [hx, kernelApply_congr_input _ he x, weightedGreen_character κ hκ, hM, hsm, Pi.smul_apply, hfour, smul_eq_mul]
  ring

/-- The integral operator on complex L² with kernel w(x)gκ(x−y) is multiplication after R₀. -/
theorem weightedGreen_toOperator (κ : ℝ) (hκ : 0 < κ) (w : C(UnitAddCircle, ℂ)) :
    toOperator (fourierBasis (T := 1)) (weightedGreenColumns κ w) = (continuousMultiplier w).comp (circleR0 κ hκ) := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr (fourierBasis (T := 1)).dense_span)
  rintro _ ⟨n, rfl⟩
  exact kernel_on_basis κ hκ w n

/-- With unit weight the periodic Green kernel realizes the free resolvent itself. -/
theorem periodicGreen_kernelR0 (κ : ℝ) (hκ : 0 < κ) :
    toOperator (fourierBasis (T := 1)) (weightedGreenColumns κ 1) = circleR0 κ hκ := by
  rw [weightedGreen_toOperator κ hκ]
  ext1 f
  apply Lp.ext
  filter_upwards [continuousMultiplier_apply_ae 1 (circleR0 κ hκ f)] with x hx
  simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.one_apply, one_mul] using hx

/-- Trace and integrability for the product of two periodic Green kernels with continuous weights. -/
theorem weightedGreen_pair_trace (κ : ℝ) (w v : C(UnitAddCircle, ℂ)) :
    Integrable (fun z : UnitAddCircle × UnitAddCircle =>
      w z.1 * v z.2 * periodicGreen κ (z.1 - z.2) * periodicGreen κ (z.2 - z.1))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ∧
    TraceClass.trace ℂ CircleL2 (hsProduct (fourierBasis (T := 1)) (weightedGreenColumns κ w) (weightedGreenColumns κ v)) =
      ∫ z : UnitAddCircle × UnitAddCircle,
        w z.1 * v z.2 * periodicGreen κ (z.1 - z.2) * periodicGreen κ (z.2 - z.1)
        ∂AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by
  let hK (f : C(UnitAddCircle, ℂ)) := ContinuousMap.memLp (p := 2)
    (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ℂ (weightedGreen κ f)
  have he (z : UnitAddCircle × UnitAddCircle) : weightedGreen κ w z * weightedGreen κ v z.swap =
      w z.1 * v z.2 * periodicGreen κ (z.1 - z.2) * periodicGreen κ (z.2 - z.1) := by
    dsimp [weightedGreen]
    ring
  constructor
  · simpa only [he] using integrable_kernel_product (hK w) (hK v)
  · simpa only [he, weightedGreenColumns] using trace_hsProduct_kernelColumns (fourierBasis (T := 1)) (hK w) (hK v)

end KdV.Stage5
