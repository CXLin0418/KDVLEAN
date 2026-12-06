import KdVLean.OperatorIdeals.TracePowers
import KdVLean.OperatorIdeals.TraceWords
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Fréchet calculus of finite trace powers

Differentiability is established in the actual trace-class norm using finite
continuous bilinear operations. The faithful bounded-operator inclusion then
identifies the derivative with the source's finite word coefficient.
-/

noncomputable section

open scoped BigOperators RightActions ContDiff Topology

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The TC power is a finite composition of the concrete bilinear ideal operations. -/
theorem tcPow_eq_leftMultiply (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    tcPow b C n = TraceClass.leftMultiply ((toOperator b C) ^ n) (hsProduct b C C) := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [← ContinuousLinearMap.mul_def, pow_succ, mul_assoc]

/-- Finite TC powers are smooth in the actual HS-to-TC norm topology. -/
theorem tcPow_contDiff (b : HilbertBasis ι 𝕜 H) (n : ℕ) (k : ℕ∞ω) :
    ContDiff 𝕜 k (fun C : HilbertSchmidtColumns ι H => tcPow b C n) := by
  simp_rw [tcPow_eq_leftMultiply]
  change ContDiff 𝕜 k (fun C : HilbertSchmidtColumns ι H =>
    TraceClass.leftAction ((operatorInclusion b C) ^ n) (hsProductCLM b C C))
  exact ((TraceClass.leftAction (𝕜 := 𝕜) (H := H)).contDiff.comp
    ((operatorInclusion b).contDiff.pow n)).clm_apply
      ((hsProductCLM b).contDiff.clm_apply contDiff_id)

/-- The scalar trace polynomial of source degree `n+2`. -/
def tracePow (b : HilbertBasis ι 𝕜 H) (n : ℕ) (C : HilbertSchmidtColumns ι H) : 𝕜 :=
  TraceClass.trace 𝕜 H (tcPow b C n)

/-- The trace polynomial inherits smoothness from the actual TC-valued polynomial. -/
theorem tracePow_contDiff (b : HilbertBasis ι 𝕜 H) (n : ℕ) (k : ℕ∞ω) :
    ContDiff 𝕜 k (tracePow b n) := by
  exact (TraceClass.trace 𝕜 H).contDiff.comp (tcPow_contDiff b n k)

/-- The genuine TC derivative realizes the bounded noncommutative power derivative. -/
theorem inclusion_fderiv_tcPow_eq_sum (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass.inclusion 𝕜 H
      (fderiv 𝕜 (fun v : HilbertSchmidtColumns ι H => tcPow b v n) C D) =
        ∑ j ∈ Finset.range (n + 2),
          (toOperator b C) ^ (n + 1 - j) * toOperator b D * (toOperator b C) ^ j := by
  have htc := ((tcPow_contDiff b n 1).differentiable_one C).hasFDerivAt
  have hinc := (TraceClass.inclusion 𝕜 H).hasFDerivAt.comp C htc
  simp_rw [Function.comp_def, inclusion_tcPow] at hinc
  have hpow := ((operatorInclusion b).hasFDerivAt (x := C)).pow' (n + 2)
  have heq := congrArg (fun f : HilbertSchmidtColumns ι H →L[𝕜] (H →L[𝕜] H) => f D)
    (hinc.unique hpow)
  simpa [sum_apply, smul_eq_mul, op_smul_eq_mul] using heq

/-- The derivative in trace-class norm is precisely the one-insertion coefficient. -/
theorem fderiv_tcPow_apply_eq_tcW (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    fderiv 𝕜 (fun v : HilbertSchmidtColumns ι H => tcPow b v n) C D =
      tcW b C D n 1 := by
  apply TraceClass.inclusion_injective 𝕜 H
  rw [inclusion_fderiv_tcPow_eq_sum, inclusion_tcW, W_one_succ]
  rw [← Finset.sum_range_reflect
    (fun j => (toOperator b C) ^ j * toOperator b D * (toOperator b C) ^ (n + 1 - j))
    (n + 2)]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- The source differential as a continuous linear map on the HS normed space. -/
def tracePowDeriv (b : HilbertBasis ι 𝕜 H) (n : ℕ) (C : HilbertSchmidtColumns ι H) :
    HilbertSchmidtColumns ι H →L[𝕜] 𝕜 :=
  ((n + 2 : ℕ) : 𝕜) • (TraceClass.trace 𝕜 H).comp (hsProductCLM b (hsPowSucc b C n))

@[simp]
theorem tracePowDeriv_apply (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C D : HilbertSchmidtColumns ι H) :
    tracePowDeriv b n C D = ((n + 2 : ℕ) : 𝕜) *
      TraceClass.trace 𝕜 H (tcPowMul b C D n) := by
  rfl

/-- The finite trace polynomial has its stated Fréchet differential. -/
theorem tracePow_hasFDerivAt (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C : HilbertSchmidtColumns ι H) :
    HasFDerivAt (tracePow b n) (tracePowDeriv b n C) C := by
  have h := (TraceClass.trace 𝕜 H).hasFDerivAt.comp C
    (((tcPow_contDiff b n 1).differentiable_one C).hasFDerivAt)
  apply h.congr_fderiv
  ext D
  simp [fderiv_tcPow_apply_eq_tcW, trace_W_one, tcPowMul, hsPowSucc]

/-- The scalar trace remainder is quadratic in the HS norm, as required by N03. -/
theorem tracePow_remainder_isBigO (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C : HilbertSchmidtColumns ι H) :
    (fun D => tracePow b n (C + D) - tracePow b n C - tracePowDeriv b n C D)
      =O[𝓝 0] (fun D : HilbertSchmidtColumns ι H => ‖D‖ ^ 2) := by
  obtain ⟨p, hp⟩ := ((tracePow_contDiff b n ω).contDiffAt (x := C)).analyticAt
  have h1 := hp.hasFDerivAt.unique (tracePow_hasFDerivAt b n C)
  have hlin (D : HilbertSchmidtColumns ι H) :
      p 1 (fun _ => D) = tracePowDeriv b n C D := by
    simpa [Fin.snoc_zero] using congrArg (fun f => f D) h1
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero,
    hlin, sub_add_eq_sub_sub] using hp.isBigO_sub_partialSum_pow 2

/-- The real functional used in the real profile calculus. -/
def realTracePow (b : HilbertBasis ι 𝕜 H) (n : ℕ) (C : HilbertSchmidtColumns ι H) : ℝ :=
  RCLike.re (tracePow b n C)

section RealScalars

variable [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]

/-- The real differential, with the compatible restricted scalar structure explicit. -/
def realTracePowDeriv (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C : HilbertSchmidtColumns ι H) : HilbertSchmidtColumns ι H →L[ℝ] ℝ :=
  RCLike.reCLM.comp ((tracePowDeriv b n C).restrictScalars ℝ)

@[simp]
theorem realTracePowDeriv_apply (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C D : HilbertSchmidtColumns ι H) :
    realTracePowDeriv b n C D = ((n + 2 : ℕ) : ℝ) *
      RCLike.re (TraceClass.trace 𝕜 H (tcPowMul b C D n)) := by
  simp [realTracePowDeriv, RCLike.mul_re]

/-- The real trace functional has the continuous real-linear source differential. -/
theorem realTracePow_hasFDerivAt (b : HilbertBasis ι 𝕜 H) (n : ℕ)
    (C : HilbertSchmidtColumns ι H) :
    HasFDerivAt (realTracePow b n) (realTracePowDeriv b n C) C := by
  exact RCLike.reCLM.hasFDerivAt.comp C ((tracePow_hasFDerivAt b n C).restrictScalars ℝ)

/-- In particular the real trace polynomial is C1 in the HS norm topology. -/
theorem realTracePow_contDiff (b : HilbertBasis ι 𝕜 H) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (realTracePow b n) := by
  exact RCLike.reCLM.contDiff.comp ((tracePow_contDiff b n k).restrict_scalars ℝ)

end RealScalars

end KdV.OperatorIdeals
