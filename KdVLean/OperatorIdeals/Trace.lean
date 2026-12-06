import KdVLean.OperatorIdeals.TraceClass

/-!
# Continuous trace on the concrete nuclear quotient

The trace is constructed from scalar traces of rank-one expansions. Absolute
Hilbert-basis sums establish independence of the expansion before descent
to the quotient. No diagonal of an arbitrary almost-everywhere kernel is used.
-/

noncomputable section

namespace KdV.OperatorIdeals.TraceCoefficients

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The scalar trace of the rank-one atom `(x,y)`. -/
def atomTrace (a : TraceAtom H) : 𝕜 := ⟪a.1.2, a.1.1⟫

/-- Normalized rank-one atoms have scalar trace of norm at most one. -/
theorem norm_atomTrace_le (a : TraceAtom H) : ‖atomTrace (𝕜 := 𝕜) a‖ ≤ 1 := by
  simpa [atomTrace] using (norm_inner_le_norm (𝕜 := 𝕜) a.1.2 a.1.1).trans
    (mul_le_mul a.2.2 a.2.1 (norm_nonneg a.1.1) zero_le_one)

/-- Scalar multiplication by a rank-one scalar trace. -/
def atomTraceMap (a : TraceAtom H) : 𝕜 →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (atomTrace a)

theorem norm_atomTraceMap_le (a : TraceAtom H) : ‖atomTraceMap (𝕜 := 𝕜) a‖ ≤ 1 := by
  simpa [atomTraceMap] using norm_atomTrace_le (𝕜 := 𝕜) a

variable (𝕜 H)

/-- Sum the scalar rank-one traces of an absolutely summable expansion. -/
def traceSum : TraceCoefficients 𝕜 H →L[𝕜] 𝕜 :=
  (lp.tsumCLM (𝕜 := 𝕜) (α := TraceAtom H) (E := 𝕜)).comp
    (lp.mapCLM 1 atomTraceMap zero_le_one norm_atomTraceMap_le)

@[simp]
theorem traceSum_apply (c : TraceCoefficients 𝕜 H) :
    traceSum 𝕜 H c = ∑' a, c a * atomTrace a := rfl

/-- The scalar trace sum is contractive for the coefficient norm. -/
theorem norm_traceSum_le : ‖traceSum 𝕜 H‖ ≤ 1 := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (lp.norm_tsumCLM_le (𝕜 := 𝕜) (α := TraceAtom H) (E := 𝕜))
      (lp.norm_mapCLM_le 1 (atomTraceMap (𝕜 := 𝕜) (H := H)) zero_le_one norm_atomTraceMap_le)
      (norm_nonneg (lp.mapCLM 1 (atomTraceMap (𝕜 := 𝕜) (H := H)) zero_le_one norm_atomTraceMap_le))
      zero_le_one).trans_eq (one_mul 1))

/-- The scalar sum of an expansion is bounded by its l1 norm. -/
theorem norm_traceSum_apply_le (c : TraceCoefficients 𝕜 H) : ‖traceSum 𝕜 H c‖ ≤ ‖c‖ := by
  simpa using (traceSum 𝕜 H).le_of_opNorm_le (norm_traceSum_le 𝕜 H) c

variable {𝕜 H}

/-- The basis diagonal of a rank-one atom, written as a product of coordinates. -/
def atomDiagonal (b : HilbertBasis ι 𝕜 H) (a : TraceAtom H) (i : ι) : 𝕜 :=
  ⟪a.1.2, b i⟫ * ⟪b i, a.1.1⟫

/-- The coordinate product is the diagonal of the actual rank-one operator. -/
theorem atomDiagonal_eq (b : HilbertBasis ι 𝕜 H) (a : TraceAtom H) (i : ι) :
    atomDiagonal b a i = ⟪b i, atomOperator (𝕜 := 𝕜) a (b i)⟫ := by
  simp [atomDiagonal, atomOperator, inner_smul_right]

/-- Every genuine Hilbert basis sums a rank-one diagonal to its scalar trace. -/
theorem hasSum_atomDiagonal (b : HilbertBasis ι 𝕜 H) (a : TraceAtom H) :
    HasSum (atomDiagonal b a) (atomTrace a) :=
  b.hasSum_inner_mul_inner a.1.2 a.1.1

/-- The scalar rank-one diagonal is absolutely summable. -/
theorem summable_norm_atomDiagonal (b : HilbertBasis ι 𝕜 H) (a : TraceAtom H) :
    Summable (fun i => ‖atomDiagonal b a i‖) :=
  (hasSum_atomDiagonal b a).summable.norm

/-- Cauchy–Schwarz bounds the absolute diagonal sum of each normalized atom. -/
theorem tsum_norm_atomDiagonal_le (b : HilbertBasis ι 𝕜 H) (a : TraceAtom H) :
    (∑' i, ‖atomDiagonal b a i‖) ≤ 1 := by
  refine le_trans ?_
    ((mul_le_mul a.2.2 a.2.1 (norm_nonneg a.1.1) zero_le_one).trans_eq (one_mul 1))
  simpa [atomDiagonal, norm_mul, b.repr_apply_apply, norm_inner_symm (𝕜 := 𝕜) a.1.2] using
    tsum_norm_mul_columns_le (b.repr a.1.2) (b.repr a.1.1)

/-- The double family that expands the diagonal of a nuclear operator. -/
def diagonalExpansion (b : HilbertBasis ι 𝕜 H) (c : TraceCoefficients 𝕜 H)
    (ai : TraceAtom H × ι) : 𝕜 :=
  c ai.1 * atomDiagonal b ai.1 ai.2

/-- Absolute summability is established before the coefficient and basis sums are exchanged. -/
theorem summable_norm_diagonalExpansion (b : HilbertBasis ι 𝕜 H)
    (c : TraceCoefficients 𝕜 H) : Summable (fun ai => ‖diagonalExpansion b c ai‖) := by
  refine (summable_prod_of_nonneg (fun ai => norm_nonneg (diagonalExpansion b c ai))).2 ⟨?_, ?_⟩
  case refine_2 =>
    refine Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun i => norm_nonneg _))
      (fun a => ?_) (lp.memℓp c).norm.summable_of_one
    simpa [diagonalExpansion, norm_mul, tsum_mul_left] using
      mul_le_mul_of_nonneg_left (tsum_norm_atomDiagonal_le b a) (norm_nonneg (c a))
  intro a
  simpa [diagonalExpansion, norm_mul] using (summable_norm_atomDiagonal b a).mul_left ‖c a‖

/-- The scalar double family is summable, so Fubini for sums applies. -/
theorem summable_diagonalExpansion (b : HilbertBasis ι 𝕜 H) (c : TraceCoefficients 𝕜 H) :
    Summable (diagonalExpansion b c) :=
  (summable_norm_diagonalExpansion b c).of_norm

/-- Summing a weighted atom's basis coordinates recovers its weighted scalar trace. -/
theorem hasSum_diagonalExpansion_row (b : HilbertBasis ι 𝕜 H)
    (c : TraceCoefficients 𝕜 H) (a : TraceAtom H) :
    HasSum (fun i => diagonalExpansion b c (a, i)) (c a * atomTrace a) :=
  (hasSum_atomDiagonal b a).mul_left (c a)

variable [CompleteSpace H]

/-- Summing the atom contributions gives each diagonal entry of the actual operator sum. -/
theorem hasSum_diagonalExpansion_column (b : HilbertBasis ι 𝕜 H)
    (c : TraceCoefficients 𝕜 H) (i : ι) :
    HasSum (fun a => diagonalExpansion b c (a, i))
      ⟪b i, operatorSum 𝕜 H c (b i)⟫ := by
  simpa [diagonalExpansion, atomDiagonal_eq, inner_smul_right] using
    (((innerSL 𝕜 (b i)).comp (ContinuousLinearMap.apply 𝕜 H (b i))).hasSum
      (summable_atoms 𝕜 H c).hasSum)

/-- The coefficient trace agrees with the legal Hilbert-basis diagonal of its operator. -/
theorem traceSum_eq_tsum_diagonal (b : HilbertBasis ι 𝕜 H) (c : TraceCoefficients 𝕜 H) :
    traceSum 𝕜 H c = ∑' i, ⟪b i, operatorSum 𝕜 H c (b i)⟫ := by
  exact (tsum_congr (fun a => (hasSum_diagonalExpansion_row b c a).tsum_eq.symm)).trans
    ((Summable.tsum_comm (f := fun a i => diagonalExpansion b c (a, i))
      (summable_diagonalExpansion b c)).symm.trans
      (tsum_congr (fun i => (hasSum_diagonalExpansion_column b c i).tsum_eq)))

/-- An expansion of the zero bounded operator has zero scalar trace. -/
theorem traceSum_eq_zero_of_operatorSum_eq_zero (c : TraceCoefficients 𝕜 H)
    (hc : operatorSum 𝕜 H c = 0) : traceSum 𝕜 H c = 0 := by
  simpa [hc] using traceSum_eq_tsum_diagonal (chosenHilbertBasis 𝕜 H) c

variable (𝕜 H) in
/-- The actual operator kernel is contained in the scalar-trace kernel. -/
theorem operatorSum_ker_le_traceSum_ker :
    (operatorSum 𝕜 H).ker ≤ (traceSum 𝕜 H).ker :=
  fun c hc => traceSum_eq_zero_of_operatorSum_eq_zero c hc

end KdV.OperatorIdeals.TraceCoefficients

namespace KdV.OperatorIdeals.TraceClass

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The continuous scalar trace, descended using its proved vanishing on the operator kernel. -/
def trace : TraceClass 𝕜 H →L[𝕜] 𝕜 :=
  (TraceCoefficients.operatorSum 𝕜 H).ker.liftQL (TraceCoefficients.traceSum 𝕜 H)
    (TraceCoefficients.operatorSum_ker_le_traceSum_ker 𝕜 H)

/-- The trace of a represented expansion is the sum of its rank-one scalar traces. -/
@[simp]
theorem trace_ofCoefficients (c : TraceCoefficients 𝕜 H) :
    trace 𝕜 H (ofCoefficients 𝕜 H c) = TraceCoefficients.traceSum 𝕜 H c := rfl

/-- The continuous trace has norm bounded by the concrete trace-class norm. -/
theorem norm_trace_apply_le (t : TraceClass 𝕜 H) : ‖trace 𝕜 H t‖ ≤ ‖t‖ := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨c, rfl, hc⟩ := Submodule.Quotient.norm_mk_lt t hε
  exact ((TraceCoefficients.norm_traceSum_apply_le 𝕜 H c).trans_lt hc).le

/-- The trace functional is contractive. -/
theorem norm_trace_le : ‖trace 𝕜 H‖ ≤ 1 :=
  (trace 𝕜 H).opNorm_le_bound zero_le_one
    (fun t => (norm_trace_apply_le 𝕜 H t).trans_eq (one_mul ‖t‖).symm)

variable {𝕜 H}

/-- The trace is the same diagonal sum in every genuine Hilbert basis. -/
theorem trace_eq_tsum_diagonal {ι : Type*} (b : HilbertBasis ι 𝕜 H) (t : TraceClass 𝕜 H) :
    trace 𝕜 H t = ∑' i, inner 𝕜 (b i) (inclusion 𝕜 H t (b i)) := by
  exact Submodule.Quotient.induction_on _ t
    (fun c => TraceCoefficients.traceSum_eq_tsum_diagonal b c)

/-- Every trace-class operator has a summable Hilbert-basis diagonal. -/
theorem summable_diagonal {ι : Type*} (b : HilbertBasis ι 𝕜 H) (t : TraceClass 𝕜 H) :
    Summable (fun i => inner 𝕜 (b i) (inclusion 𝕜 H t (b i))) := by
  exact Submodule.Quotient.induction_on _ t (fun c =>
    (TraceCoefficients.summable_diagonalExpansion b c).prod_symm.prod.congr
      (fun i => (TraceCoefficients.hasSum_diagonalExpansion_column b c i).tsum_eq))

/-- The basis diagonal is absolutely summable, independently of the selected basis. -/
theorem summable_norm_diagonal {ι : Type*} (b : HilbertBasis ι 𝕜 H) (t : TraceClass 𝕜 H) :
    Summable (fun i => ‖inner 𝕜 (b i) (inclusion 𝕜 H t (b i))‖) :=
  (summable_diagonal b t).norm

end KdV.OperatorIdeals.TraceClass
