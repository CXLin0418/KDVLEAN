import KdVLean.Stage5.SandwichEnergy
import KdVLean.Stage5.Density
import KdVLean.OperatorIdeals.TracePowers

/-! The fixed-parameter periodic sandwich in the Hilbert–Schmidt space on complex L². -/

noncomputable section
open KdV.OperatorIdeals
namespace KdV.Stage5

private theorem entry_columns (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    (∀ n : ℤ, Summable (fun m : ℤ => ‖sandwichEntry κ u m n‖ ^ 2)) ∧
      Summable (fun n : ℤ => ∑' m : ℤ, ‖sandwichEntry κ u m n‖ ^ 2) :=
  (summable_prod_of_nonneg (fun p : ℤ × ℤ => sq_nonneg ‖sandwichEntry κ u p.2 p.1‖)).mp
    (sandwichEntry_square_hasSum κ hκ u).summable

private def columnCoordinates (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℤ) :
    FourierCoordinates :=
  ⟨fun m => sandwichEntry κ u m n, memℓp_gen (by simpa using (entry_columns κ hκ u).1 n)⟩

private def sandwichColumn (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℤ) : CircleL2 :=
  (fourierBasis (T := 1)).repr.symm (columnCoordinates κ hκ u n)

private theorem column_norm (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℤ) :
    ‖sandwichColumn κ hκ u n‖ ^ 2 = ∑' m : ℤ, ‖sandwichEntry κ u m n‖ ^ 2 := by
  simpa only [sandwichColumn, LinearIsometryEquiv.norm_map, columnCoordinates, Subtype.coe_mk] using
    norm_columns_sq (columnCoordinates κ hκ u n)

private def sandwichColumns (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    HilbertSchmidtColumns ℤ CircleL2 :=
  ⟨sandwichColumn κ hκ u, memℓp_gen (by simpa [column_norm] using (entry_columns κ hκ u).2)⟩

private theorem columns_norm (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    ‖sandwichColumns κ hκ u‖ ^ 2 = ∑' p : ℤ × ℤ, ‖sandwichEntry κ u p.2 p.1‖ ^ 2 := by
  rw [norm_columns_sq, (sandwichEntry_square_hasSum κ hκ u).summable.tsum_prod]
  exact tsum_congr (column_norm κ hκ u)

private theorem entry_add (κ : ℝ) (u v : Sobolev (-1)) (m n : ℤ) :
    sandwichEntry κ (u + v) m n = sandwichEntry κ u m n + sandwichEntry κ v m n := by
  simp [sandwichEntry, add_div]

private theorem entry_smul (κ a : ℝ) (u : Sobolev (-1)) (m n : ℤ) :
    sandwichEntry κ (a • u) m n = a • sandwichEntry κ u m n := by
  simp [sandwichEntry, Complex.real_smul, mul_div_assoc]

private theorem columns_ext {κ : ℝ} {hκ : 0 < κ} {u : Sobolev (-1)}
    {v : HilbertSchmidtColumns ℤ CircleL2}
    (h : ∀ n m : ℤ, sandwichEntry κ u m n = (fourierBasis (T := 1)).repr (v n) m) :
    sandwichColumns κ hκ u = v := by
  apply lp.ext
  funext n
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext m
  simpa only [sandwichColumns, sandwichColumn, Subtype.coe_mk,
    LinearIsometryEquiv.apply_symm_apply, columnCoordinates] using h n m

private theorem repr_column (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n m : ℤ) :
    (fourierBasis (T := 1)).repr (sandwichColumns κ hκ u n) m = sandwichEntry κ u m n := by
  simp only [sandwichColumns, sandwichColumn,
    LinearIsometryEquiv.apply_symm_apply, columnCoordinates]

private def sandwichLinear (κ : ℝ) (hκ : 0 < κ) :
    Sobolev (-1) →ₗ[ℝ] HilbertSchmidtColumns ℤ CircleL2 where
  toFun := sandwichColumns κ hκ
  map_add' u v := columns_ext (fun n m => by
    simp only [entry_add, lp.coeFn_add, Pi.add_apply, map_add, repr_column])
  map_smul' a u := columns_ext (fun n m => by
    simp only [entry_smul, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply,
      LinearMapClass.map_smul_of_tower (fourierBasis (T := 1)).repr, repr_column])

/-- The periodic sandwich extended as a bounded real-linear map on the entire H⁻¹ space. -/
def sandwichHS (κ : ℝ) (hκ : 0 < κ) : Sobolev (-1) →L[ℝ] HilbertSchmidtColumns ℤ CircleL2 :=
  (sandwichLinear κ hκ).mkContinuous
    (Real.sqrt (quadraticFactor κ * max 1 ((4 * κ ^ 2)⁻¹) + meanFactor κ)) (by
      intro u
      change ‖sandwichColumns κ hκ u‖ ≤ _
      have h := sandwichEntry_fixed_bound κ hκ u
      rw [← columns_norm κ hκ u] at h
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg ‖u‖)] using
        Real.sqrt_le_sqrt h)

/-- Fourier coefficients of the Hilbert–Schmidt columns on rough inputs. -/
theorem sandwichHS_matrix (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (m n : ℤ) :
    fourierCoeff ((sandwichHS κ hκ u) n) m = sandwichEntry κ u m n := by
  rw [← fourierBasis_repr]
  exact repr_column κ hκ u n m

/-- The extension realizes the original bounded sandwich on every smooth real profile. -/
theorem sandwichHS_toOperator_smooth (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ (toSobolev (-1) q)) = smoothSandwich κ hκ q := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (fourierBasis (T := 1)).dense_span)
  rintro _ ⟨n, rfl⟩
  rw [toOperator_basis]
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext m
  simpa only [fourierBasis_repr] using
    (sandwichHS_matrix κ hκ (toSobolev (-1) q) m n).trans (sandwichEntry_toSobolev κ hκ q m n)

/-- The smooth sandwich determines its continuous real-linear extension uniquely. -/
theorem sandwichHS_unique (κ : ℝ) (hκ : 0 < κ) (F : Sobolev (-1) →L[ℝ] HilbertSchmidtColumns ℤ CircleL2) :
    (∀ q : Profile, toOperator (fourierBasis (T := 1)) (F (toSobolev (-1) q)) = smoothSandwich κ hκ q) →
      F = sandwichHS κ hκ := by
  intro hF
  apply DFunLike.coe_injective
  apply (denseRange_toSobolev (-1)).equalizer F.continuous (sandwichHS κ hκ).continuous
  exact funext fun q => toOperator_injective (fourierBasis (T := 1))
    ((hF q).trans (sandwichHS_toOperator_smooth κ hκ q).symm)

/-- Self-adjointness of the H⁻¹ extension as an operator on complex periodic L². -/
theorem sandwichHS_selfAdjoint (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    IsSelfAdjoint (toOperator (fourierBasis (T := 1)) (sandwichHS κ hκ u)) := by
  let A := fun v : Sobolev (-1) => operatorInclusion (fourierBasis (T := 1)) (sandwichHS κ hκ v)
  have hA : Continuous A := (operatorInclusion _).continuous.comp (sandwichHS κ hκ).continuous
  change star (A u) = A u
  apply (denseRange_toSobolev (-1)).induction_on (p := fun v => star (A v) = A v) u
    (isClosed_eq hA.star hA)
  intro q
  change IsSelfAdjoint (toOperator _ _)
  rw [sandwichHS_toOperator_smooth]
  exact smoothSandwich_selfAdjoint κ hκ q

/-- The squared Hilbert–Schmidt norm includes the periodic zero-mode correction. -/
theorem sandwich_hs_norm_sq (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    ‖sandwichHS κ hκ u‖ ^ 2 = quadraticFactor κ * resolventMass κ u +
      meanFactor κ * ‖physicalCoeff (-1) 0 u.val‖ ^ 2 :=
  (columns_norm κ hκ u).trans (sandwichEntry_square_hasSum κ hκ u).tsum_eq

/-- Trace of the trace-class square of the actual rough periodic sandwich. -/
theorem sandwich_quadratic_trace (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (sandwichHS κ hκ u) 0) =
      ((‖sandwichHS κ hκ u‖ ^ 2 : ℝ) : ℂ) ∧
    ‖sandwichHS κ hκ u‖ ^ 2 = quadraticFactor κ * resolventMass κ u +
      meanFactor κ * ‖physicalCoeff (-1) 0 u.val‖ ^ 2 :=
  ⟨trace_tcPow_zero _ _ (sandwichHS_selfAdjoint κ hκ u), sandwich_hs_norm_sq κ hκ u⟩

/-- Exact smooth quadratic trace with the mean and the doubled spectral parameter. -/
theorem sandwich_quadratic_trace_smooth (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    TraceClass.trace ℂ CircleL2 (tcPow (fourierBasis (T := 1)) (sandwichHS κ hκ (toSobolev (-1) q)) 0) =
      (((Real.cosh (κ / 2) / Real.sinh (κ / 2)) / κ * spectralI 0 κ q +
        ‖q.coeff 0‖ ^ 2 / (8 * κ ^ 2 * Real.sinh (κ / 2) ^ 2) : ℝ) : ℂ) := by
  rcases sandwich_quadratic_trace κ hκ (toSobolev (-1) q) with ⟨ht, hn⟩
  rw [ht, hn, resolventMass_toSobolev, physicalCoeff_toSobolev, quadraticFactor, meanFactor,
    div_eq_inv_mul (a := ‖q.coeff 0‖ ^ 2)]

end KdV.Stage5
