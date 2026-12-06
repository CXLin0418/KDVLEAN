import KdVLean.Stage5.QuadraticSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Quadratic Fourier energy of the periodic sandwich at fixed positive spectral parameter. -/

noncomputable section
namespace KdV.Stage5

/-- I₀ for an arbitrary real H⁻¹ vector, evaluated in its physical Fourier coefficients. -/
def resolventMass (κ : ℝ) (u : Sobolev (-1)) : ℝ :=
  ∑' j : ℤ, resolventWeight (2 * κ) j * ‖physicalCoeff (-1) j u.val‖ ^ 2

/-- Candidate matrix for the continuous extension, specified coefficient by coefficient. -/
def sandwichEntry (κ : ℝ) (u : Sobolev (-1)) (m n : ℤ) : ℂ :=
  physicalCoeff (-1) (m - n) u.val /
    ((Real.sqrt (frequency m ^ 2 + κ ^ 2) : ℂ) * (Real.sqrt (frequency n ^ 2 + κ ^ 2) : ℂ))

/-- For a smooth embedded profile the rough-space spectral mass agrees with I₀. -/
theorem resolventMass_toSobolev (κ : ℝ) (q : Profile) :
    resolventMass κ (toSobolev (-1) q) = spectralI 0 κ q := by
  apply tsum_congr
  intro j
  simp only [physicalCoeff_toSobolev, resolventWeight, mul_zero, pow_zero, one_mul, div_eq_mul_inv]
  ring_nf

private theorem scaled_weight (κ : ℝ) (hκ : 0 < κ) (j : ℤ) :
    resolventWeight (2 * κ) j ≤ max 1 ((4 * κ ^ 2)⁻¹) * (1 + frequency j ^ 2)⁻¹ := by
  let D := max 1 ((4 * κ ^ 2)⁻¹)
  have hd : 1 ≤ D * (4 * κ ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < 4 * κ ^ 2)).mp (by simpa only [one_div] using le_max_right 1 ((4 * κ ^ 2)⁻¹))
  have hx : frequency j ^ 2 ≤ D * frequency j ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 ((4 * κ ^ 2)⁻¹)) (sq_nonneg (frequency j))
  change (frequency j ^ 2 + (2 * κ) ^ 2)⁻¹ ≤ D * (1 + frequency j ^ 2)⁻¹
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hx, hd]

private theorem mass_majorant (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (j : ℤ) :
    resolventWeight (2 * κ) j * ‖physicalCoeff (-1) j u.val‖ ^ 2 ≤
      max 1 ((4 * κ ^ 2)⁻¹) * ‖u.val j‖ ^ 2 := by
  have h := physicalCoeff_weighted_norm_sq (-1) u j
  rw [Real.rpow_neg_one] at h
  simpa only [mul_assoc, h] using
    mul_le_mul_of_nonneg_right (scaled_weight κ hκ j) (sq_nonneg ‖physicalCoeff (-1) j u.val‖)

private theorem coordinate_summable (u : Sobolev (-1)) : Summable (fun j : ℤ => ‖u.val j‖ ^ 2) := by
  simpa using ((lp.memℓp u.val).summable (by norm_num))

private theorem mass_summable (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) :
    Summable (fun j => resolventWeight (2 * κ) j * ‖physicalCoeff (-1) j u.val‖ ^ 2) :=
  ((coordinate_summable u).mul_left _).of_nonneg_of_le
    (fun j => by unfold resolventWeight; positivity) (mass_majorant κ hκ u)

/-- Fixed-parameter spectral estimate on H⁻¹, valid also below unit parameter. -/
theorem resolventMass_le (κ : ℝ) : 0 < κ → ∀ u : Sobolev (-1),
    resolventMass κ u ≤ max 1 ((4 * κ ^ 2)⁻¹) * ‖u‖ ^ 2 := by
  intro hκ u
  have hn : ‖u‖ ^ 2 = ∑' j : ℤ, ‖u.val j‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num) u.val
  simpa only [hn, resolventMass, tsum_mul_left] using
    (mass_summable κ hκ u).tsum_le_tsum (mass_majorant κ hκ u) ((coordinate_summable u).mul_left _)

/-- On smooth embeddings the proposed matrix is exactly the matrix of SqS. -/
theorem sandwichEntry_toSobolev (κ : ℝ) (hκ : 0 < κ) (q : Profile) (m n : ℤ) :
    sandwichEntry κ (toSobolev (-1) q) m n =
      fourierCoeff (smoothSandwich κ hκ q ((fourierBasis (T := 1)) n)) m := by
  rw [smoothSandwich_matrix, sandwichEntry, physicalCoeff_toSobolev]

private theorem entry_sq (κ : ℝ) (u : Sobolev (-1)) (m n : ℤ) :
    ‖sandwichEntry κ u m n‖ ^ 2 = resolventWeight κ m * resolventWeight κ n *
      ‖physicalCoeff (-1) (m - n) u.val‖ ^ 2 := by
  rw [sandwichEntry, norm_div, norm_mul, div_pow, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ frequency m ^ 2 + κ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ frequency n ^ 2 + κ ^ 2)]
  simp only [resolventWeight, div_eq_mul_inv, mul_inv_rev]
  ring

private def reindexColumns : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2, p.2 + p.1)
  invFun p := (p.2 - p.1, p.1)
  left_inv := fun ⟨j, n⟩ => by simp
  right_inv := fun ⟨n, m⟩ => by simp

/-- The whole squared matrix is summable, with the exact extra term at the zero Fourier mode. -/
theorem sandwichEntry_square_hasSum (κ : ℝ) : 0 < κ → ∀ u : Sobolev (-1),
    HasSum (fun p : ℤ × ℤ => ‖sandwichEntry κ u p.2 p.1‖ ^ 2)
      (quadraticFactor κ * resolventMass κ u + meanFactor κ * ‖physicalCoeff (-1) 0 u.val‖ ^ 2) := by
  intro hκ u
  let b (j : ℤ) := ‖physicalCoeff (-1) j u.val‖ ^ 2
  let d (p : ℤ × ℤ) := resolventWeight κ (p.2 + p.1) * resolventWeight κ p.2 * b p.1
  have hrow (j : ℤ) : HasSum (fun n => d (j, n)) (quadraticWeight κ j * b j) :=
    (resolvent_correlation κ hκ j).mul_right (b j)
  have hz : HasSum (fun j : ℤ => (if j = 0 then meanFactor κ else 0) * b j) (meanFactor κ * b 0) := by
    convert! hasSum_ite_eq (0 : ℤ) (meanFactor κ * b 0) using 1
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  have hbase := (mass_summable κ hκ u).hasSum.mul_left (quadraticFactor κ)
  have hj : HasSum (fun j => quadraticWeight κ j * b j)
      (quadraticFactor κ * resolventMass κ u + meanFactor κ * b 0) := by
    simpa only [quadraticWeight, add_mul, mul_assoc, resolventMass, b, Pi.add_apply] using hbase.add hz
  have hnon (p : ℤ × ℤ) : 0 ≤ d p := by dsimp [d, b, resolventWeight]; positivity
  have hd : Summable d := (summable_prod_of_nonneg hnon).mpr
    ⟨fun j => (hrow j).summable, by simpa only [(hrow _).tsum_eq] using hj.summable⟩
  have hval := (hd.hasSum.prod_fiberwise hrow).unique hj
  apply reindexColumns.hasSum_iff.mp
  simpa only [Function.comp_def, reindexColumns, Equiv.coe_fn_mk, entry_sq, add_sub_cancel_left, d, b, hval] using hd.hasSum

/-- The squared Fourier matrix is controlled at each fixed positive parameter. -/
theorem sandwichEntry_fixed_bound (κ : ℝ) : 0 < κ → ∀ u : Sobolev (-1),
    (∑' p : ℤ × ℤ, ‖sandwichEntry κ u p.2 p.1‖ ^ 2) ≤
      (quadraticFactor κ * max 1 ((4 * κ ^ 2)⁻¹) + meanFactor κ) * ‖u‖ ^ 2 := by
  intro hκ u
  rw [(sandwichEntry_square_hasSum κ hκ u).tsum_eq, add_mul, mul_assoc]
  have hq : 0 ≤ quadraticFactor κ := by
    exact div_nonneg (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr (by positivity)).le) hκ.le
  have hm : 0 ≤ meanFactor κ := by unfold meanFactor; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (resolventMass_le κ hκ u) hq)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (zeroCoeff_le_norm (-1) u) 2) hm)

/-- Convergent periodic resolvent mass on the real H⁻¹ space. -/
theorem resolventMass_hasSum (κ : ℝ) : 0 < κ → ∀ u : Sobolev (-1),
    HasSum (fun j : ℤ => resolventWeight (2 * κ) j * ‖physicalCoeff (-1) j u.val‖ ^ 2) (resolventMass κ u) :=
  fun hκ u => (mass_summable κ hκ u).hasSum

end KdV.Stage5
