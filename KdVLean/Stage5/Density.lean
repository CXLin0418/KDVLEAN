import KdVLean.Stage5.Sobolev

/-! Approximation in the real periodic Sobolev space by symmetric Fourier truncations. -/

noncomputable section
open scoped ContDiff
open Filter MeasureTheory

namespace KdV.Stage5

private abbrev CircleOne := AddCircle (1 : ℝ)

private def poly (t : Finset ℤ) (c : ℤ → ℂ) : CircleOne → ℂ :=
  ∑ j ∈ t, c j • ⇑(fourier (T := (1 : ℝ)) j)

private theorem poly_apply (t : Finset ℤ) (c : ℤ → ℂ) (x : CircleOne) :
    poly t c x = ∑ j ∈ t, c j * fourier j x := by
  simp only [poly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def realPoly (t : Finset ℤ) (c : ℤ → ℂ) : Profile where
  toContinuousMap := ⟨fun x => (poly t c x).re, by simp_rw [poly_apply]; fun_prop⟩
  smooth := by
    change ContDiff ℝ ∞ (fun x : ℝ => (poly t c (x : CircleOne)).re)
    simp_rw [poly_apply, fourier_coe_apply]
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact Complex.reCLM.contDiff.comp (by fun_prop)

private theorem poly_real (t : Finset ℤ) (c : ℤ → ℂ)
    (ht : ∀ j, j ∈ t ↔ -j ∈ t) (hc : ∀ j, c (-j) = (starRingEnd ℂ) (c j)) (x : CircleOne) :
    ((poly t c x).re : ℂ) = poly t c x := by
  apply Complex.conj_eq_iff_re.mp
  simp only [poly_apply, map_sum, map_mul]
  exact Finset.sum_equiv (Equiv.neg ℤ) ht (fun j _ => by simp only [Equiv.neg_apply, hc, fourier_neg])

private theorem poly_coeff (t : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (poly t c) k = if k ∈ t then c k else 0 := by
  have hi (j : ℤ) : Integrable (c j • ⇑(fourier (T := (1 : ℝ)) j)) AddCircle.haarAddCircle :=
    ((fourier j).continuous.const_smul (c j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [poly, fourierCoeff.sum t _ (fun j _ => hi j)]
  simp only [Finset.sum_apply, fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul]
  simp [Pi.single_apply]

private theorem realPoly_coeff (t : Finset ℤ) (c : ℤ → ℂ)
    (ht : ∀ j, j ∈ t ↔ -j ∈ t) (hc : ∀ j, c (-j) = (starRingEnd ℂ) (c j)) (k : ℤ) :
    (realPoly t c).coeff k = if k ∈ t then c k else 0 := by
  change fourierCoeff (fun x => ((poly t c x).re : ℂ)) k = _
  simp only [poly_real t c ht hc, poly_coeff]

private theorem truncation_coordinates (s : ℝ) (u : Sobolev s) (t : Finset ℤ)
    (ht : ∀ j, j ∈ t ↔ -j ∈ t) :
    (toSobolev s (realPoly t (fun j => physicalCoeff s j u.val))).val =
      ∑ j ∈ t, lp.single 2 j (u.val j) := by
  have hc (j : ℤ) : physicalCoeff s (-j) u.val = (starRingEnd ℂ) (physicalCoeff s j u.val) :=
    sub_eq_zero.mp ((ClosedSubmodule.mem_iInf.mp (show u.val ∈ realFourierSubspace s from u.property)) j)
  apply lp.ext
  funext k
  change standardWeight s k • (realPoly t (fun j => physicalCoeff s j u.val)).coeff k = _
  rw [realPoly_coeff t _ ht hc]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  have hw : 0 < standardWeight s k := Real.rpow_pos_of_pos (by positivity) _
  by_cases hk : k ∈ t <;> simp [hk, physicalCoeff, hw.ne']
  rfl

/-- Symmetric finite Fourier truncations by smooth real profiles are dense at every real order. -/
theorem denseRange_toSobolev (s : ℝ) : DenseRange (toSobolev s) := by
  apply Metric.denseRange_iff.mpr
  intro u ε hε
  have hsum := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) u.val
  obtain ⟨t, ht⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hsum ε hε)
  let T := t ∪ t.image (fun j => -j)
  have hT (j : ℤ) : j ∈ T ↔ -j ∈ T := by simp [T, neg_eq_iff_eq_neg, or_comm]
  refine ⟨realPoly T (fun j => physicalCoeff s j u.val), ?_⟩
  change dist u.val (toSobolev s (realPoly T (fun j => physicalCoeff s j u.val))).val < ε
  rw [truncation_coordinates s u T hT, dist_comm]
  exact ht T Finset.subset_union_left

end KdV.Stage5
