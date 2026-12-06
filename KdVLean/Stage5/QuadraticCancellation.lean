import KdVLean.Stage5.MixedCycle

/-! The degree-two third-derivative insertion in the periodic trace. -/

noncomputable section
open KdV.OperatorIdeals
namespace KdV.Stage5

private theorem odd_multiplier (ξ : ℝ) (z : ℂ) :
    ‖z - (Complex.I * (ξ : ℂ)) ^ 3 * z‖ = ‖z + (Complex.I * (ξ : ℂ)) ^ 3 * z‖ := by
  have hc : (starRingEnd ℂ) (1 - (Complex.I * (ξ : ℂ)) ^ 3) = 1 + (Complex.I * (ξ : ℂ)) ^ 3 := by
    simp
    ring
  rw [← one_sub_mul, ← one_add_mul, norm_mul, norm_mul, ← hc, Complex.norm_conj]

private theorem norm_frequency_pair (q : Profile) (j : ℤ) :
    let u := toSobolev (-1) q
    let v := -(toSobolev (-1) (q.spatialDeriv 3))
    ‖physicalCoeff (-1) j (u + v).val‖ = ‖physicalCoeff (-1) j (u - v).val‖ := by
  change ‖physicalCoeff (-1) j ((toSobolev (-1) q).val + -(toSobolev (-1) (q.spatialDeriv 3)).val)‖ =
    ‖physicalCoeff (-1) j ((toSobolev (-1) q).val - -(toSobolev (-1) (q.spatialDeriv 3)).val)‖
  simp only [map_add, map_sub, physicalCoeff_toSobolev, fourierCoeff_spatialDeriv, sub_neg_eq_add, ← sub_eq_add_neg]
  exact odd_multiplier (frequency j) (q.coeff j)

theorem mixedTrace_degree_two_third_zero (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    mixedTrace κ hκ 0 (toSobolev (-1) q) (-(toSobolev (-1) (q.spatialDeriv 3))) = 0 := by
  let u := toSobolev (-1) q
  let v := -(toSobolev (-1) (q.spatialDeriv 3))
  let A := sandwichHS κ hκ
  let b := fourierBasis (T := (1 : ℝ))
  have hr : resolventMass κ (u + v) = resolventMass κ (u - v) := by
    unfold resolventMass
    apply tsum_congr
    intro j
    rw [norm_frequency_pair q j]
  have he : ‖A (u + v)‖ ^ 2 = ‖A (u - v)‖ ^ 2 := by
    dsimp only [A]
    rw [sandwich_hs_norm_sq, sandwich_hs_norm_sq, hr, norm_frequency_pair q 0]
  rw [map_add, map_sub, @norm_add_sq ℂ, @norm_sub_sq ℂ] at he
  have hinner : RCLike.re (inner ℂ (A u) (A v)) = 0 := by linarith only [he]
  apply Complex.ext
  · change (TraceClass.trace ℂ CircleL2 (tcPowMul b (A u) (A v) 0)).re = 0
    rw [tcPowMul, hsPowSucc_zero, trace_hsProduct_comm, trace_hsProduct,
      adjointColumns_eq_self b (A u) (sandwichHS_selfAdjoint κ hκ u), ← lp.inner_eq_tsum]
    exact hinner
  · exact trace_tcPowMul_im_eq_zero b (A u) (A v) (sandwichHS_selfAdjoint κ hκ u)
      (sandwichHS_selfAdjoint κ hκ v) 0

end KdV.Stage5
