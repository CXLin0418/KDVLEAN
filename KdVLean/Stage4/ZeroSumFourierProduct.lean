import KdVLean.Stage4.FourierCycle
import KdVLean.FourierProduct

noncomputable section
open KdV.Stage4 MeasureTheory Finset
namespace KdV.Stage4

private abbrev cF := (Real.sqrt (2*Real.pi))⁻¹
private def profilePower (q : SchwartzMap ℝ ℂ) : ℕ → SchwartzMap ℝ ℂ
  | 0 => q
  | n+1 => SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (profilePower q n) q

private theorem profilePower_apply (q : SchwartzMap ℝ ℂ) (n : ℕ) (x : ℝ) :
    profilePower q n x = q x^(n+1) := by
  induction n with
  | zero => simp [profilePower]
  | succ n ih => simp [profilePower, ih, pow_succ]

private def freqShift (f : SchwartzMap ℝ ℂ) {d : ℕ} (a : ℝ) (ξ : Fin d → ℝ) :=
  (∏ i, f (ξ i)) * f (a-∑ i, ξ i)

private theorem freqShift_integrable (f : SchwartzMap ℝ ℂ) (d : ℕ) (a : ℝ) :
    Integrable (freqShift f (d:=d) a) := by
  have hc : Continuous (freqShift (d:=d) f a) :=
    (continuous_finsetProd _ (fun i _ => f.continuous.comp (continuous_apply i))).mul
      (f.continuous.comp (continuous_const.sub (continuous_finsetSum _ (fun i _ => continuous_apply i))))
  have hi : Integrable (fun ξ : Fin d → ℝ => (∏ i, ‖f (ξ i)‖) * ‖f.toBoundedContinuousFunction‖) :=
    (Integrable.fintype_prod (fun _ : Fin d => (f.integrable (μ:=volume)).norm)).mul_const _
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with ξ
  rw [freqShift,norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (f.toBoundedContinuousFunction.norm_coe_le_norm _) (prod_nonneg fun _ _ => norm_nonneg _)

private theorem fourierPower (q : SchwartzMap ℝ ℂ) (d : ℕ) (a : ℝ) :
    angularFourierSchwartz (profilePower q d) a =
      cF^d • ∫ ξ : Fin d → ℝ, freqShift (angularFourierSchwartz q) a ξ := by
  induction d generalizing a with
  | zero =>
    rw [Measure.volume_pi_eq_dirac]
    simp [freqShift, profilePower]
  | succ d ih =>
    let f := angularFourierSchwartz q
    have hpeel (u : ℝ) (v : Fin d → ℝ) :
        freqShift f a (Fin.cons u v) = freqShift f (a-u) v * f u := by
      simp [freqShift,Fin.prod_univ_succ,Fin.sum_univ_succ,sub_sub, mul_assoc, mul_comm, mul_left_comm]
    rw [profilePower, angularFourierSchwartz_mul, integral_fin_insertNth_complex d 0 _
      (freqShift_integrable _ (d+1) a)]
    simp only [Fin.insertNth_zero, hpeel, integral_mul_const, ih, smul_mul_assoc, integral_smul, smul_smul]
    rw [pow_succ']
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    change _ = ∫ v : Fin d → ℝ, freqShift f a (Fin.cons u v)
    simp_rw [hpeel, integral_mul_const]
    rfl

theorem zero_sum_frequency_product (q : Profile) (d : ℕ) :
    (∫ x : ℝ, (q x : ℂ)^(d+2)) =
      ((Real.sqrt (2*Real.pi))⁻¹ : ℝ)^d • ∫ ξ : Fin (d+1) → ℝ, frequencyProduct q ξ := by
  let g := schwartzComplexify q
  have h := fourierPower g (d+1) 0
  rw [angularFourierSchwartz_eq_integral] at h
  simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    profilePower_apply, freqShift, zero_sub] at h
  change cF • (∫ x : ℝ, (q x : ℂ)^(d+2)) =
    cF^(d+1) • ∫ ξ : Fin (d+1) → ℝ, frequencyProduct q ξ at h
  rw [pow_succ', mul_smul] at h
  exact (smul_right_injective ℂ (by positivity : cF ≠ 0)) h

end KdV.Stage4
