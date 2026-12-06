import KdVLean.Stage4.SourceNotation
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
open MeasureTheory Filter Finset KdV.Stage4
namespace KdV

/-- Both portions of the closed polygon reach the selected vertex. -/
theorem stage4_cycle_coordinate_bound {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    2 * |y i| ≤ L y := by
  have hi : i.val+1 ≤ d+1 := by omega
  have h := add_le_add (dist_le_range_sum_dist (vertex y) (i.val+1))
    (dist_le_Ico_sum_dist (vertex y) hi)
  rw [sum_range_add_sum_Ico _ hi] at h
  simpa [L, two_mul, Real.dist_eq, vertex, i.isLt] using h

theorem stage4_cycle_sum_bound {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) :
    (2 / (d : ℝ)) * (∑ i, |y i|) ≤ L y := by
  have hs := sum_le_sum (s := (univ : Finset (Fin d)))
    (fun i _ => stage4_cycle_coordinate_bound y i)
  simp only [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))]
  linarith

private lemma vertex_neg {d : ℕ} (y : Fin d → ℝ) (k : ℕ) : vertex (-y) k = -vertex y k := by
  cases k with
  | zero => simp [vertex]
  | succ k => by_cases hk : k < d <;> simp [vertex,hk]

theorem stage4_cycle_length_neg {d : ℕ} (y : Fin d → ℝ) : L (-y) = L y := by
  unfold L
  apply sum_congr rfl
  intro i hi
  rw [vertex_neg, vertex_neg, neg_sub_neg, abs_sub_comm]

theorem stage4_cycle_odd_monomial {d : ℕ} (a : Fin d → ℕ) (ha : Odd (∑ i, a i)) :
    (∫ y : Fin d → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) = 0 := by
  let f := fun y : Fin d → ℝ => Real.exp (-L y) * ∏ i, (y i)^(a i)
  have hs (y : Fin d → ℝ) : f (-y) = -(f y) := by
    simp only [f, stage4_cycle_length_neg, Pi.neg_apply]
    have hp : (∏ i, (-y i)^a i) = (-1 : ℝ)^(∑ i, a i) * ∏ i, (y i)^a i := by
      calc
        _ = ∏ i, ((-1 : ℝ)^a i * (y i)^a i) := by
          apply prod_congr rfl
          intro i _
          rw [← mul_pow, neg_one_mul]
        _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [hp, ha.neg_one_pow]
    ring
  have h := integral_neg_eq_self f volume
  simp only [hs, integral_neg] at h
  change (∫ y, f y) = 0
  linarith

/-- The one-dimensional absolute Laplace moment in Lebesgue normalization. -/
theorem stage4_laplace_abs_moment {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ x : ℝ, |x|^k * Real.exp (-(c * |x|))) = 2 * (c⁻¹)^(k+1) * k.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ)+1) (by positivity) hc
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast, one_div, ← Nat.cast_add_one, Real.rpow_natCast] at h
  rw [integral_comp_abs (f := fun t => t^k * Real.exp (-(c*t))), h]
  ring

/-- Existence of every absolute Laplace moment at a positive parameter. -/
theorem stage4_laplace_abs_integrable {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k * Real.exp (-(c * |x|))) := by
  by_contra hn
  have h := integral_undef hn
  rw [stage4_laplace_abs_moment hc k] at h
  exact (ne_of_gt (by positivity)) h

private lemma cycle_multiindices_card (d k : ℕ) (hd : 0 < d) :
    (piAntidiag (univ : Finset (Fin d)) k).card = Nat.choose (k+d-1) (d-1) := by
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [Nat.add_comm d k]
  exact Nat.choose_symm_of_eq_add (by omega)

private def laplaceMonomial {d : ℕ} (c : ℝ) (a : Fin d → ℕ) (y : Fin d → ℝ) : ℝ :=
  ∏ i, (|y i| ^ a i * Real.exp (-(c * |y i|)))

private lemma laplaceMonomial_integrable {d : ℕ} {c : ℝ} (hc : 0 < c) (a : Fin d → ℕ) :
    Integrable (laplaceMonomial c a) :=
  Integrable.fintype_prod (μ := fun _ => volume) (fun i => stage4_laplace_abs_integrable hc (a i))

private lemma laplaceMonomial_integral {d : ℕ} {c : ℝ} (hc : 0 < c) (a : Fin d → ℕ) :
    (∫ y : Fin d → ℝ, laplaceMonomial c a y) =
      2^d * (c⁻¹)^((∑ i, a i) + d) * ∏ i, ((a i).factorial : ℝ) := by
  unfold laplaceMonomial
  rw [integral_fintype_prod_volume_eq_prod (fun i x => |x| ^ a i * Real.exp (-(c * |x|)))]
  simp_rw [stage4_laplace_abs_moment hc]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  simp

private def laplacePower {d : ℕ} (c : ℝ) (k : ℕ) (y : Fin d → ℝ) : ℝ :=
  Real.exp (-(c * ∑ i, |y i|)) * (∑ i, |y i|)^k

private lemma laplacePower_expand {d : ℕ} (c : ℝ) (k : ℕ) (y : Fin d → ℝ) :
    laplacePower c k y = ∑ a ∈ piAntidiag univ k,
      (Nat.multinomial univ a : ℝ) * laplaceMonomial c a y := by
  unfold laplacePower laplaceMonomial
  rw [sum_pow_eq_sum_piAntidiag, Finset.mul_sum univ (fun i => |y i|) c,
    ← sum_neg_distrib, Real.exp_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [prod_mul_distrib]
  ring

private lemma laplacePower_integrable {d : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (laplacePower (d := d) c k) := by
  change Integrable (fun y : Fin d → ℝ => laplacePower c k y)
  simpa only [laplacePower_expand] using
    (integrable_finsetSum (s := piAntidiag (univ : Finset (Fin d)) k)
      (fun a _ => (laplaceMonomial_integrable hc a).const_mul (Nat.multinomial univ a : ℝ)))

private lemma laplacePower_integral {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ y : Fin d → ℝ, laplacePower c k y) =
      2^d * k.factorial * (Nat.choose (k+d-1) (d-1) : ℝ) * (c⁻¹)^(k+d) := by
  simp_rw [laplacePower_expand]
  rw [integral_finsetSum _ (fun a _ => (laplaceMonomial_integrable hc a).const_mul _)]
  have hterm (a : Fin d → ℕ) (ha : a ∈ piAntidiag univ k) :
      (∫ y : Fin d → ℝ, (Nat.multinomial univ a : ℝ) * laplaceMonomial c a y) =
        2^d * k.factorial * (c⁻¹)^(k+d) := by
    have hk := (mem_piAntidiag.mp ha).1
    have hnat := Nat.multinomial_spec univ a
    rw [hk] at hnat
    have hreal : (∏ i, ((a i).factorial : ℝ)) * (Nat.multinomial univ a : ℝ) = k.factorial := by
      exact_mod_cast hnat
    rw [integral_const_mul, laplaceMonomial_integral hc, hk, ← hreal]
    ring
  rw [sum_congr rfl hterm, sum_const, cycle_multiindices_card d k hd, nsmul_eq_mul]
  ring

private lemma continuous_cycle_length (d : ℕ) : Continuous (L (d := d)) := by
  have hv (j : ℕ) : Continuous (fun y : Fin d → ℝ => vertex y j) := by
    cases j with
    | zero => exact continuous_const
    | succ j => by_cases hj : j < d <;> simp [vertex,hj] <;> fun_prop
  exact continuous_finsetSum _ (fun j _ => ((hv j).sub (hv (j+1))).abs)

/-- The explicit exponential moment estimate and reflection parity, in relative coordinates. -/
theorem stage4_cycle_moments :
  ∀ (d k : ℕ) (hd : 0 < d),
    (∀ (y : Fin d → ℝ) (i : Fin d), 2 * |y i| ≤ L y) ∧
    (∀ y : Fin d → ℝ, (2 / (d : ℝ)) * (∑ i, |y i|) ≤ L y) ∧
    Integrable (fun y : Fin d → ℝ => Real.exp (-L y) * (∑ i, |y i|)^k) ∧
    moment (d+1) k ≤ (2:ℝ)^d * k.factorial * (Nat.choose (k+d-1) (d-1)) *
      ((d:ℝ)/2)^(k+d) ∧
    ∀ a : Fin d → ℕ,
      Integrable (fun y : Fin d → ℝ => Real.exp (-L y) * ∏ i, (y i)^(a i)) ∧
      (Odd (∑ i, a i) → (∫ y : Fin d → ℝ, Real.exp (-L y) * ∏ i, (y i)^(a i)) = 0) := by
  intro d k hd
  let c := 2/(d:ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have he (y : Fin d → ℝ) : Real.exp (-L y) ≤ Real.exp (-(c * ∑ i, |y i|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (stage4_cycle_sum_bound hd y))
  have hL := continuous_cycle_length d
  have hw (y : Fin d → ℝ) : Real.exp (-L y) * (∑ i, |y i|)^k ≤ laplacePower c k y :=
    mul_le_mul_of_nonneg_right (he y) (by positivity)
  have hint : Integrable (fun y : Fin d → ℝ => Real.exp (-L y) * (∑ i, |y i|)^k) := by
    apply (laplacePower_integrable hc k).mono'
    · exact (by fun_prop : Continuous (fun y : Fin d → ℝ => Real.exp (-L y) * (∑ i, |y i|)^k)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.exp (-L y) * (∑ i, |y i|)^k by positivity)] using hw y
  refine ⟨stage4_cycle_coordinate_bound, stage4_cycle_sum_bound hd, hint, ?_, fun a => ⟨?_, stage4_cycle_odd_monomial a⟩⟩
  · change (∫ y : Fin d → ℝ, Real.exp (-L y) * (∑ i, |y i|)^k) ≤ _
    have hh := integral_mono hint (laplacePower_integrable hc k) hw
    simpa [laplacePower_integral hd hc, c] using hh
  · apply (laplaceMonomial_integrable hc a).mono'
    · exact (by fun_prop : Continuous (fun y : Fin d → ℝ => Real.exp (-L y) * ∏ i, (y i)^a i)).aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod, abs_pow]
      calc
        _ ≤ Real.exp (-(c * ∑ i, |y i|)) * ∏ i, |y i|^a i :=
          mul_le_mul_of_nonneg_right (he y) (by positivity)
        _ = _ := by
          unfold laplaceMonomial
          rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, mul_comm]


end KdV
