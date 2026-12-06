import KdVLean.Stage4.MixedCycleTaylor
import KdVLean.Stage4.DegreeTail

/-! The actual derivative of the shifted infinite trace series on an admissible profile line. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace KdV
open Stage4 OperatorIdeals

/-- The mixed geometric estimate keeps both Hilbert–Schmidt factors and the operator radius. -/
theorem stage4_mixed_degree_majorant :
  ∀ (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (d : ℕ), ‖sandwichSchwartz κ hκ q‖ < 1 →
    let a := schwartzToHMinusOne q
    let b := schwartzToHMinusOne v
    Summable (fun k : ℕ => ‖alphaTermDifferential κ hκ (k+d) a b‖) ∧
    (∑' k : ℕ, ‖alphaTermDifferential κ hκ (k+d) a b‖) ≤
      ‖A κ hκ a‖ * ‖A κ hκ b‖ * ‖sandwichSchwartz κ hκ q‖^d / (1-‖sandwichSchwartz κ hκ q‖) := by
  intro κ hκ q v d hr
  let a := schwartzToHMinusOne q
  let b := schwartzToHMinusOne v
  let r := ‖sandwichSchwartz κ hκ q‖
  let c := ‖A κ hκ a‖*‖A κ hκ b‖*r^d
  have term (i : ℕ) : ‖alphaTermDifferential κ hκ i a b‖ ≤ ‖A κ hκ a‖*‖A κ hκ b‖*r^i := by
    simp only [alphaTermDifferential_apply,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    dsimp only [r]
    rw [← A_eq_sandwich_schwartz]
    exact (RCLike.norm_re_le_norm _).trans (norm_trace_tcPowMul_le
      (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))) (A κ hκ a) (A κ hκ b) i)
  have hm (k : ℕ) : ‖alphaTermDifferential κ hκ (k+d) a b‖ ≤ c*r^k := by
    apply (term (k+d)).trans_eq
    rw [pow_add]
    dsimp only [c]
    ring
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left c
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hs
  refine ⟨ht,(ht.tsum_le_tsum hm hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg _) hr]
  rfl

/-- The finite derivative is the signed mixed trace after the factor of the degree cancels. -/
private theorem signed_term_line (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (i : ℕ) :
    HasDerivAt (fun e : ℝ => alphaTerm κ hκ i (schwartzToHMinusOne (q+e • v)))
      (alphaTermDifferential κ hκ i (schwartzToHMinusOne q) (schwartzToHMinusOne v)) 0 := by
  have ht := (stage4_trace_line_hasDerivAt κ hκ q v i).const_mul
    ((-1:ℝ)^(i+2)/((i+2:ℕ):ℝ))
  rw [alphaTermDifferential_schwartz]
  convert ht using 1
  · funext e; rfl
  · change _ = ((-1:ℝ)^(i+2)/((i+2:ℕ):ℝ))*(((i+2:ℕ):ℝ)*_)
    field_simp

/-- Subtract the finite affine derivatives from the verified Fréchet derivative of the full series. -/
theorem stage4_differential_tail_series (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (d : ℕ)
    (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    HasDerivAt (fun e : ℝ => ∑' k : ℕ, alphaTerm κ hκ (k+d) (schwartzToHMinusOne (q+e • v)))
      (∑' k : ℕ, alphaTermDifferential κ hκ (k+d) (schwartzToHMinusOne q) (schwartzToHMinusOne v)) 0 := by
  let a := schwartzToHMinusOne q
  let b := schwartzToHMinusOne v
  let s := fun i => alphaTermDifferential κ hκ i a b
  have line : HasDerivAt (fun e : ℝ => schwartzToHMinusOne (q+e • v)) b 0 := by
    simpa only [map_add,map_smul,a,b] using
      (show HasDerivAt (fun e : ℝ => a+e • b) b 0 by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a)
  have hd : HasFDerivAt (alpha κ hκ) (alphaDifferential κ hκ a) (schwartzToHMinusOne (q+(0:ℝ) • v)) := by
    simpa [a] using alpha_hasFDerivAt κ hκ a ha
  have full := hasDerivAt_functional_along_curve line hd
  have sumid : alphaDifferential κ hκ a b = ∑' i, s i := by
    rw [← alpha_fderiv κ hκ a ha, alpha_fderiv_apply κ hκ a b ha]
    simp only [s,alphaTermDifferential_apply]
  rw [sumid] at full
  have head := HasDerivAt.fun_sum (u:=range d) (fun i _ => signed_term_line κ hκ q v i)
  have sub := full.sub head
  have hnear : ∀ᶠ e : ℝ in 𝓝 0, schwartzToHMinusOne (q+e • v) ∈ alphaDomain κ hκ :=
    line.continuousAt ((isOpen_alphaDomain κ hκ).mem_nhds (by simpa using ha))
  have ss : Summable s := by
    simpa only [s,a,b,alphaTermDifferential_schwartz] using (T_signed_norm_summable κ hκ q v ha).of_norm
  have he := ss.sum_add_tsum_nat_add d
  have hs : (∑' i, s i) - (∑ i ∈ range d, s i) = ∑' k, s (k+d) := by rw [← he]; ring
  rw [show (∑ i ∈ range d, alphaTermDifferential κ hκ i (schwartzToHMinusOne q) (schwartzToHMinusOne v)) =
    ∑ i ∈ range d, s i from rfl, hs] at sub
  apply sub.congr_of_eventuallyEq
  filter_upwards [hnear] with e he
  change _ = alpha κ hκ (schwartzToHMinusOne (q+e • v)) - _
  rw [stage4_alpha_degree_split κ hκ _ d he]
  ring

theorem stage4_differential_degree_tail :
  ∀ (L₀ : ℕ), 2 ≤ L₀ → ∀ (κ : ℝ) (hκ : 0 < κ) (q v : Profile),
    schwartzToHMinusOne q ∈ alphaDomain κ hκ →
    let Aq := A κ hκ (schwartzToHMinusOne q)
    let Av := A κ hκ (schwartzToHMinusOne v)
    let op := ‖OperatorIdeals.HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) Aq‖
    ∃ d : ℝ, HasDerivAt
      (fun e : ℝ => ∑' j : ℕ, alphaTerm κ hκ (j+(L₀-2)) (schwartzToHMinusOne (q+e • v))) d 0 ∧
      |d| ≤ ‖Aq‖ * ‖Av‖ * op^(L₀-2)/(1-op) := by
  intro L₀ _ κ hκ q v ha
  dsimp only
  rw [A_eq_sandwich_schwartz]
  have hinc : ‖sandwichSchwartz κ hκ q‖ ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ := by
    rw [← A_eq_sandwich_schwartz]
    exact norm_toOperator_le _ _
  have hm := stage4_mixed_degree_majorant κ hκ q v (L₀-2) (hinc.trans_lt ha)
  exact ⟨_,stage4_differential_tail_series κ hκ q v _ ha,(norm_tsum_le_tsum_norm hm.1).trans hm.2⟩

theorem stage4_mixed_degree_tail_fixed :
  ∀ (q v : Profile) (m : ℕ), ∀ᶠ κ : ℝ in atTop, ∀ hκ : 0 < κ,
    let Aq := A κ hκ (schwartzToHMinusOne q)
    let Av := A κ hκ (schwartzToHMinusOne v)
    let op := ‖sandwichSchwartz κ hκ q‖
    ‖Aq‖ * ‖Av‖ * op^(m+1)/(1-op) ≤
      ‖q.toLp 2 (volume : Measure ℝ)‖ * ‖v.toLp 2 (volume : Measure ℝ)‖ *
        ‖q.toBoundedContinuousFunction‖^(m+1)/(2*κ^(2*m+5)) := by
  intro q v m
  filter_upwards [eventually_ge_atTop (kappaStar ‖q.toLp 2 (volume : Measure ℝ)‖)] with κ hk
  intro hκ
  dsimp only
  let r := ‖sandwichSchwartz κ hκ q‖
  have inc : r ≤ ‖A κ hκ (schwartzToHMinusOne q)‖ := by
    dsimp only [r]
    rw [← A_eq_sandwich_schwartz]
    exact norm_toOperator_le _ _
  have hop : r ≤ 1/2 := inc.trans ((stage4_hs_le_third _ (norm_nonneg _) κ hκ hk q le_rfl).trans (by norm_num))
  have hp : ‖A κ hκ (schwartzToHMinusOne q)‖*‖A κ hκ (schwartzToHMinusOne v)‖ ≤
      ‖q.toLp 2 (volume : Measure ℝ)‖*‖v.toLp 2 (volume : Measure ℝ)‖/(4*κ^3) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    apply (mul_le_mul (stage4_hs_sq_le_mass κ hκ q) (stage4_hs_sq_le_mass κ hκ v) (sq_nonneg _) (by positivity)).trans_eq
    ring
  have hnum := mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) (stage4_op_le_sup κ hκ q) (m+1))
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  calc
    _ ≤ (‖q.toLp 2 (volume : Measure ℝ)‖*‖v.toLp 2 (volume : Measure ℝ)‖/(4*κ^3)*
        (‖q.toBoundedContinuousFunction‖/κ^2)^(m+1)) / (1/2:ℝ) :=
      div_le_div₀ (by positivity) hnum (by norm_num) (by change (1/2:ℝ) ≤ 1-r; linarith)
    _ = _ := by
      rw [div_pow,← pow_mul,show 2*m+5=3+2*(m+1) by omega,pow_add]
      field_simp
      ring


/-- On the admissible domain these are the signed mixed traces of the actual operator. -/
theorem stage4_signed_differential_tail (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (d : ℕ)
    (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    Summable (fun k : ℕ => ‖(-1:ℝ)^(k+d+2)*T κ hκ q (k+d+2) v‖) ∧
    HasDerivAt (fun e : ℝ => ∑' k : ℕ, alphaTerm κ hκ (k+d) (schwartzToHMinusOne (q+e • v)))
      (∑' k : ℕ, (-1:ℝ)^(k+d+2)*T κ hκ q (k+d+2) v) 0 :=
  ⟨(summable_nat_add_iff d).mpr (T_signed_norm_summable κ hκ q v ha),
    by simpa only [alphaTermDifferential_schwartz] using stage4_differential_tail_series κ hκ q v d ha⟩

/-- Split the real H⁻¹ derivative at any finite degree. -/
theorem stage4_fderiv_degree_split (κ : ℝ) (hκ : 0 < κ) (q v : Profile) (d : ℕ)
    (ha : schwartzToHMinusOne q ∈ alphaDomain κ hκ) :
    fderiv ℝ (alpha κ hκ) (schwartzToHMinusOne q) (schwartzToHMinusOne v) =
      (∑ i ∈ range d, (-1:ℝ)^(i+2)*T κ hκ q (i+2) v) +
      ∑' k : ℕ, (-1:ℝ)^(k+d+2)*T κ hκ q (k+d+2) v := by
  rw [(T_signed_norm_summable κ hκ q v ha).of_norm.sum_add_tsum_nat_add d]
  simpa only [T_add_two] using alpha_fderiv_apply κ hκ _ (schwartzToHMinusOne v) ha

/-- The actual signed omitted series has the pointwise large-κ constant of the manuscript. -/
theorem stage4_signed_differential_tail_fixed (q v : Profile) (m : ℕ) :
    ∀ᶠ κ : ℝ in atTop, ∀ hκ : 0 < κ,
      |∑' k : ℕ, (-1:ℝ)^(k+(m+1)+2)*T κ hκ q (k+(m+1)+2) v| ≤
        ‖q.toLp 2 (volume : Measure ℝ)‖ * ‖v.toLp 2 (volume : Measure ℝ)‖ *
          ‖q.toBoundedContinuousFunction‖^(m+1)/(2*κ^(2*m+5)) := by
  filter_upwards [stage4_eventual_admissibility q,stage4_mixed_degree_tail_fixed q v m] with κ ha hb
  intro hκ
  obtain ⟨d,hd,hle⟩ := stage4_differential_degree_tail (m+3) (by omega) κ hκ q v (ha hκ)
  rw [show m+3-2=m+1 by omega] at hd hle
  rw [hd.unique (stage4_signed_differential_tail κ hκ q v (m+1) (ha hκ)).2, A_eq_sandwich_schwartz] at hle
  exact hle.trans (hb hκ)

end KdV
