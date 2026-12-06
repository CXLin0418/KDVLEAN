import KdVLean.Stage5.Bracket
import KdVLean.Stage5.Translation
import KdVLean.SandwichNormComparison
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-! Periodic H⁻¹ orbital bounds and uniform tails from an H⁻¹ initial radius. -/

noncomputable section
open Set
namespace KdV.Stage5

private theorem cubic_majorant (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) (n : ℕ) :
    ‖alphaTerm κ hκ (n + 1) u‖ ≤ ‖sandwichHS κ hκ u‖ ^ n * (‖sandwichHS κ hκ u‖ ^ 3 / 3) := by
  let C := sandwichHS κ hκ u
  have hp := (RCLike.norm_re_le_norm (powerTrace κ hκ (n + 1) u)).trans (norm_powerTrace_le κ hκ (n + 1) u)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (KdV.OperatorIdeals.norm_toOperator_le (fourierBasis (T := (1 : ℝ))) C) (n + 1)
  have he : ‖(powerTrace κ hκ (n + 1) u).re‖ ≤ ‖C‖ ^ n * ‖C‖ ^ 3 := by
    refine hp.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_)
    change ‖C‖ ^ 2 * ‖C‖ ^ (n + 1) = _
    ring
  simp only [alphaTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_natCast, one_div, ← div_eq_inv_mul]
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) he (by norm_num) (by exact_mod_cast (show 3 ≤ n + 1 + 2 by omega))

theorem alpha_remainder_bound (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) : u ∈ alphaDomain κ hκ →
    |alpha κ hκ u - ‖sandwichHS κ hκ u‖ ^ 2 / 2| ≤
      ‖sandwichHS κ hκ u‖ ^ 3 / (3 * (1 - ‖sandwichHS κ hκ u‖)) := by
  intro hm
  have he : alpha κ hκ u - ‖sandwichHS κ hκ u‖ ^ 2 / 2 = nonlinearTrace κ hκ u := by
    rw [alpha_quadratic_split κ hκ u hm]
    ring
  rw [he, nonlinearTrace, ← Real.norm_eq_abs]
  convert tsum_of_norm_bounded
    ((hasSum_geometric_of_lt_one (norm_nonneg _) hm).mul_right (‖sandwichHS κ hκ u‖ ^ 3 / 3))
    (cubic_majorant κ hκ u) using 1
  rw [div_mul_eq_div_div, div_eq_mul_inv, mul_comm]

theorem alpha_coercivity (κ : ℝ) (hκ : 0 < κ) (u : Sobolev (-1)) : ‖sandwichHS κ hκ u‖ ≤ 1 / 3 →
    ‖sandwichHS κ hκ u‖ ^ 2 / 3 ≤ alpha κ hκ u ∧ alpha κ hκ u ≤ 2 * ‖sandwichHS κ hκ u‖ ^ 2 / 3 := by
  intro hu
  let r := ‖sandwichHS κ hκ u‖
  have h1 : r < 1 := hu.trans_lt (by norm_num)
  have hr := alpha_remainder_bound κ hκ u h1
  have hb : r ^ 3 / (3 * (1 - r)) ≤ r ^ 2 / 6 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h1))).mpr
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (show r ≤ 1 / 3 from hu))]
  obtain ⟨hn, hp⟩ := abs_le.mp (hr.trans hb)
  change r ^ 2 / 3 ≤ _ ∧ _ ≤ 2 * r ^ 2 / 3
  change -(r ^ 2 / 6) ≤ alpha κ hκ u - r ^ 2 / 2 at hn
  change alpha κ hκ u - r ^ 2 / 2 ≤ r ^ 2 / 6 at hp
  constructor <;> linarith

theorem endpoint_hs_bootstrap : ∀ (κ : ℝ) (hκ : 0 < κ) (q : ℝ → Profile), IsPeriodicSolution q →
    ‖sandwichHS κ hκ (toSobolev (-1) (q 0))‖ ^ 2 < 1 / 18 → ∀ t : ℝ,
    ‖sandwichHS κ hκ (toSobolev (-1) (q t))‖ ^ 2 ≤ 2 * ‖sandwichHS κ hκ (toSobolev (-1) (q 0))‖ ^ 2 ∧
    2 * ‖sandwichHS κ hκ (toSobolev (-1) (q 0))‖ ^ 2 < 1 / 9 ∧
    alpha κ hκ (toSobolev (-1) (q t)) = alpha κ hκ (toSobolev (-1) (q 0)) := by
  intro κ hκ q hq small
  let r := fun t : ℝ => ‖sandwichHS κ hκ (toSobolev (-1) (q t))‖
  have hc : Continuous (fun t => toSobolev (-1) (q t)) := continuous_iff_continuousAt.mpr fun t => by
    obtain ⟨_, hd, _, _⟩ := hq t
    exact hd.continuousAt
  have hr : Continuous r := ((sandwichHS κ hκ).continuous.comp hc).norm
  have h0 : r 0 < 1 / 3 := by nlinarith [show r 0 ^ 2 < 1 / 18 from small]
  let E : Set ℝ := {t | r t < 1 / 3}
  let J := connectedComponentIn E 0
  have hJo : IsOpen J := (isOpen_lt hr continuous_const).connectedComponentIn
  have hJc : IsPreconnected J := isPreconnected_connectedComponentIn
  have hj0 : (0 : ℝ) ∈ J := mem_connectedComponentIn h0
  have hj (s : ℝ) (hs : s ∈ J) : r s < 1 / 3 := connectedComponentIn_subset E 0 hs
  have hcons := alpha_conserved_on_domain κ hκ J hJc.convex hj0 q hq
    (fun s hs => (hj s hs).trans (by norm_num : (1 : ℝ) / 3 < 1))
  have hb (s : ℝ) (hs : s ∈ J) : r s ^ 2 ≤ 2 * r 0 ^ 2 := by
    have hl : r s ^ 2 / 3 ≤ _ := (alpha_coercivity κ hκ _ (hj s hs).le).1
    have hu : _ ≤ 2 * r 0 ^ 2 / 3 := (alpha_coercivity κ hκ _ h0.le).2
    linarith [hcons s hs]
  have hcl : closure J ⊆ {s | r s ^ 2 ≤ 2 * r 0 ^ 2} :=
    closure_minimal hb (isClosed_le (hr.pow 2) continuous_const)
  have hin : closure J ⊆ E := by
    intro s hs
    change r s < 1 / 3
    nlinarith [show r s ^ 2 ≤ 2 * r 0 ^ 2 from hcl hs, show r 0 ^ 2 < 1 / 18 from small]
  have hclosed : IsClosed J := isClosed_of_closure_subset
    (hJc.closure.subset_connectedComponentIn (subset_closure hj0) hin)
  have hall : J = univ := (show IsClopen J from ⟨hclosed, hJo⟩).eq_univ ⟨0, hj0⟩
  intro t
  have ht : t ∈ J := hall.symm ▸ mem_univ t
  exact ⟨hb t ht, by linarith, hcons t ht⟩

theorem I_zero_orbit_le : ∀ (M κ : ℝ), 0 ≤ M → KdV.initialKappa M ≤ κ → ∀ q : ℝ → Profile, IsPeriodicSolution q →
    ‖toSobolev (-1) (q 0)‖ ≤ M → ∀ t : ℝ, spectralI 0 κ (q t) ≤ 10 * spectralI 0 κ (q 0) := by
  intro M κ _ hK q hq hM t
  have hκ₁ := (KdV.one_le_initialKappa M).trans hK
  have hκ := (KdV.initialKappa_pos M).trans_le hK
  let u := fun s : ℝ => toSobolev (-1) (q s)
  have hstart := sandwich_hs_comparison κ hκ₁ (u 0)
  have hsmall : ‖sandwichHS κ hκ (u 0)‖ ^ 2 < 1 / 18 := by
    calc
      _ ≤ 5 / κ * ‖u 0‖ ^ 2 := hstart.2.1.trans hstart.2.2
      _ ≤ 5 / κ * M ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) (by positivity)
      _ = 5 * (M ^ 2 / κ) := by ring
      _ < _ := by linarith [KdV.normBound_sq_div_lt M κ hκ hK]
  have hb := (endpoint_hs_bootstrap κ hκ q hq hsmall t).1
  have he := (sandwich_hs_comparison κ hκ₁ (u t)).1.trans
    (hb.trans (mul_le_mul_of_nonneg_left hstart.2.1 (by norm_num)))
  simp only [u, resolventMass_toSobolev] at he
  apply (div_le_div_iff_of_pos_right hκ).mp
  convert he using 1
  ring

private abbrev modeMass (q : Profile) (j : ℤ) := (1 + frequency j ^ 2)⁻¹ * ‖q.coeff j‖ ^ 2
private abbrev modeI (κ : ℝ) (q : Profile) (j : ℤ) := ‖q.coeff j‖ ^ 2 / (frequency j ^ 2 + 4 * κ ^ 2)
private abbrev modeTail (L : ℝ) (q : Profile) (j : ℤ) := if L < |frequency j| then modeMass q j else 0

private theorem modeMass_sum (q : Profile) : HasSum (modeMass q) (‖toSobolev (-1) q‖ ^ 2) := by
  rw [norm_toSobolev_sq]
  simpa only [Real.rpow_neg_one] using (smooth_weighted_summable q (-1)).hasSum

private theorem modeI_sum (κ : ℝ) (hκ : 0 < κ) (q : Profile) : HasSum (modeI κ q) (spectralI 0 κ q) := by
  simpa only [spectralI, Nat.mul_zero, pow_zero, one_mul] using (spectralI_summable 0 κ q hκ).hasSum

private theorem modeTail_sum (L : ℝ) (q : Profile) : HasSum (modeTail L q) (standardTail (-1) L q) := by
  have hs : Summable (modeTail L q) := (modeMass_sum q).summable.indicator _
  simpa only [standardTail, modeTail, modeMass, Real.rpow_neg_one] using hs.hasSum

theorem endpoint_I_split : ∀ (L κ : ℝ), 1 ≤ L → 1 ≤ κ → ∀ q : Profile,
    spectralI 0 κ q ≤ (1 + L ^ 2) / (4 * κ ^ 2) * ‖toSobolev (-1) q‖ ^ 2 + standardTail (-1) L q := by
  intro L κ hL hk q
  have hκ : 0 < κ := by linarith
  let c := (1 + L ^ 2) / (4 * κ ^ 2)
  refine hasSum_le ?_ (modeI_sum κ hκ q) (((modeMass_sum q).mul_left c).add (modeTail_sum L q))
  intro j
  let x := frequency j
  have hn := sq_nonneg ‖q.coeff j‖
  have hbase : 0 < 1 + x ^ 2 := by positivity
  have hd : 0 < x ^ 2 + 4 * κ ^ 2 := by positivity
  change ‖q.coeff j‖ ^ 2 / (x ^ 2 + 4 * κ ^ 2) ≤ c * ((1 + x ^ 2)⁻¹ * ‖q.coeff j‖ ^ 2) +
    (if L < |x| then (1 + x ^ 2)⁻¹ * ‖q.coeff j‖ ^ 2 else 0)
  split_ifs with hj
  · apply le_add_of_nonneg_of_le (by dsimp [c]; positivity)
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hn hbase (by nlinarith [sq_nonneg (κ - 1)])
  · rw [add_zero, ← mul_assoc, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    have hx : x ^ 2 ≤ L ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (le_of_not_gt hj) 2
    rw [← div_eq_mul_inv, le_div_iff₀ hbase, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (by linarith : 1 + x ^ 2 ≤ 1 + L ^ 2) hd.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (sq_nonneg x)))

theorem endpoint_tail_detector : ∀ κ : ℝ, 1 ≤ κ → ∀ q : Profile, standardTail (-1) κ q ≤ 5 * spectralI 0 κ q := by
  intro κ hk q
  have hκ : 0 < κ := by linarith
  refine hasSum_le ?_ (modeTail_sum κ q) ((modeI_sum κ hκ q).mul_left 5)
  intro j
  let x := frequency j
  change (if κ < |x| then (1 + x ^ 2)⁻¹ * ‖q.coeff j‖ ^ 2 else 0) ≤
    5 * (‖q.coeff j‖ ^ 2 / (x ^ 2 + 4 * κ ^ 2))
  split_ifs with hj
  · rw [div_eq_inv_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := pow_le_pow_left₀ hκ.le hj.le 2
    rw [sq_abs] at hh
    nlinarith
  · positivity

private theorem norm_sq_le_I (κ : ℝ) (hk : 1 ≤ κ) (q : Profile) :
    ‖toSobolev (-1) q‖ ^ 2 ≤ (4 * κ ^ 2) * spectralI 0 κ q := by
  have hκ : 0 < κ := by linarith
  refine hasSum_le ?_ (modeMass_sum q) ((modeI_sum κ hκ q).mul_left _)
  intro j
  let x := frequency j
  change (1 + x ^ 2)⁻¹ * ‖q.coeff j‖ ^ 2 ≤ (4 * κ ^ 2) * (‖q.coeff j‖ ^ 2 / (x ^ 2 + 4 * κ ^ 2))
  rw [div_eq_inv_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hκsq : 1 ≤ κ ^ 2 := by nlinarith [sq_nonneg (κ - 1)]
  nlinarith [mul_le_mul_of_nonneg_right hκsq (sq_nonneg x)]

private theorem endpoint_bound (M : ℝ) (hM : 0 ≤ M) (q : ℝ → Profile) (hq : IsPeriodicSolution q)
    (hb : ‖toSobolev (-1) (q 0)‖ ≤ M) (t : ℝ) :
    ‖toSobolev (-1) (q t)‖ ^ 2 ≤ 40 * KdV.initialKappa M ^ 2 * M ^ 2 := by
  let K := KdV.initialKappa M
  have hk := KdV.one_le_initialKappa M
  have hpos : 0 < K := KdV.initialKappa_pos M
  have hi := (sandwich_hs_comparison K hk (toSobolev (-1) (q 0))).2.2
  rw [resolventMass_toSobolev] at hi
  have hi0 := (mul_le_mul_iff_right₀ (by positivity : 0 < 5 / K)).mp hi
  calc
    _ ≤ (4 * K ^ 2) * spectralI 0 K (q t) := norm_sq_le_I K hk _ 
    _ ≤ (4 * K ^ 2) * (10 * M ^ 2) :=
      mul_le_mul_of_nonneg_left ((I_zero_orbit_le M K hM le_rfl q hq hb t).trans
        (mul_le_mul_of_nonneg_left (hi0.trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)) (by norm_num))) (by positivity)
    _ = 40 * K ^ 2 * M ^ 2 := by ring

theorem endpoint_orbit : ∀ M : ℝ, 0 ≤ M → ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev (-1) u‖ ≤ M) →
    (∀ u ∈ Q, ∀ t : ℝ, ‖toSobolev (-1) (q u t)‖ ^ 2 ≤ 40 * KdV.initialKappa M ^ 2 * M ^ 2) ∧
    (SpatialEquicontinuous (-1) Q →
      UniformTailDecay (-1) (orbit Q q) ∧ SpatialEquicontinuous (-1) (orbit Q q)) := by
  intro M hM Q q hsol hinit hB
  have hb (u : Profile) (hu : u ∈ Q) : ‖toSobolev (-1) (q u 0)‖ ≤ M := by simpa only [hinit u hu] using hB u hu
  have ho := fun u hu => endpoint_bound M hM (q u) (hsol u hu) (hb u hu)
  refine ⟨ho, ?_⟩
  intro he
  have hin := (spatialEquicontinuous_iff_uniformTailDecay (-1) Q ⟨M, hB⟩).mp he
  have hout : UniformTailDecay (-1) (orbit Q q) := by
    intro ε hε
    obtain ⟨L₀, _, hL₀⟩ := hin (ε / 100) (by positivity)
    let L := max 1 L₀
    let K := KdV.initialKappa M
    let R := max K (100 * (1 + L ^ 2) * M ^ 2 / ε)
    have hKR : K ≤ R := le_max_left _ _
    have hK : 1 ≤ K := KdV.one_le_initialKappa M
    refine ⟨R, (zero_le_one.trans hK).trans hKR, ?_⟩
    rintro r hr p ⟨u, hu, t, rfl⟩
    have hk := hKR.trans hr
    have hr₁ := hK.trans hk
    have hrpos := zero_lt_one.trans_le hr₁
    have hlow : (1 + L ^ 2) / (4 * r ^ 2) * M ^ 2 ≤ ε / 100 := by
      have hcut := (div_le_iff₀ hε).mp ((le_max_right K _).trans hr)
      have hs : r ≤ 4 * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hcut, mul_le_mul_of_nonneg_left hs hε.le]
    have hinitI := endpoint_I_split L r (le_max_left _ _) hr₁ u
    have ht := hL₀ L (le_max_right _ _) u hu
    have hscaled := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB u hu) 2)
      (by positivity : 0 ≤ (1 + L ^ 2) / (4 * r ^ 2))
    have htransport := I_zero_orbit_le M r hM hk (q u) (hsol u hu) (hb u hu) t
    rw [hinit u hu] at htransport
    linarith only [endpoint_tail_detector r hr₁ (q u t), htransport, hinitI, ht, hscaled, hlow]
  refine ⟨hout, (spatialEquicontinuous_iff_uniformTailDecay (-1) (orbit Q q) ?_).mpr hout⟩
  refine ⟨Real.sqrt (40 * KdV.initialKappa M ^ 2 * M ^ 2), ?_⟩
  rintro p ⟨u, hu, t, rfl⟩
  exact Real.le_sqrt_of_sq_le (ho u hu t)

end KdV.Stage5
