import KdVLean.Stage5.CycleContraction
import KdVLean.Stage5.Admissibility

/-! Finite telescoping and conservation of the periodic trace series. -/

noncomputable section
open MeasureTheory Filter KdV.OperatorIdeals
open scoped Topology
namespace KdV.Stage5

/-- The nonlinear part 6qq′ of the KdV vector field. -/
def Profile.nonlinearKdV (q : Profile) : Profile where
  toContinuousMap := (6 : ℝ) • (q.toContinuousMap * (q.spatialDeriv 1).toContinuousMap)
  smooth := contDiff_const.smul (q.smooth.mul (q.spatialDeriv 1).smooth)

/-- The real smooth periodic KdV velocity −q‴+6qq′. -/
def Profile.kdvVelocity (q : Profile) : Profile where
  toContinuousMap := -(q.spatialDeriv 3).toContinuousMap + q.nonlinearKdV.toContinuousMap
  smooth := (q.spatialDeriv 3).smooth.neg.add q.nonlinearKdV.smooth

/-- Partial sum through source degree n+2, including degree two. -/
def bracketSum (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (k + 2) *
    mixedTrace κ hκ k (toSobolev (-1) q) (toSobolev (-1) q.kdvVelocity)

private def mixedForm (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (u : Sobolev (-1)) : Sobolev (-1) →L[ℝ] ℂ :=
  let b := fourierBasis (T := (1 : ℝ))
  ((TraceClass.trace ℂ CircleL2).restrictScalars ℝ).comp
    (((hsProductCLM b (hsPowSucc b (sandwichHS κ hκ u) n)).restrictScalars ℝ).comp (sandwichHS κ hκ))

private theorem mixed_neg (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (u v : Sobolev (-1)) :
    mixedTrace κ hκ n u (-v) = -mixedTrace κ hκ n u v :=
  (mixedForm κ hκ n u).map_neg v

private theorem cycle_smul (κ c : ℝ) (w h : C(UnitAddCircle, ℝ)) (n : ℕ) :
    cycleIntegral κ w (c • h) n = c * cycleIntegral κ w h n := by
  unfold cycleIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [lastCycle, markedCycle, Fin.prod_univ_castSucc, Finset.prod_mul_distrib, smul_eq_mul,
    mul_left_comm, mul_assoc, mul_comm]

theorem adjacent_trace_cancellation (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    mixedTrace κ hκ (n + 1) (toSobolev (-1) q) (-(toSobolev (-1) (q.spatialDeriv 3))) =
      mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) q.nonlinearKdV) := by
  have hz := mixedTrace_spatialDeriv_zero κ hκ q (n + 1)
  rw [mixedTrace_eq_cycleIntegral] at hz
  have hreal := Complex.ofReal_eq_zero.mp hz
  have hr := cycle_adjacent_recurrence κ hκ q n
  rw [hreal, mul_zero, sub_zero, ← neg_one_smul ℝ (q.spatialDeriv 3).toContinuousMap, cycle_smul,
    neg_one_mul] at hr
  rw [mixed_neg, mixedTrace_eq_cycleIntegral, mixedTrace_eq_cycleIntegral, ← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  change _ = cycleIntegral κ _ ((6 : ℝ) • _) n
  rw [cycle_smul]
  exact hr

private theorem cycle_add (κ : ℝ) (hκ : 0 < κ) (w f g : C(UnitAddCircle, ℝ)) (n : ℕ) :
    cycleIntegral κ w (f + g) n = cycleIntegral κ w f n + cycleIntegral κ w g n := by
  unfold cycleIntegral
  have hi (v : C(UnitAddCircle, ℝ)) : Integrable (lastCycle κ w v n) (torusProduct (n + 2)) :=
    markedCycle_integrable κ hκ _ _
  rw [← integral_add (hi f) (hi g)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [lastCycle, markedCycle, Fin.prod_univ_castSucc, Finset.prod_mul_distrib, mul_add]

private theorem velocity_trace_split (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) q.kdvVelocity) =
      mixedTrace κ hκ n (toSobolev (-1) q) (-(toSobolev (-1) (q.spatialDeriv 3))) +
      mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) q.nonlinearKdV) := by
  rw [mixed_neg, mixedTrace_eq_cycleIntegral, mixedTrace_eq_cycleIntegral, mixedTrace_eq_cycleIntegral]
  change (cycleIntegral κ _ (-(q.spatialDeriv 3).toContinuousMap + q.nonlinearKdV.toContinuousMap) n : ℂ) = _
  rw [cycle_add κ hκ, ← neg_one_smul ℝ (q.spatialDeriv 3).toContinuousMap, cycle_smul, neg_one_mul]
  push_cast
  rfl

theorem bracketSum_terminal (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) : bracketSum κ hκ q n =
    (-1 : ℂ) ^ (n + 2) * mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) q.nonlinearKdV) := by
  induction n with
  | zero => simp [bracketSum, velocity_trace_split, mixedTrace_degree_two_third_zero]
  | succ n ih =>
    change (∑ k ∈ Finset.range ((n + 1) + 1), _) = _
    rw [Finset.sum_range_succ]
    change bracketSum κ hκ q n + _ = _
    rw [ih, velocity_trace_split, adjacent_trace_cancellation]
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    ring

theorem bracketSum_bound (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) : ‖bracketSum κ hκ q n‖ ≤
    ‖sandwichHS κ hκ (toSobolev (-1) q)‖ ^ (n + 1) * ‖sandwichHS κ hκ (toSobolev (-1) q.nonlinearKdV)‖ := by
  rw [bracketSum_terminal]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  let C := sandwichHS κ hκ (toSobolev (-1) q)
  let D := sandwichHS κ hκ (toSobolev (-1) q.nonlinearKdV)
  let b := fourierBasis (T := (1 : ℝ))
  refine (norm_trace_tcPowMul_le b C D n).trans ?_
  calc
    ‖C‖ * ‖D‖ * ‖toOperator b C‖ ^ n ≤ ‖C‖ * ‖D‖ * ‖C‖ ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_toOperator_le b C) n) (by positivity)
    _ = ‖C‖ ^ (n + 1) * ‖D‖ := by ring

theorem bracketSum_tendsto_zero (κ : ℝ) (hκ : 0 < κ) (q : Profile) : toSobolev (-1) q ∈ alphaDomain κ hκ →
    Tendsto (bracketSum κ hκ q) atTop (𝓝 0) := by
  intro hm
  let r := ‖sandwichHS κ hκ (toSobolev (-1) q)‖
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r from norm_nonneg _) hm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (bracketSum_bound κ hκ q)
  simpa using (hp.comp (tendsto_add_atTop_nat 1)).mul_const ‖sandwichHS κ hκ (toSobolev (-1) q.nonlinearKdV)‖

theorem alpha_bracket_zero (κ : ℝ) (hκ : 0 < κ) (q : Profile) : toSobolev (-1) q ∈ alphaDomain κ hκ →
    fderiv ℝ (alpha κ hκ) (toSobolev (-1) q) (toSobolev (-1) q.kdvVelocity) = 0 := by
  intro hm
  have hs := alpha_fderiv_trace_hasSum κ hκ (toSobolev (-1) q) (toSobolev (-1) q.kdvVelocity) hm
  exact Complex.ofReal_eq_zero.mp (tendsto_nhds_unique (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (bracketSum_tendsto_zero κ hκ q hm))

private theorem velocity_eq (q v : Profile) (hv : ∀ x : ℝ, v.pullback x = -(q.spatialDeriv 3).pullback x +
    6 * q.pullback x * (q.spatialDeriv 1).pullback x) : v = q.kdvVelocity := by
  have he : v.toContinuousMap = q.kdvVelocity.toContinuousMap := by
    ext z
    induction z using QuotientAddGroup.induction_on with
    | _ x =>
      change v.pullback x = -(q.spatialDeriv 3).pullback x + 6 * (q.pullback x * (q.spatialDeriv 1).pullback x)
      rw [hv, mul_assoc]
  exact (show Function.Injective Profile.toContinuousMap by
    intro a b e
    cases a
    cases b
    cases e
    rfl) he

theorem alpha_conserved_on_domain : ∀ (κ : ℝ) (hκ : 0 < κ) (I : Set ℝ), Convex ℝ I → 0 ∈ I →
    ∀ q : ℝ → Profile, IsPeriodicSolution q → (∀ t ∈ I, toSobolev (-1) (q t) ∈ alphaDomain κ hκ) →
      ∀ t ∈ I, alpha κ hκ (toSobolev (-1) (q t)) = alpha κ hκ (toSobolev (-1) (q 0)) := by
  intro κ hκ I hI h0 q hq hm t ht
  let f := fun s : ℝ => alpha κ hκ (toSobolev (-1) (q s))
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivAt f 0 s := by
    obtain ⟨v, hv, _, he⟩ := hq s
    have hid := velocity_eq (q s) v he
    rw [hid] at hv
    have ha := alpha_hasFDerivAt κ hκ (toSobolev (-1) (q s)) (hm s hs)
    have hz := alpha_bracket_zero κ hκ (q s) (hm s hs)
    rw [ha.fderiv] at hz
    simpa only [Function.comp_def, f, hz] using ha.comp_hasDerivAt s hv
  have hb := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℝ))
    (fun s hs => (hd s hs).hasDerivWithinAt) (C := 0) (fun _ _ => (norm_zero.le)) h0 ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))

theorem alpha_conserved_above_kappaStar : ∀ B : ℝ, 0 ≤ B → ∀ (κ : ℝ) (hκ : 0 < κ), kappaStar B ≤ κ →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, ‖toSobolev 0 u‖ ≤ B) →
      ∀ u ∈ Q, ∀ t : ℝ, alpha κ hκ (toSobolev (-1) (q u t)) = alpha κ hκ (toSobolev (-1) u) := by
  intro B hB κ hκ hk Q q hsol hinit hmass u hu t
  have hm (s : ℝ) : toSobolev (-1) (q u s) ∈ alphaDomain κ hκ :=
    (orbit_alpha_admissible B hB κ hκ hk Q q hsol hinit hmass (q u s) ⟨u, hu, s, rfl⟩).1
  simpa only [hinit u hu] using alpha_conserved_on_domain κ hκ Set.univ convex_univ (Set.mem_univ 0)
    (q u) (hsol u hu) (fun s _ => hm s) t (Set.mem_univ t)

end KdV.Stage5
