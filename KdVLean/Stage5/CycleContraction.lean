import KdVLean.Stage5.CycleMeasure
import KdVLean.Stage5.TraceTranslation
import KdVLean.Stage5.QuadraticCancellation

/-! Contraction of the two incident periodic Green kernels in a mixed trace. -/

noncomputable section
open MeasureTheory KdV.OperatorIdeals
namespace KdV.Stage5

/-- Real cycle of degree n+2, with the distinguished weight at the final vertex. -/
def lastCycle (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) : (Fin (n + 2) → UnitAddCircle) → ℝ :=
  markedCycle κ (fun _ => false) (Fin.snoc (fun _ : Fin (n + 1) => q) h)

/-- The Haar integral with the distinguished final vertex. -/
def cycleIntegral (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) : ℝ :=
  ∫ x, lastCycle κ q h n x ∂torusProduct (n + 2)

/-- Only the last-to-first Green kernel is differentiated. -/
def closingMarked (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) : (Fin (n + 2) → UnitAddCircle) → ℝ :=
  markedCycle κ (fun i => decide (i = Fin.last (n + 1))) (fun _ => q)

/-- Only the penultimate-to-last Green kernel is differentiated. -/
private def incomingMarked (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) : (Fin (n + 2) → UnitAddCircle) → ℝ :=
  markedCycle κ (fun i => decide (finRotate (n + 2) i = Fin.last (n + 1))) (fun _ => q)

private theorem marked_rotate (κ : ℝ) {ℓ : ℕ} (d : Fin ℓ → Bool) (p : Fin ℓ → C(UnitAddCircle, ℝ))
    (x : Fin ℓ → UnitAddCircle) :
    markedCycle κ (fun i => d (finRotate ℓ i)) (fun i => p (finRotate ℓ i)) (fun i => x (finRotate ℓ i)) =
      markedCycle κ d p x :=
  Equiv.prod_comp (finRotate ℓ) (fun i =>
    (if d i then greenSlope κ (x i - x (finRotate ℓ i)) else greenValue κ (x i - x (finRotate ℓ i))) * p i (x i))

private theorem real_cycle_first (κ : ℝ) (hκ : 0 < κ) (q h : Profile) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    greenCycle κ q.complexWeight h.complexWeight n x =
      (markedCycle κ (fun _ => false) (Fin.cons h.toContinuousMap (fun _ : Fin (n + 1) => q.toContinuousMap)) x : ℂ) := by
  have hc (z : UnitAddCircle) : (greenValue κ z : ℂ) = periodicGreen κ z :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (periodicGreen_real κ hκ z)).symm
  simp only [greenCycle, markedCycle, Bool.false_eq_true, ite_false, Complex.ofReal_prod, Complex.ofReal_mul, hc]
  apply Finset.prod_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => simp [Profile.complexWeight, mul_comm]
  | succ j => simp [Profile.complexWeight, mul_comm]

theorem mixedTrace_eq_cycleIntegral (κ : ℝ) (hκ : 0 < κ) (q h : Profile) (n : ℕ) :
    mixedTrace κ hκ n (toSobolev (-1) q) (toSobolev (-1) h) = (cycleIntegral κ q.toContinuousMap h.toContinuousMap n : ℂ) := by
  let p : Fin (n + 2) → C(UnitAddCircle, ℝ) := Fin.cons h.toContinuousMap (fun _ => q.toContinuousMap)
  have hr := periodic_cycle_relabel (lastCycle κ q.toContinuousMap h.toContinuousMap n) (finRotate (n + 2))
  have he (x : Fin (n + 2) → UnitAddCircle) :
      lastCycle κ q.toContinuousMap h.toContinuousMap n (fun i => x (finRotate (n + 2) i)) =
        markedCycle κ (fun _ => false) p x := by
    simpa only [lastCycle, Fin.snoc_eq_cons_rotate, p] using marked_rotate κ (fun _ => false) p x
  rw [periodic_mixed_trace]
  simp_rw [real_cycle_first κ hκ]
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (by simpa only [he, p, cycleIntegral] using hr)

private theorem last_expansion (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    lastCycle κ q h n x =
      (∏ i : Fin (n + 1), greenValue κ (x i.castSucc - x i.succ) * q (x i.castSucc)) *
        greenValue κ (x (Fin.last (n + 1)) - x 0) * h (x (Fin.last (n + 1))) := by
  simp [lastCycle, markedCycle, Fin.prod_univ_castSucc, Finset.prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]

private theorem closing_expansion (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    closingMarked κ q n x =
      (∏ i : Fin (n + 1), greenValue κ (x i.castSucc - x i.succ)) *
        greenSlope κ (x (Fin.last (n + 1)) - x 0) * ∏ i, q (x i) := by
  simp [closingMarked, markedCycle, Finset.prod_mul_distrib, Fin.prod_univ_castSucc, mul_comm, mul_left_comm, mul_assoc]

private theorem extra_integrable (κ : ℝ) (hκ : 0 < κ) {ℓ : ℕ} (d : Fin ℓ → Bool) (q r : C(UnitAddCircle, ℝ)) (i : Fin ℓ) :
    Integrable (fun x => markedCycle κ d (fun _ => q) x * r (x i)) (torusProduct ℓ) := by
  exact (markedCycle_integrable κ hκ d (fun _ => q)).mul_bdd
    (r.continuous.comp (continuous_apply i)).aestronglyMeasurable (ae_of_all _ fun x => r.norm_coe_le_norm (x i))

private theorem homogeneous (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) :
    lastCycle κ q q n = markedCycle κ (fun _ => false) (fun _ => q) := by
  have hw : (Fin.snoc (fun _ : Fin (n + 1) => q) q : Fin (n + 2) → C(UnitAddCircle, ℝ)) = fun _ => q := by
    funext i
    cases i using Fin.lastCases <;> simp
  simp only [lastCycle, hw]

private theorem last_extra (κ : ℝ) (q r : C(UnitAddCircle, ℝ)) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    lastCycle κ q q n x * r (x (Fin.last (n + 1))) = lastCycle κ q (q * r) n x := by
  simp only [last_expansion, ContinuousMap.mul_apply]
  ring

private theorem first_extra (κ : ℝ) (q r : C(UnitAddCircle, ℝ)) (n : ℕ) :
    (∫ x, lastCycle κ q q n x * r (x 0) ∂torusProduct (n + 2)) = cycleIntegral κ q (q * r) n := by
  have hr := periodic_cycle_relabel (fun x => lastCycle κ q q n x * r (x (Fin.last (n + 1)))) (finRotate (n + 2))
  have hrot (x : Fin (n + 2) → UnitAddCircle) : lastCycle κ q q n (fun i => x (finRotate (n + 2) i)) = lastCycle κ q q n x := by
    rw [homogeneous]
    exact marked_rotate κ (fun _ => false) (fun _ => q) x
  simpa only [hrot, finRotate_last, last_extra, cycleIntegral] using hr

private theorem cycleNeZero (n : ℕ) : NeZero (n + 2) := inferInstance

theorem cycle_profile_endpoints : ∀ (κ : ℝ), 0 < κ → ∀ (q : Profile) (n : ℕ),
    (∫ x, lastCycle κ q.toContinuousMap q.toContinuousMap n x *
      ((q.spatialDeriv 1).toContinuousMap (x (Fin.last (n + 1))) +
        (q.spatialDeriv 1).toContinuousMap (x (@OfNat.ofNat (Fin (n + 2)) (nat_lit 0) (@Fin.instOfNat _ (cycleNeZero n) (nat_lit 0)))))
        ∂torusProduct (n + 2)) =
      2 * cycleIntegral κ q.toContinuousMap (q.toContinuousMap * (q.spatialDeriv 1).toContinuousMap) n := by
  intro κ hκ q n
  let w := q.toContinuousMap
  let r := (q.spatialDeriv 1).toContinuousMap
  have hi (i : Fin (n + 2)) : Integrable (fun x => lastCycle κ w w n x * r (x i)) (torusProduct (n + 2)) := by
    simpa only [homogeneous] using extra_integrable κ hκ (fun _ => false) w r i
  change (∫ x, lastCycle κ w w n x * (r (x (Fin.last (n + 1))) + r (x 0)) ∂torusProduct (n + 2)) = _
  simp_rw [mul_add]
  rw [integral_add (hi _) (hi _), first_extra]
  simp only [last_extra, cycleIntegral, w, r, two_mul]

private theorem closing_reverse (κ : ℝ) (hκ : 0 < κ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (x : Fin (n + 2) → UnitAddCircle) :
    closingMarked κ q n (fun i => x i.rev) = -closingMarked κ q n x := by
  have hg (i : Fin (n + 1)) : greenValue κ (x i.rev.succ - x i.rev.castSucc) = greenValue κ (x i.rev.castSucc - x i.rev.succ) := by
    simpa only [greenValue, neg_sub] using congrArg Complex.re (periodicGreen_even κ hκ (x i.rev.castSucc - x i.rev.succ))
  have hchain : (∏ i : Fin (n + 1), greenValue κ (x i.castSucc.rev - x i.succ.rev)) =
      ∏ i : Fin (n + 1), greenValue κ (x i.castSucc - x i.succ) := by
    simp_rw [Fin.rev_castSucc, Fin.rev_succ, hg]
    exact Equiv.prod_comp Fin.revPerm (fun i => greenValue κ (x i.castSucc - x i.succ))
  have hp : (∏ i : Fin (n + 2), q (x i.rev)) = ∏ i, q (x i) := Equiv.prod_comp Fin.revPerm (fun i => q (x i))
  have hs : greenSlope κ (x 0 - x (Fin.last (n + 1))) = -greenSlope κ (x (Fin.last (n + 1)) - x 0) := by
    simpa only [neg_sub] using greenSlope_odd κ hκ (x (Fin.last (n + 1)) - x 0)
  simp only [closing_expansion, hchain, Fin.rev_last, Fin.rev_zero, hp, hs]
  ring

private def J (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) : ℝ :=
  ∫ x, closingMarked κ q n x * q (x (Fin.last (n + 1))) ∂torusProduct (n + 2)

private theorem closing_first (κ : ℝ) (hκ : 0 < κ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) :
    (∫ x, closingMarked κ q n x * q (x 0) ∂torusProduct (n + 2)) = -J κ q n := by
  have hr := periodic_cycle_relabel (fun x => closingMarked κ q n x * q (x (Fin.last (n + 1)))) Fin.revPerm
  simp [closing_reverse κ hκ, neg_mul, integral_neg] at hr
  simpa [J] using congrArg Neg.neg hr

private theorem incoming_last (κ : ℝ) (hκ : 0 < κ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) :
    (∫ x, incomingMarked κ q n x * q (x (Fin.last (n + 1))) ∂torusProduct (n + 2)) = -J κ q n := by
  have hrot (x : Fin (n + 2) → UnitAddCircle) : incomingMarked κ q n (fun i => x (finRotate (n + 2) i)) = closingMarked κ q n x :=
    marked_rotate κ (fun i => decide (i = Fin.last (n + 1))) (fun _ => q) x
  have hr := periodic_cycle_relabel (fun x => incomingMarked κ q n x * q (x (Fin.last (n + 1)))) (finRotate (n + 2))
  simpa only [hrot, finRotate_last, closing_first κ hκ] using hr.symm

private def chainWeight (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) : ℝ :=
  (∏ i : Fin n, greenValue κ (v i.castSucc - v i.succ)) * ∏ i, q (v i)

private theorem last_snoc (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) (a : UnitAddCircle) :
    lastCycle κ q h n (Fin.snoc v a) = chainWeight κ q n v * greenValue κ (v (Fin.last n) - a) *
      greenValue κ (a - v 0) * h a := by
  simp [last_expansion, chainWeight, Fin.prod_univ_castSucc, -Fin.castSucc_succ, Fin.succ_castSucc,
    Finset.prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]

private theorem closing_snoc (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) (a : UnitAddCircle) :
    closingMarked κ q n (Fin.snoc v a) = chainWeight κ q n v * greenValue κ (v (Fin.last n) - a) *
      greenSlope κ (a - v 0) * q a := by
  simp [closing_expansion, chainWeight, Fin.prod_univ_castSucc, -Fin.castSucc_succ, Fin.succ_castSucc,
    mul_assoc, mul_comm, mul_left_comm]

private theorem incoming_snoc (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) (a : UnitAddCircle) :
    incomingMarked κ q n (Fin.snoc v a) = chainWeight κ q n v * greenSlope κ (v (Fin.last n) - a) *
      greenValue κ (a - v 0) * q a := by
  simp [incomingMarked, markedCycle, chainWeight, Fin.prod_univ_castSucc, -Fin.castSucc_succ, Fin.succ_castSucc,
    Finset.prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]

private theorem integral_balance (κ : ℝ) (hκ : 0 < κ) (q : Profile) (n : ℕ) :
    2 * cycleIntegral κ q.toContinuousMap (q.toContinuousMap * (q.spatialDeriv 1).toContinuousMap) n +
      2 * J κ q.toContinuousMap n = 0 := by
  let w := q.toContinuousMap
  let r := (q.spatialDeriv 1).toContinuousMap
  let L := Fin.last (n + 1)
  let F := fun x : Fin (n + 2) → UnitAddCircle => 2 * lastCycle κ w (w * r) n x -
    incomingMarked κ w n x * w (x L) + closingMarked κ w n x * w (x L)
  have ht := (markedCycle_integrable κ hκ (fun _ => false) (Fin.snoc (fun _ : Fin (n + 1) => w) (w * r))).const_mul (2 : ℝ)
  have hi := extra_integrable κ hκ (fun i => decide (finRotate (n + 2) i = L)) w w L
  have hc := extra_integrable κ hκ (fun i => decide (i = L)) w w L
  change Integrable (fun x => 2 * lastCycle κ w (w * r) n x) (torusProduct (n + 2)) at ht
  change Integrable (fun x => incomingMarked κ w n x * w (x L)) (torusProduct (n + 2)) at hi
  change Integrable (fun x => closingMarked κ w n x * w (x L)) (torusProduct (n + 2)) at hc
  have hf : Integrable F (torusProduct (n + 2)) := (ht.sub hi).add hc
  have hz (v : Fin (n + 1) → UnitAddCircle) :
      (∫ a, F (Fin.snoc v a) ∂AddCircle.haarAddCircle) = 0 := by
    have he (a : UnitAddCircle) : F (Fin.snoc v a) = chainWeight κ w n v *
        (2 * w a * r a * greenPair κ (v (Fin.last n)) (v 0) a -
          w a ^ 2 * greenSlope κ (v (Fin.last n) - a) * greenValue κ (a - v 0) +
          w a ^ 2 * greenValue κ (v (Fin.last n) - a) * greenSlope κ (a - v 0)) := by
      simp only [F, last_snoc, incoming_snoc, closing_snoc, L, Fin.snoc_last, ContinuousMap.mul_apply, greenPair]
      ring
    simp_rw [he, integral_const_mul]
    rw [periodic_square_vertex_ibp κ hκ q, mul_zero]
  have hzero := periodic_cycle_coordinate_inner (n + 1) L F hf
  simp only [L, Fin.insertNth_last, hz, integral_zero] at hzero
  change (∫ x, 2 * lastCycle κ w (w * r) n x - incomingMarked κ w n x * w (x L) +
      closingMarked κ w n x * w (x L) ∂torusProduct (n + 2)) = 0 at hzero
  have hsub : Integrable (fun x => 2 * lastCycle κ w (w * r) n x - incomingMarked κ w n x * w (x L)) (torusProduct (n + 2)) := ht.sub hi
  rw [integral_add hsub hc, integral_sub ht hi, integral_const_mul] at hzero
  dsimp only [L] at hzero
  rw [incoming_last κ hκ] at hzero
  change 2 * cycleIntegral κ w (w * r) n - -J κ w n + J κ w n = 0 at hzero
  linarith only [hzero]

theorem cycle_slope_endpoints : ∀ (κ : ℝ), 0 < κ → ∀ (q : Profile) (n : ℕ),
    (∫ x, 2 * closingMarked κ q.toContinuousMap n x *
      (q.toContinuousMap (x (@OfNat.ofNat (Fin (n + 2)) (nat_lit 0) (@Fin.instOfNat _ (cycleNeZero n) (nat_lit 0)))) -
        q.toContinuousMap (x (Fin.last (n + 1))))
      ∂torusProduct (n + 2)) =
      4 * cycleIntegral κ q.toContinuousMap (q.toContinuousMap * (q.spatialDeriv 1).toContinuousMap) n := by
  intro κ hκ q n
  let w := q.toContinuousMap
  let L := Fin.last (n + 1)
  have hi (i : Fin (n + 2)) : Integrable (fun x => closingMarked κ w n x * w (x i)) (torusProduct (n + 2)) :=
    extra_integrable κ hκ (fun j => decide (j = L)) w w i
  have hsplit : (∫ x, 2 * closingMarked κ w n x * (w (x 0) - w (x L)) ∂torusProduct (n + 2)) =
      2 * (∫ x, closingMarked κ w n x * w (x 0) ∂torusProduct (n + 2)) - 2 * J κ w n := by
    simpa only [mul_sub, mul_assoc, integral_const_mul, J, L] using integral_sub ((hi 0).const_mul 2) ((hi L).const_mul 2)
  change (∫ x, 2 * closingMarked κ w n x * (w (x 0) - w (x L)) ∂torusProduct (n + 2)) = _
  rw [hsplit, closing_first κ hκ]
  have h := integral_balance κ hκ q n
  dsimp only [w]
  linarith only [h]

private def slice (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) : ℝ :=
  ∫ a, lastCycle κ q h n (Fin.snoc v a) ∂AddCircle.haarAddCircle

private theorem slice_integrable (κ : ℝ) (hκ : 0 < κ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) :
    Integrable (slice κ q h n) (torusProduct (n + 1)) := by
  let i := Fin.last (n + 1)
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => AddCircle.haarAddCircle (T := (1 : ℝ))) i).symm
  have hf : Integrable (lastCycle κ q h n) (torusProduct (n + 2)) := markedCycle_integrable κ hκ _ _
  have hi := hm.integrable_comp_of_integrable hf
  change Integrable (fun v => ∫ a, lastCycle κ q h n (Fin.snoc v a) ∂AddCircle.haarAddCircle) (torusProduct (n + 1))
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.comp_def, i] using hi.integral_prod_right

private theorem integrate_slice (κ : ℝ) (hκ : 0 < κ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) :
    cycleIntegral κ q h n = ∫ v, slice κ q h n v ∂torusProduct (n + 1) := by
  have hf : Integrable (lastCycle κ q h n) (torusProduct (n + 2)) := markedCycle_integrable κ hκ _ _
  simpa [cycleIntegral, slice] using periodic_cycle_coordinate_inner (n + 1) (Fin.last _) _ hf

private theorem slice_pair (κ : ℝ) (q h : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 1) → UnitAddCircle) :
    slice κ q h n v = chainWeight κ q n v * ∫ a, h a * greenPair κ (v (Fin.last n)) (v 0) a ∂AddCircle.haarAddCircle := by
  unfold slice
  simp_rw [last_snoc]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by unfold greenPair; ring

private theorem seal_chain (κ : ℝ) (q : C(UnitAddCircle, ℝ)) (n : ℕ) (v : Fin (n + 2) → UnitAddCircle) :
    chainWeight κ q (n + 1) v * greenValue κ (v (Fin.last (n + 1)) - v 0) = lastCycle κ q q n v ∧
    chainWeight κ q (n + 1) v * greenSlope κ (v (Fin.last (n + 1)) - v 0) = closingMarked κ q n v := by
  constructor
  · simp [last_expansion, chainWeight, Fin.prod_univ_castSucc, Finset.prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]
  · simp [closing_expansion, chainWeight, mul_assoc, mul_comm]

theorem cycle_adjacent_recurrence : ∀ (κ : ℝ), 0 < κ → ∀ (q : Profile) (n : ℕ),
    cycleIntegral κ q.toContinuousMap (-(q.spatialDeriv 3).toContinuousMap) (n + 1) =
      6 * cycleIntegral κ q.toContinuousMap (q.toContinuousMap * (q.spatialDeriv 1).toContinuousMap) n -
      4 * κ ^ 2 * cycleIntegral κ q.toContinuousMap (q.spatialDeriv 1).toContinuousMap (n + 1) := by
  intro κ hκ q n
  let w := q.toContinuousMap
  let r := (q.spatialDeriv 1).toContinuousMap
  let h := -(q.spatialDeriv 3).toContinuousMap
  let L := Fin.last (n + 1)
  let P := fun x : Fin (n + 2) → UnitAddCircle => lastCycle κ w w n x * (r (x L) + r (x 0))
  let D := fun x : Fin (n + 2) → UnitAddCircle => 2 * closingMarked κ w n x * (w (x 0) - w (x L))
  have he : slice κ w h (n + 1) =ᵐ[torusProduct (n + 2)] fun x =>
      -(4 * κ ^ 2) * slice κ w r (n + 1) x + P x + D x := by
    filter_upwards [periodic_coordinate_diagonal_null L 0 (Fin.ne_of_val_ne (by simp [L]))] with x hne
    have jump := periodic_kernel_jump κ hκ q (x L) (x 0) hne
    obtain ⟨hg, hd⟩ := seal_chain κ w n x
    simp only [slice_pair, h, ContinuousMap.neg_apply, P, D]
    rw [jump, ← hg, ← hd]
    dsimp only [r, w, L]
    ring
  have hsi := (slice_integrable κ hκ w r (n + 1)).const_mul (-(4 * κ ^ 2))
  have hP (i : Fin (n + 2)) : Integrable (fun x => lastCycle κ w w n x * r (x i)) (torusProduct (n + 2)) := by
    simpa only [homogeneous] using extra_integrable κ hκ (fun _ => false) w r i
  have hp : Integrable P (torusProduct (n + 2)) := by simpa only [P, mul_add, Pi.add_def] using (hP L).add (hP 0)
  have hD (i : Fin (n + 2)) : Integrable (fun x => closingMarked κ w n x * w (x i)) (torusProduct (n + 2)) :=
    extra_integrable κ hκ (fun j => decide (j = L)) w w i
  have hd : Integrable D (torusProduct (n + 2)) := by
    simpa only [D, mul_sub, mul_assoc, Pi.sub_def] using ((hD 0).const_mul (2 : ℝ)).sub ((hD L).const_mul 2)
  have hsP : Integrable (fun x => -(4 * κ ^ 2) * slice κ w r (n + 1) x + P x) (torusProduct (n + 2)) := hsi.add hp
  have hi := integral_congr_ae he
  rw [integral_add hsP hd, integral_add hsi hp, integral_const_mul] at hi
  have hpc : (∫ x, P x ∂torusProduct (n + 2)) = 2 * cycleIntegral κ w (w * r) n := cycle_profile_endpoints κ hκ q n
  have hdc : (∫ x, D x ∂torusProduct (n + 2)) = 4 * cycleIntegral κ w (w * r) n := cycle_slope_endpoints κ hκ q n
  rw [hpc, hdc, ← integrate_slice κ hκ, ← integrate_slice κ hκ] at hi
  change cycleIntegral κ w h (n + 1) = 6 * cycleIntegral κ w (w * r) n - 4 * κ ^ 2 * cycleIntegral κ w r (n + 1)
  linarith only [hi]

end KdV.Stage5
