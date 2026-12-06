import KdVLean.Stage5.Solution
import KdVLean.Stage4.IntervalTranslationAverage

/-! Translation differences and frequency tails on the period-one circle. -/

noncomputable section
open Set MeasureTheory
namespace KdV.Stage5

private abbrev mass (s : ℝ) (q : Profile) (j : ℤ) : ℝ :=
  (1 + frequency j ^ 2) ^ s * ‖q.coeff j‖ ^ 2

private theorem mass_nonneg (s : ℝ) (q : Profile) (j : ℤ) : 0 ≤ mass s q j := by
  unfold mass
  positivity

private theorem phase_summable (g : ℤ → ℝ) (hg : Summable g) (hn : ∀ j, 0 ≤ g j) (h : ℝ) :
    Summable (fun j => translationPhaseSq h (frequency j) * g j) :=
  (hg.mul_left 4).of_nonneg_of_le (fun j => mul_nonneg (translationPhaseSq_nonneg _ _) (hn j))
    (fun j => mul_le_mul_of_nonneg_right (translationPhaseSq_le_four _ _) (hn j))

private theorem translate_norm (s : ℝ) (q : Profile) (h : ℝ) :
    ‖toSobolev s (q.translate h) - toSobolev s q‖ ^ 2 =
      ∑' j, translationPhaseSq h (frequency j) * mass s q j := by
  rw [norm_sub_toSobolev_sq]
  apply tsum_congr
  intro j
  rw [fourierCoeff_translate, ← sub_one_mul]
  simp only [translationPhaseSq, mass, norm_mul, mul_pow, Complex.ofReal_mul]
  ring_nf

private abbrev high (R : ℝ) (g : ℤ → ℝ) (j : ℤ) : ℝ := if R < |frequency j| then g j else 0

private theorem high_summable (g : ℤ → ℝ) (hg : Summable g) (R : ℝ) :
    Summable (high R g) := hg.indicator _

private theorem phase_sum_upper (g : ℤ → ℝ) (hg : Summable g) (hn : ∀ j, 0 ≤ g j)
    (h R : ℝ) :
    (∑' j, translationPhaseSq h (frequency j) * g j) ≤
      h ^ 2 * R ^ 2 * (∑' j, g j) + 4 * (∑' j, high R g j) := by
  have htail := high_summable g hg R
  have hpoint (j : ℤ) : translationPhaseSq h (frequency j) * g j ≤
      h ^ 2 * R ^ 2 * g j + 4 * high R g j := by
    by_cases hj : R < |frequency j|
    · simpa [high, hj] using
        (mul_le_mul_of_nonneg_right (translationPhaseSq_le_four _ _) (hn j)).trans
          (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg R)) (hn j)))
    · have hsq := pow_le_pow_left₀ (abs_nonneg (frequency j)) (le_of_not_gt hj) 2
      simpa [high, hj] using
        mul_le_mul_of_nonneg_right ((translationPhaseSq_le_mul_sq h (frequency j)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using hsq) (sq_nonneg h))) (hn j)
  have htotal := (phase_summable g hg hn h).tsum_le_tsum hpoint
    ((hg.mul_left (h ^ 2 * R ^ 2)).add (htail.mul_left 4))
  simpa only [Summable.tsum_add (hg.mul_left _) (htail.mul_left _), tsum_mul_left] using htotal

/-- Split the translation multiplier at the angular-frequency cutoff. -/
theorem translation_upper (s : ℝ) (q : Profile) (h R : ℝ) : 0 ≤ R →
    ‖toSobolev s (q.translate h) - toSobolev s q‖ ^ 2 ≤
      h ^ 2 * R ^ 2 * ‖toSobolev s q‖ ^ 2 + 4 * standardTail s R q := fun _ => by
  simpa only [translate_norm, norm_toSobolev_sq, high, mass, standardTail] using
    phase_sum_upper (mass s q) (smooth_weighted_summable q s) (mass_nonneg s q) h R

private theorem tail_le_of_phase_bound (g : ℤ → ℝ) (hg : Summable g) (hn : ∀ j, 0 ≤ g j)
    (a R E : ℝ) (ha : 0 < a) (hR : 2 / a ≤ R)
    (hb : ∀ h ∈ Icc 0 a, (∑' j, translationPhaseSq h (frequency j) * g j) ≤ E) :
    (∑' j, high R g j) ≤ E := by
  have hc (j : ℤ) : Continuous (fun h : ℝ => translationPhaseSq h (frequency j) * g j) :=
    (continuous_translationPhaseSq.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hdet (j : ℤ) : a * high R g j ≤ ∫ h in (0 : ℝ)..a, translationPhaseSq h (frequency j) * g j := by
    by_cases hj : R < |frequency j|
    · have hscalar := (le_div_iff₀ ha).mp (stage4_translation_interval_detect a (frequency j) ha (hR.trans hj.le))
      simpa [high, hj, intervalIntegral.integral_mul_const] using
        mul_le_mul_of_nonneg_right hscalar (hn j)
    · simpa [high, hj] using intervalIntegral.integral_nonneg ha.le
        (fun h _ => mul_nonneg (translationPhaseSq_nonneg h (frequency j)) (hn j))
  apply Real.tsum_le_of_sum_le (fun j => by unfold high; split <;> simp [hn])
  intro t
  have hi := Finset.sum_le_sum (s := t) (fun j _ => hdet j)
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable 0 a)] at hi
  have hsum (h : ℝ) : (∑ j ∈ t, translationPhaseSq h (frequency j) * g j) ≤
      ∑' j, translationPhaseSq h (frequency j) * g j :=
    (phase_summable g hg hn h).sum_le_tsum t (fun j _ => mul_nonneg (translationPhaseSq_nonneg _ _) (hn j))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha.le
    ((continuous_finsetSum t (fun j _ => hc j)).intervalIntegrable 0 a)
    (intervalIntegrable_const (c := E)) (fun h hh => (hsum h).trans (hb h hh))
  have hbound := hi.trans hmono
  simpa [intervalIntegral.integral_const, ha] using hbound

private theorem phase_tail_iff {ι : Type*} (F : Set ι) (g : ι → ℤ → ℝ)
    (hg : ∀ u, Summable (g u)) (hn : ∀ u j, 0 ≤ g u j)
    (B : ℝ) (hb : ∀ u ∈ F, (∑' j, g u j) ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ →
      (∑' j, translationPhaseSq h (frequency j) * g u j) < ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ u ∈ F,
      (∑' j, high r (g u) j) < ε) := by
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, hsmall⟩ := H (ε / 2) (half_pos hε)
    let a := δ / 2
    have ha : 0 < a := half_pos hδ
    refine ⟨2 / a, (by positivity), fun r hr u hu => ?_⟩
    refine (tail_le_of_phase_bound (g u) (hg u) (hn u) a r (ε / 2) ha hr ?_).trans_lt (half_lt_self hε)
    intro h hh
    exact (hsmall u hu h (by rw [abs_of_nonneg hh.1]; exact hh.2.trans_lt (half_lt_self hδ))).le
  · intro H ε hε
    obtain ⟨R, hR, htail⟩ := H (ε / 8) (by positivity)
    have hc : ContinuousAt (fun h : ℝ => h ^ 2 * R ^ 2 * B) 0 := by fun_prop
    obtain ⟨δ, hδ, hlow⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun u hu h hh => ?_⟩
    have hd : dist h 0 < δ := by simpa [Real.dist_eq] using hh
    have hlow' : h ^ 2 * R ^ 2 * B < ε / 2 :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hlow hd)
    have hupper := phase_sum_upper (g u) (hg u) (hn u) h R
    have hbase := mul_le_mul_of_nonneg_left (hb u hu) (mul_nonneg (sq_nonneg h) (sq_nonneg R))
    linarith only [hupper, hbase, hlow', htail R le_rfl u hu]

private theorem uniform_small_iff_sq {ι : Type*} (F : Set ι) (d : ι → ℝ → ℝ) (hd : ∀ u h, 0 ≤ d u h) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ → d u h < ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ → d u h ^ 2 < ε) := by
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, hsmall⟩ := H (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    exact ⟨δ, hδ, fun u hu h hh => ((sq_lt_sq₀ (hd u h) (Real.sqrt_nonneg ε)).2
      (hsmall u hu h hh)).trans_eq (Real.sq_sqrt hε.le)⟩
  · intro H ε hε
    obtain ⟨δ, hδ, hsmall⟩ := H (ε ^ 2) (sq_pos_of_pos hε)
    exact ⟨δ, hδ, fun u hu h hh => (sq_lt_sq₀ (hd u h) hε.le).1 (hsmall u hu h hh)⟩

/-- For bounded smooth families, uniform standard Fourier tails characterize translation equicontinuity. -/
theorem spatialEquicontinuous_iff_uniformTailDecay (s : ℝ) (F : Set Profile) :
    (∃ B : ℝ, ∀ q ∈ F, ‖toSobolev s q‖ ≤ B) → (SpatialEquicontinuous s F ↔ UniformTailDecay s F) := by
  rintro ⟨B, hb⟩
  have hbase (u : Profile) (hu : u ∈ F) : (∑' j, mass s u j) ≤ B ^ 2 := by
    simpa only [norm_toSobolev_sq, mass] using pow_le_pow_left₀ (norm_nonneg _) (hb u hu) 2
  have hphase := phase_tail_iff F (mass s) (fun u => smooth_weighted_summable u s)
    (mass_nonneg s) (B ^ 2) hbase
  have hsquare := uniform_small_iff_sq F (fun u h => ‖toSobolev s (u.translate h) - toSobolev s u‖)
    (fun _ _ => norm_nonneg _)
  simp only [translate_norm] at hsquare
  exact hsquare.trans hphase

private def shiftPhase (h : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (((h * frequency j : ℝ) : ℂ) * Complex.I)

private theorem norm_shiftPhase (h : ℝ) (j : ℤ) : ‖shiftPhase h j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem shiftPhase_neg (h : ℝ) (j : ℤ) :
    shiftPhase h (-j) = (starRingEnd ℂ) (shiftPhase h j) := by
  simp [shiftPhase, frequency, ← Complex.exp_conj, map_ofNat]

private def shiftCoordinates (h : ℝ) (u : FourierCoordinates) : FourierCoordinates :=
  ⟨fun j => shiftPhase h j * u j, memℓp_gen (by
    simpa only [norm_mul, norm_shiftPhase, one_mul] using
      ((lp.memℓp u).summable (by norm_num)))⟩

private theorem shifted_physical (s h : ℝ) (u : FourierCoordinates) (j : ℤ) :
    physicalCoeff s j (shiftCoordinates h u) = shiftPhase h j * physicalCoeff s j u := by
  change (standardWeight s j)⁻¹ • (shiftPhase h j * u j) = shiftPhase h j * ((standardWeight s j)⁻¹ • u j)
  simp [Complex.real_smul, mul_left_comm]

private theorem physical_neg (s : ℝ) (u : Sobolev s) (j : ℤ) :
    physicalCoeff s (-j) u.val = (starRingEnd ℂ) (physicalCoeff s j u.val) := by
  have hu : u.val ∈ realFourierSubspace s := u.property
  exact sub_eq_zero.mp ((ClosedSubmodule.mem_iInf.mp hu) j)

/-- Translation on the entire real Hˢ space, by its unimodular Fourier multiplier. -/
def Sobolev.translate {s : ℝ} (u : Sobolev s) (h : ℝ) : Sobolev s :=
  ⟨shiftCoordinates h u.val, ClosedSubmodule.mem_iInf.mpr (fun j => by
    change physicalCoeff s (-j) (shiftCoordinates h u.val) -
      Complex.conjCLE (physicalCoeff s j (shiftCoordinates h u.val)) = 0
    simp only [shifted_physical, shiftPhase_neg, physical_neg, Complex.conjCLE_apply,
      map_mul, sub_self])⟩

/-- A vector is stored in weighted coordinates, so its squared coordinate norm already contains the standard weight. -/
def Sobolev.tail {s : ℝ} (u : Sobolev s) (R : ℝ) : ℝ :=
  ∑' j : ℤ, if R < |frequency j| then ‖u.val j‖ ^ 2 else 0

def Sobolev.UniformTailDecay {s : ℝ} (F : Set (Sobolev s)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ u ∈ F, u.tail r < ε

def Sobolev.SpatialEquicontinuous {s : ℝ} (F : Set (Sobolev s)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ →
    ‖u.translate h - u‖ < ε

/-- The smooth and Hilbert-space translations agree under the Fourier embedding. -/
theorem toSobolev_translate (s : ℝ) (q : Profile) (h : ℝ) :
    toSobolev s (q.translate h) = (toSobolev s q).translate h := by
  apply Subtype.ext
  apply lp.ext
  funext j
  change standardWeight s j • (q.translate h).coeff j = shiftPhase h j * (standardWeight s j • q.coeff j)
  rw [fourierCoeff_translate]
  simp [shiftPhase, Complex.real_smul, mul_left_comm, mul_comm, mul_assoc]

/-- The strict tail of a smooth embedded vector has exactly the manuscript's weight. -/
theorem toSobolev_tail (s R : ℝ) (q : Profile) :
    (toSobolev s q).tail R = standardTail s R q := by
  apply tsum_congr
  intro j
  change (if R < |frequency j| then ‖standardWeight s j • q.coeff j‖ ^ 2 else 0) = _
  have hw : 0 < standardWeight s j := Real.rpow_pos_of_pos (by positivity) _
  have hw2 : standardWeight s j ^ 2 = (1 + frequency j ^ 2) ^ s := by
    rw [standardWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hw, mul_pow, hw2]

private theorem coordinate_norm_sq {s : ℝ} (u : Sobolev s) :
    ‖u‖ ^ 2 = ∑' j : ℤ, ‖u.val j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) u.val

private theorem coordinate_summable {s : ℝ} (u : Sobolev s) :
    Summable (fun j : ℤ => ‖u.val j‖ ^ 2) := by
  simpa using ((lp.memℓp u.val).summable (by norm_num))

private theorem coordinate_translate_sq {s : ℝ} (u : Sobolev s) (h : ℝ) :
    ‖u.translate h - u‖ ^ 2 = ∑' j : ℤ, translationPhaseSq h (frequency j) * ‖u.val j‖ ^ 2 := by
  rw [coordinate_norm_sq]
  apply tsum_congr
  intro j
  change ‖shiftPhase h j * u.val j - u.val j‖ ^ 2 = _
  rw [← sub_one_mul, norm_mul, mul_pow]
  rfl

/-- Translation bound for any vector of the real periodic Sobolev space. -/
theorem sobolev_translation_upper (s : ℝ) (u : Sobolev s) (h R : ℝ) : 0 ≤ R →
    ‖u.translate h - u‖ ^ 2 ≤ h ^ 2 * R ^ 2 * ‖u‖ ^ 2 + 4 * u.tail R := fun _ => by
  rw [coordinate_translate_sq, coordinate_norm_sq u]
  simpa only [Sobolev.tail, high] using
    phase_sum_upper (fun j => ‖u.val j‖ ^ 2) (coordinate_summable u) (fun j => sq_nonneg _) h R

/-- Uniform decay of high modes characterizes bounded translation-equicontinuous families in Hˢ. -/
theorem sobolev_spatialEquicontinuous_iff_uniformTailDecay (s : ℝ) (F : Set (Sobolev s)) :
    (∃ B : ℝ, ∀ u ∈ F, ‖u‖ ≤ B) →
      (Sobolev.SpatialEquicontinuous F ↔ Sobolev.UniformTailDecay F) := by
  rintro ⟨B, hb⟩
  have hbase (u : Sobolev s) (hu : u ∈ F) : (∑' j : ℤ, ‖u.val j‖ ^ 2) ≤ B ^ 2 := by
    simpa only [coordinate_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hb u hu) 2
  have hphase := phase_tail_iff F (fun (u : Sobolev s) j => ‖u.val j‖ ^ 2)
    coordinate_summable (fun u j => sq_nonneg _) (B ^ 2) hbase
  have hsquare := uniform_small_iff_sq F (fun u h => ‖u.translate h - u‖) (fun _ _ => norm_nonneg _)
  simp only [coordinate_translate_sq] at hsquare
  exact hsquare.trans hphase

end KdV.Stage5
