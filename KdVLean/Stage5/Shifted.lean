import KdVLean.Stage5.Translation
import KdVLean.Stage4.WeightConversion

/-! The shifted periodic Sobolev norm and its comparison with the standard norm. -/

noncomputable section
namespace KdV.Stage5

/-- Shifted squared mass of a single physical Fourier coefficient. -/
def Sobolev.shiftedMass {s : ℝ} (u : Sobolev s) (j : ℤ) : ℝ :=
  (4 + frequency j ^ 2) ^ s * ‖physicalCoeff s j u.val‖ ^ 2

/-- Squared shifted norm at any real order. -/
def Sobolev.shiftedNormSq {s : ℝ} (u : Sobolev s) : ℝ := ∑' j, u.shiftedMass j

/-- Squared shifted mass at angular frequencies strictly above R. -/
def Sobolev.shiftedTail {s : ℝ} (u : Sobolev s) (R : ℝ) : ℝ :=
  ∑' j : ℤ, if R < |frequency j| then u.shiftedMass j else 0

def Sobolev.ShiftedUniformTailDecay {s : ℝ} (F : Set (Sobolev s)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ u ∈ F, u.shiftedTail r < ε

def Sobolev.ShiftedSpatialEquicontinuous {s : ℝ} (F : Set (Sobolev s)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ →
    Real.sqrt (u.translate h - u).shiftedNormSq < ε

/-- Recover the original complex Fourier coefficient from the smooth embedding. -/
theorem physicalCoeff_toSobolev (s : ℝ) (q : Profile) (j : ℤ) :
    physicalCoeff s j (toSobolev s q).val = q.coeff j :=
  inv_smul_smul₀ (Real.rpow_pos_of_pos (by positivity) (s / 2) : 0 < standardWeight s j).ne' _

private theorem coordinate_mass (s : ℝ) (u : Sobolev s) (j : ℤ) :
    (1 + frequency j ^ 2) ^ s * ‖physicalCoeff s j u.val‖ ^ 2 = ‖u.val j‖ ^ 2 := by
  have hw : 0 < standardWeight s j := Real.rpow_pos_of_pos (by positivity) _
  have hsq : standardWeight s j ^ 2 = (1 + frequency j ^ 2) ^ s := by
    rw [standardWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hc : standardWeight s j • physicalCoeff s j u.val = u.val j := smul_inv_smul₀ hw.ne' _
  have hn : standardWeight s j * ‖physicalCoeff s j u.val‖ = ‖u.val j‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hw] using congrArg norm hc
  rw [← hsq, ← mul_pow, hn]

private theorem mode_compare (s : ℝ) (u : Sobolev s) (j : ℤ) :
    min 1 ((4 : ℝ) ^ s) * ‖u.val j‖ ^ 2 ≤ u.shiftedMass j ∧
    u.shiftedMass j ≤ max 1 ((4 : ℝ) ^ s) * ‖u.val j‖ ^ 2 := by
  have h := Stage4.WeightConversion.weight s (frequency j)
  rw [add_comm (frequency j ^ 2) 4] at h
  simpa only [Sobolev.shiftedMass, mul_assoc, coordinate_mass] using And.intro
    (mul_le_mul_of_nonneg_right h.1 (sq_nonneg ‖physicalCoeff s j u.val‖))
    (mul_le_mul_of_nonneg_right h.2 (sq_nonneg ‖physicalCoeff s j u.val‖))

private theorem summable_coordinates (s : ℝ) (u : Sobolev s) :
    Summable (fun j : ℤ => ‖u.val j‖ ^ 2) := by
  simpa using ((lp.memℓp u.val).summable (by norm_num))

private theorem shiftedMass_nonneg (s : ℝ) (u : Sobolev s) (j : ℤ) : 0 ≤ u.shiftedMass j := by
  unfold Sobolev.shiftedMass
  positivity

/-- The shifted squared Fourier series converges for every real Sobolev vector. -/
theorem shiftedMass_summable (s : ℝ) (u : Sobolev s) : Summable u.shiftedMass :=
  ((summable_coordinates s u).mul_left (max 1 ((4 : ℝ) ^ s))).of_nonneg_of_le
    (shiftedMass_nonneg s u) (fun j => (mode_compare s u j).2)

private theorem restricted_compare (s : ℝ) (u : Sobolev s) (S : Set ℤ) :
    min 1 ((4 : ℝ) ^ s) * (∑' j, S.indicator (fun k => ‖u.val k‖ ^ 2) j) ≤
        ∑' j, S.indicator u.shiftedMass j ∧
    (∑' j, S.indicator u.shiftedMass j) ≤
        max 1 ((4 : ℝ) ^ s) * (∑' j, S.indicator (fun k => ‖u.val k‖ ^ 2) j) := by
  have ha := (summable_coordinates s u).indicator S
  have hb := (shiftedMass_summable s u).indicator S
  have hmode (j : ℤ) : min 1 ((4 : ℝ) ^ s) * S.indicator (fun k => ‖u.val k‖ ^ 2) j ≤ S.indicator u.shiftedMass j ∧
      S.indicator u.shiftedMass j ≤ max 1 ((4 : ℝ) ^ s) * S.indicator (fun k => ‖u.val k‖ ^ 2) j := by
    by_cases hj : j ∈ S
    · simpa only [Set.indicator_of_mem hj] using mode_compare s u j
    · simp [Set.indicator_of_notMem hj]
  simpa only [tsum_mul_left] using And.intro
    ((ha.mul_left _).tsum_le_tsum (fun j => (hmode j).1) hb)
    (hb.tsum_le_tsum (fun j => (hmode j).2) (ha.mul_left _))

/-- The standard and shifted squared Sobolev norms, including all difference vectors. -/
theorem shiftedNormSq_compare (s : ℝ) (u : Sobolev s) :
    min 1 ((4 : ℝ) ^ s) * ‖u‖ ^ 2 ≤ u.shiftedNormSq ∧
    u.shiftedNormSq ≤ max 1 ((4 : ℝ) ^ s) * ‖u‖ ^ 2 := by
  have hn : ‖u‖ ^ 2 = ∑' j : ℤ, ‖u.val j‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num) u.val
  simpa only [Set.indicator_univ, hn, Sobolev.shiftedNormSq] using restricted_compare s u Set.univ

/-- The same sharp comparison on every strict high-frequency tail. -/
theorem shiftedTail_compare (s : ℝ) (u : Sobolev s) (R : ℝ) :
    min 1 ((4 : ℝ) ^ s) * u.tail R ≤ u.shiftedTail R ∧
    u.shiftedTail R ≤ max 1 ((4 : ℝ) ^ s) * u.tail R := by
  simpa only [Sobolev.tail, Sobolev.shiftedTail, Set.indicator, Set.mem_ofPred_eq] using
    restricted_compare s u {j | R < |frequency j|}

/-- A standard radius M yields the shifted radius 2ˢ M for nonnegative s. -/
theorem shifted_initial_radius (s M : ℝ) (u : Sobolev s) : 0 ≤ s → ‖u‖ ≤ M →
    Real.sqrt u.shiftedNormSq ≤ (2 : ℝ) ^ s * M := by
  intro hs hM
  have hfour : (1 : ℝ) ≤ 4 ^ s := Real.one_le_rpow (by norm_num) hs
  have hpow : ((2 : ℝ) ^ s) ^ 2 = 4 ^ s := by rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h := (shiftedNormSq_compare s u).2
  rw [max_eq_right hfour] at h
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by simpa only [mul_pow, hpow] using h⟩ :
    Real.sqrt u.shiftedNormSq ≤ (2 : ℝ) ^ s * ‖u‖).trans (mul_le_mul_of_nonneg_left hM (by positivity))

private theorem sqrt_compare (s : ℝ) (u : Sobolev s) :
    Real.sqrt (min 1 ((4 : ℝ) ^ s)) * ‖u‖ ≤ Real.sqrt u.shiftedNormSq ∧
    Real.sqrt u.shiftedNormSq ≤ Real.sqrt (max 1 ((4 : ℝ) ^ s)) * ‖u‖ := by
  have h := shiftedNormSq_compare s u
  have hlo : 0 ≤ min 1 ((4 : ℝ) ^ s) := le_min (by norm_num) (by positivity)
  have hhi : 0 ≤ max 1 ((4 : ℝ) ^ s) := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  simpa only [Real.sqrt_mul hlo, Real.sqrt_mul hhi, Real.sqrt_sq (norm_nonneg _)] using
    And.intro (Real.sqrt_le_sqrt h.1) (Real.sqrt_le_sqrt h.2)

private theorem small_iff_of_compare {ι : Type*} (P : Set ι → Prop) (hP : Monotone P)
    (x y : ι → ℝ) (L H : ℝ) (hL : 0 < L) (hH : 0 < H)
    (h : ∀ i, L * x i ≤ y i ∧ y i ≤ H * x i) :
    (∀ ε : ℝ, 0 < ε → P {i | x i < ε}) ↔ (∀ ε : ℝ, 0 < ε → P {i | y i < ε}) := by
  constructor
  · intro hx ε hε
    refine hP (b := {i | y i < ε}) (a := {i | x i < ε / H}) ?_ (hx _ (div_pos hε hH))
    exact fun i hi => (h i).2.trans_lt (by simpa only [mul_comm H] using (lt_div_iff₀ hH).mp hi)
  · intro hy ε hε
    refine hP (b := {i | x i < ε}) (a := {i | y i < L * ε}) ?_ (hy _ (mul_pos hL hε))
    exact fun i hi => (mul_lt_mul_iff_right₀ hL).mp ((h i).1.trans_lt hi)

/-- Translation equicontinuity is equivalent to uniform strict tails for the shifted norm. -/
theorem shifted_spatialEquicontinuous_iff_uniformTailDecay (s : ℝ) (F : Set (Sobolev s)) :
    (∃ B : ℝ, ∀ u ∈ F, Real.sqrt u.shiftedNormSq ≤ B) →
      (Sobolev.ShiftedSpatialEquicontinuous F ↔ Sobolev.ShiftedUniformTailDecay F) := by
  rintro ⟨B, hb⟩
  let L := min 1 ((4 : ℝ) ^ s)
  let H := max 1 ((4 : ℝ) ^ s)
  have hL : 0 < L := lt_min (by norm_num) (by positivity)
  have hH : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  have hbound (u : Sobolev s) (hu : u ∈ F) : ‖u‖ ≤ B / Real.sqrt L :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr (by simpa only [mul_comm ‖u‖] using ((sqrt_compare s u).1.trans (hb u hu)))
  let phases (A : Set (ℝ × Sobolev s)) := ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ h : ℝ, |h| < δ → (h, u) ∈ A
  have hm : Monotone phases := fun _ _ hsub ⟨δ, hδ, hh⟩ => ⟨δ, hδ, fun u hu h hlt => hsub (hh u hu h hlt)⟩
  have heq : Sobolev.SpatialEquicontinuous F ↔ Sobolev.ShiftedSpatialEquicontinuous F :=
    small_iff_of_compare phases hm (fun i => ‖i.2.translate i.1 - i.2‖)
      (fun i => Real.sqrt (i.2.translate i.1 - i.2).shiftedNormSq) _ _ (Real.sqrt_pos.mpr hL)
      (Real.sqrt_pos.mpr hH) (fun i => sqrt_compare s (i.2.translate i.1 - i.2))
  let tails (A : Set (ℝ × Sobolev s)) := ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ u ∈ F, (r, u) ∈ A
  have ht : Monotone tails := fun _ _ hsub ⟨R, hR, hh⟩ => ⟨R, hR, fun r hr u hu => hsub (hh r hr u hu)⟩
  have heqt : Sobolev.UniformTailDecay F ↔ Sobolev.ShiftedUniformTailDecay F :=
    small_iff_of_compare tails ht (fun i => i.2.tail i.1) (fun i => i.2.shiftedTail i.1)
      L H hL hH (fun i => shiftedTail_compare s i.2 i.1)
  exact heq.symm.trans ((sobolev_spatialEquicontinuous_iff_uniformTailDecay s F ⟨_, hbound⟩).trans heqt)

/-- Unweighting a coordinate recovers the physical summand of the standard norm. -/
theorem physicalCoeff_weighted_norm_sq (s : ℝ) (u : Sobolev s) (j : ℤ) :
    (1 + frequency j ^ 2) ^ s * ‖physicalCoeff s j u.val‖ ^ 2 = ‖u.val j‖ ^ 2 :=
  coordinate_mass s u j

end KdV.Stage5
