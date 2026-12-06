import KdVLean.Stage5.UniformRemainder
import KdVLean.Stage5.Spectral

/-! Counting-sum fractional and integer detectors for the shifted periodic Fourier norm. -/

noncomputable section
open MeasureTheory Set
namespace KdV.Stage5

/-- Shifted squared Fourier mass strictly above angular frequency R. -/
def tail4 (s R : ℝ) (q : Profile) := (toSobolev s q).shiftedTail R

def smallTails (s : ℝ) (Q : Set Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ q ∈ Q, tail4 s r q < ε

/-- Integrate only the spectral parameter; spatial frequencies remain discrete. -/
def fractionalEnergy (n : ℕ) (s K : ℝ) (q : Profile) : ℝ :=
  ∫ κ : ℝ in Ioi K, κ^(1+2*(s-n))*spectralI n κ q

theorem tail4_hasSum : ∀ (s R : ℝ) (q : Profile),
    HasSum (fun j : ℤ => if R < |frequency j| then (4+frequency j^2)^s*‖q.coeff j‖^2 else 0) (tail4 s R q) := by
  intro s R q
  have h := (norm4_series s q).summable.indicator {j : ℤ | R < |frequency j|}
  have he : tail4 s R q = ∑' j : ℤ, if R < |frequency j| then (4+frequency j^2)^s*‖q.coeff j‖^2 else 0 := by
    simp only [tail4, Sobolev.shiftedTail, Sobolev.shiftedMass, physicalCoeff_toSobolev]
  rw [he]
  exact h.hasSum

private theorem mass_series (q : Profile) : HasSum (fun j : ℤ => ‖q.coeff j‖^2) (‖toSobolev 0 q‖^2) := by
  simpa only [norm4_zero, Real.rpow_zero, one_mul] using norm4_series 0 q

private theorem split_mass (s R L C A : ℝ) (q : Profile) (f : ℝ → ℝ)
    (hL : 0 ≤ L) (hs : HasSum (fun j => f (frequency j)*‖q.coeff j‖^2) A)
    (hupper : ∀ x, f x ≤ C*(4+x^2)^s) (hlow : ∀ x, |x| ≤ R → f x ≤ L) :
    A ≤ L*‖toSobolev 0 q‖^2 + C*tail4 s R q := by
  apply hasSum_le _ hs (((mass_series q).mul_left L).add ((tail4_hasSum s R q).mul_left C))
  intro j
  by_cases hj : R < |frequency j|
  · simp only [ite_eq_left hj]
    exact (mul_le_mul_of_nonneg_right (hupper _) (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact le_add_of_nonneg_left (mul_nonneg hL (sq_nonneg _)))
  · simpa only [ite_eq_right hj, mul_zero, add_zero] using
      mul_le_mul_of_nonneg_right (hlow _ (le_of_not_gt hj)) (sq_nonneg ‖q.coeff j‖)

theorem norm4_low_tail : ∀ (s K : ℝ), 0 ≤ s → ∀ q : Profile, norm4 s q ^ 2 ≤ (4+K^2)^s*‖toSobolev 0 q‖^2 + tail4 s K q := by
  intro s K hs q
  have hlow (x : ℝ) (hx : |x| ≤ K) : (4+x^2)^s ≤ (4+K^2)^s := by
    have hsq : x^2 ≤ K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    exact Real.rpow_le_rpow (by positivity) (by linarith) hs
  simpa only [one_mul] using split_mass s K ((4+K^2)^s) 1 _ q (fun x => (4+x^2)^s)
    (by positivity) (norm4_series s q) (fun _ => by simp) hlow

theorem fractional_integrated_detectors : ∀ (n : ℕ), 1 ≤ n → ∀ s : ℝ, (n : ℝ)-1 < s → s < n →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ q : Profile,
      c*tail4 s K q ≤ fractionalEnergy n s K q ∧ fractionalEnergy n s K q ≤ C*norm4 s q^2 ∧
      ∀ R : ℝ, 0 ≤ R → fractionalEnergy n s K q ≤
        R^(2*n)/(8*((n : ℝ)-s))*K^(-2*((n : ℝ)-s))*‖toSobolev 0 q‖^2 + C*tail4 s R q := by
  intro n hn s hlo hhi
  obtain ⟨c,C,hc,hC,hd⟩ := fractional_detector_bounds n hn s hlo hhi
  refine ⟨c,C,hc,hC,?_⟩
  intro K hK q
  have hkp : 0 < K := zero_lt_one.trans_le hK
  have he (x : ℝ) : fractionalDetector n s K x = x^(2*n)*negativeSobolevMultiplier (s-n) K x := by
    simp only [fractionalDetector, negativeSobolevMultiplier, negativeSobolevKernel,
      show 1-2*(n:ℝ)+2*s=1+2*(s-n) by ring]
  have hu : HasSum (fun j : ℤ => fractionalDetector n s K (frequency j)*‖q.coeff j‖^2)
      (fractionalEnergy n s K q) := by
    simpa only [he, mul_right_comm, fractionalEnergy] using (spectralI_integral_hasSum n (s-n) K q (by linarith) hkp).2
  refine ⟨hasSum_le ?_ ((tail4_hasSum s K q).mul_left c) hu,
    hasSum_le ?_ hu ((norm4_series s q).mul_left C), ?_⟩
  · intro j
    have h := mul_le_mul_of_nonneg_right (hd K hK (frequency j)).1 (sq_nonneg ‖q.coeff j‖)
    by_cases hj : K < |frequency j| <;> simpa [hj, mul_assoc] using h
  · intro j
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hd K hK (frequency j)).2.1 (sq_nonneg ‖q.coeff j‖)
  · intro R hR
    apply split_mass s R _ C _ q _ (by have := sub_pos.mpr hhi; positivity) hu
    · exact fun x => (hd K hK x).2.1
    · exact fun x hx => (hd K hK x).2.2 R hR hx

theorem integer_integrated_detector : ∀ (n : ℕ), 1 ≤ n → ∀ K : ℝ, 1 ≤ K → ∀ q : Profile,
    tail4 ((n-1 : ℕ) : ℝ) K q ≤ (5 : ℝ)^n * spectralI n K q ∧
    ∀ R : ℝ, 0 ≤ R → spectralI n K q ≤ R^(2*n)/(4*K^2)*‖toSobolev 0 q‖^2 + tail4 ((n-1 : ℕ) : ℝ) R q := by
  intro n hn K hK q
  let s : ℝ := ((n-1 : ℕ) : ℝ)
  let f := fun x : ℝ => x^(2*n)/(x^2+4*K^2)
  have hf : HasSum (fun j => f (frequency j)*‖q.coeff j‖^2) (spectralI n K q) := by
    simpa only [f, spectralI, div_mul_eq_mul_div] using (spectralI_summable n K q (zero_lt_one.trans_le hK)).hasSum
  have hd := integer_detector_bounds n hn K hK
  refine ⟨hasSum_le ?_ (tail4_hasSum s K q) (hf.mul_left _), ?_⟩
  · intro j
    have h := mul_le_mul_of_nonneg_right (hd (frequency j)).1 (sq_nonneg ‖q.coeff j‖)
    by_cases hj : K < |frequency j| <;> simpa [s, f, hj, mul_assoc] using h
  · intro R hR
    have hlow (x : ℝ) (hx : |x| ≤ R) : f x ≤ R^(2*n)/(4*K^2) := by
      apply div_le_div₀ (pow_nonneg hR _)
        (by simpa only [pow_abs_two_mul] using pow_le_pow_left₀ (abs_nonneg _) hx (2*n)) (by positivity)
        (le_add_of_nonneg_left (sq_nonneg x))
    have h := split_mass s R (R^(2*n)/(4*K^2)) 1 _ q f (by positivity) hf (fun x => ?_) hlow
    · simpa only [one_mul] using h
    · simpa only [one_mul, s, Real.rpow_natCast] using (hd x).2

end KdV.Stage5
