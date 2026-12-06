import KdVLean.HOneNorm

/-! The integer endpoint uses a single resolvent parameter. -/
noncomputable section
open MeasureTheory Set

namespace KdV

private theorem integerDetect_high (m : ℕ) (K ξ : ℝ) (hK : 1 ≤ K) (hξ : K ≤ |ξ|) :
    (ξ^2+4)^m ≤ 5^(m+1) * (ξ^(2*(m+1))/(ξ^2+4*K^2)) := by
  have hs : K^2 ≤ ξ^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (by linarith : 0 ≤ K) (abs_nonneg ξ)).mpr hξ
  have hone : 1 ≤ ξ^2 := by nlinarith [sq_nonneg (K-1)]
  have hden : 0 < ξ^2+4*K^2 := by nlinarith [sq_nonneg K]
  rw [← mul_div_assoc, le_div_iff₀ hden]
  calc
    _ ≤ (5*ξ^2)^m * (5*ξ^2) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith) m) (by linarith) hden.le (by positivity)
    _ = _ := by rw [← pow_succ, mul_pow, pow_mul]

private theorem integerDetect_upper (m : ℕ) (K ξ : ℝ) (hK : 1 ≤ K) :
    ξ^(2*(m+1))/(ξ^2+4*K^2) ≤ (ξ^2+4)^m := by
  have hKpos : 0 < K := by linarith
  have hden : 0 < ξ^2 + 4*K^2 := by positivity
  rw [div_le_iff₀ hden, pow_mul, pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (by linarith) m)
    (by nlinarith [sq_nonneg K]) (sq_nonneg _) (by positivity)

private theorem integerDetect_low (n : ℕ) (K R ξ : ℝ) (hK : 1 ≤ K) (hξ : |ξ| ≤ R) :
    ξ^(2*n)/(ξ^2+4*K^2) ≤ R^(2*n)/(4*K^2) := by
  have hKpos : 0 < K := by linarith
  have hR : 0 ≤ R := (abs_nonneg ξ).trans hξ
  apply div_le_div₀ (by positivity : 0 ≤ R^(2*n))
    (by simpa only [pow_abs_two_mul] using pow_le_pow_left₀ (abs_nonneg ξ) hξ (2*n))
    (by positivity) (by nlinarith [sq_nonneg ξ])

private theorem integerDetect_low_mass (n : ℕ) (K R : ℝ) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (q : SchwartzMap ℝ ℝ) (B₀ : ℝ) (hq : (∫ x : ℝ, q x ^ 2) ≤ B₀^2) :
    (∫ ξ : ℝ in {ξ : ℝ | |ξ| ≤ R}, ξ^(2*n) / (ξ^2 + 4*K^2) *
      ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2) ≤ R^(2*n)/(4*K^2)*B₀^2 := by
  let f : ℝ → ℝ := fun ξ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2
  let w : ℝ → ℝ := fun ξ => ξ^(2*n)/(ξ^2+4*K^2)
  let c := R^(2*n)/(4*K^2)
  let S := {ξ : ℝ | |ξ| ≤ R}
  have hm : MeasurableSet S := by dsimp [S]; measurability
  have hf : Integrable f := integrable_sq_fourier_real q
  have hfmeas : Measurable f :=
    ((angularFourierSchwartz (schwartzComplexify q)).continuous.norm.pow 2).measurable
  have hwmeas : Measurable w := by unfold w; fun_prop
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hf0 (ξ : ℝ) : 0 ≤ f ξ := sq_nonneg _
  have hw0 (ξ : ℝ) : 0 ≤ w ξ := by
    exact div_nonneg ((even_two_mul n).pow_nonneg ξ) (by positivity)
  have hbound (ξ : ℝ) (hξ : ξ ∈ S) : w ξ * f ξ ≤ c * f ξ :=
    mul_le_mul_of_nonneg_right (integerDetect_low n K R ξ hK hξ) (hf0 ξ)
  have hi : IntegrableOn (fun ξ => w ξ * f ξ) S :=
    (hf.const_mul c).integrableOn.mono_nonneg (hwmeas.mul hfmeas).aestronglyMeasurable
      (ae_of_all _ (fun ξ => mul_nonneg (hw0 ξ) (hf0 ξ))) ((ae_restrict_mem hm).mono hbound)
  calc
    _ ≤ ∫ ξ in S, c * f ξ := setIntegral_mono_on hi (hf.const_mul c).integrableOn hm hbound
    _ ≤ ∫ ξ, c * f ξ := setIntegral_le_integral (hf.const_mul c)
      (ae_of_all _ fun ξ => mul_nonneg hc (hf0 ξ))
    _ = c * (∫ x : ℝ, q x ^ 2) := by rw [integral_const_mul, show (∫ ξ, f ξ) = _ from integral_sq_fourier_real q]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hc

/-- The upper, high-frequency and low-frequency integer cutoff comparisons. -/
theorem stage4_integer_detect :
  ∀ (n : ℕ), 1 ≤ n → ∀ (K : ℝ), 1 ≤ K →
    (∀ ξ : ℝ,
      (K ≤ |ξ| → (ξ ^ 2 + 4) ^ (n - 1) ≤
        5 ^ n * (ξ ^ (2*n) / (ξ ^ 2 + 4*K^2))) ∧
      ξ ^ (2*n) / (ξ ^ 2 + 4*K^2) ≤ (ξ ^ 2 + 4) ^ (n - 1)) ∧
    ∀ R : ℝ, 0 ≤ R →
      (∀ ξ : ℝ, |ξ| ≤ R → ξ ^ (2*n) / (ξ ^ 2 + 4*K^2) ≤ R ^ (2*n) / (4*K^2)) ∧
      ∀ (q : SchwartzMap ℝ ℝ) (B₀ : ℝ), (∫ x : ℝ, q x ^ 2) ≤ B₀^2 →
        (∫ ξ : ℝ in {ξ : ℝ | |ξ| ≤ R}, ξ ^ (2*n) / (ξ ^ 2 + 4*K^2) *
          ‖angularFourierSchwartz (schwartzComplexify q) ξ‖^2) ≤
        R^(2*n) / (4*K^2) * B₀^2 := by
  intro n hn K hK
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    intro ξ
    exact ⟨integerDetect_high m K ξ hK, integerDetect_upper m K ξ hK⟩
  · intro R hR
    exact ⟨fun ξ hξ => integerDetect_low n K R ξ hK hξ,
      fun q B₀ hq => integerDetect_low_mass n K R hK hR q B₀ hq⟩

end KdV
