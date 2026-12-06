import KdVLean.HOneNorm
import KdVLean.Stage4.SourceNotation

/-! Fourier moments for the quadratic trace expansion in Stage 4. -/

open MeasureTheory

namespace KdV

/-- Plancherel identifies the physical derivative moment `Q_m` with its integrable
angular Fourier density for every natural order and every real Schwartz profile. -/
theorem stage4_moment_plancherel (m : ℕ) (q : SchwartzMap ℝ ℝ) :
    Integrable[Real.measurableSpace]
      (fun ξ : ℝ => ξ ^ (2 * m) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) volume ∧
    (∫ x : ℝ, (iteratedDeriv m (q : ℝ → ℝ) x) ^ 2) =
      ∫ ξ : ℝ, ξ ^ (2 * m) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
  induction m generalizing q with
  | zero =>
    simpa using And.intro (integrable_sq_fourier_real q) (integral_sq_fourier_real q).symm
  | succ m ih =>
    have moment (ξ : ℝ) :
        ξ ^ (2 * m) * ‖angularFourierSchwartz (schwartzComplexify (schwartz_deriv q)) ξ‖ ^ 2 =
          ξ ^ (2 * (m + 1)) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 := by
      rw [norm_sq_fourier_deriv_real, Nat.mul_succ, pow_add, mul_assoc]
    have hderiv : (schwartz_deriv q : ℝ → ℝ) = deriv (q : ℝ → ℝ) :=
      funext (schwartz_deriv_apply q)
    simpa [moment, iteratedDeriv_succ', hderiv] using ih (schwartz_deriv q)

open Stage4

/-- The rational moment density is nonnegative at every frequency. -/
theorem stage4_I_density_nonneg (n : ℕ) (κ : ℝ) (q : Profile) (ξ : ℝ) :
    0 ≤ ξ ^ (2*n) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2) := by
  exact div_nonneg (mul_nonneg ((even_two_mul n).pow_nonneg ξ) (sq_nonneg _)) (by positivity)

/-- A positive resolvent parameter bounds the quotient by an integrable Fourier moment. -/
theorem stage4_I_integrable (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    Integrable (fun ξ : ℝ => ξ ^ (2*n) * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) := by
  have hm := (stage4_moment_plancherel n q).1
  have hden : 0 < 4 * κ ^ 2 := by positivity
  apply (hm.div_const (4 * κ ^ 2)).mono'
  · exact (hm.aemeasurable.div ((continuous_id.pow 2).add continuous_const).measurable.aemeasurable).aestronglyMeasurable
  · apply ae_of_all
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (stage4_I_density_nonneg n κ q ξ)]
    exact div_le_div_of_nonneg_left (mul_nonneg ((even_two_mul n).pow_nonneg ξ) (sq_nonneg _)) hden (le_add_of_nonneg_left (sq_nonneg ξ))

/-- S4-01b, the successor form of the rational moment recursion. -/
theorem stage4_I_rec :
    ∀ (n : ℕ) (κ : ℝ), 0 < κ → ∀ q : Profile, I (n+1) κ q = Q n q - 4*κ^2*I n κ q := by
  intro n κ hκ q
  apply eq_sub_of_add_eq
  rw [Stage4.I, Stage4.I, Stage4.Q, (stage4_moment_plancherel n q).2,
    ← integral_const_mul, ← integral_add (stage4_I_integrable (n+1) κ hκ q)
      ((stage4_I_integrable n κ hκ q).const_mul _)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  have hden : 0 < ξ ^ 2 + 4 * κ ^ 2 := by positivity
  dsimp only
  rw [Nat.mul_succ, pow_add]
  field_simp [hden.ne']


/-- Iterating the successor recurrence, retaining the zero-order integral. -/
private theorem stage4_I_iterate (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile) :
    I n κ q = (∑ j ∈ Finset.range n, (-4*κ^2)^(n-1-j) * Q j q) +
      (-4*κ^2)^n * I 0 κ q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : (∑ j ∈ Finset.range n, (-4*κ^2)^(n-j) * Q j q) =
        (-4*κ^2) * ∑ j ∈ Finset.range n, (-4*κ^2)^(n-1-j) * Q j q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn := Finset.mem_range.mp hj
      rw [show n-j = n-1-j+1 by omega, pow_succ]
      ring
    rw [stage4_I_rec n κ hκ q, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hshift, pow_succ (-4*κ^2) n]
    ring

private theorem sign_power_cancel (d : ℝ) (n : ℕ) :
    (-d^2)^n * (-1)^n = d^(2*n) := by
  rw [← mul_pow, neg_mul_neg, mul_one, ← pow_mul]

/-- Coefficient obtained when solving the finite recursion for the quadratic term. -/
private theorem quadratic_coefficient (d : ℝ) (hd : d ≠ 0) {j n : ℕ} (hj : j < n) (x : ℝ) :
    (d*(-d^2)^n) * ((-1)^j*x / d^(2*j+3)) = -((-d^2)^(n-1-j) * x) := by
  let k := n-1-j
  have hn : n = k + (j+1) := by dsimp [k]; omega
  calc
    _ = d*(-d^2)^k*((-d^2)^j*(-1)^j)*(-d^2)*x / (d^(2*j)*d^3) := by
      conv_lhs => rw [hn, pow_add, pow_succ (-d^2) j, pow_add d (2*j) 3]
      ring
    _ = _ := by rw [sign_power_cancel]; field_simp; ring

private theorem quadratic_last_coefficient (d : ℝ) (hd : d ≠ 0) (n : ℕ) (x : ℝ) :
    (d*(-d^2)^n) * ((-1)^n*x / d^(2*n+1)) = x := by
  rw [pow_succ d (2*n)]
  calc
    _ = d * ((-d^2)^n * (-1)^n) * x / (d^(2*n)*d) := by ring
    _ = _ := by rw [sign_power_cancel]; field_simp

/-- S4-01c: finite quadratic and signed expansions of the rational moment. -/
theorem stage4_quadratic_finite :
    ∀ (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (q : Profile),
      alphaTerm κ hκ 0 (schwartzToHMinusOne q) =
        (∑ j ∈ Finset.range n, (-1:ℝ)^j * Q j q / (2*κ)^(2*j+3)) +
        (-1:ℝ)^n * I n κ q / (2*κ)^(2*n+1) ∧
      (schwartzToHMinusOne q ∈ alphaDomain κ hκ →
        I n κ q = (∑ j ∈ Finset.range n, (-4*κ^2)^(n-1-j)*Q j q) +
          2*κ*(-4*κ^2)^n*(alpha κ hκ (schwartzToHMinusOne q) - N κ hκ q)) := by
  intro n κ hκ q
  have hzero : I 0 κ q = κ * ‖A κ hκ (schwartzToHMinusOne q)‖ ^ 2 := by
    simpa only [I, spectralEnergy, Nat.mul_zero, pow_zero, one_mul] using
      spectralEnergy_eq_mul_hsNorm_sq κ hκ q
  have hit := stage4_I_iterate n κ hκ q
  constructor
  · have hd : 2*κ ≠ 0 := by positivity
    have ha : -(2*κ)^2 = -4*κ^2 := by ring
    have hbase : alphaTerm κ hκ 0 (schwartzToHMinusOne q) = I 0 κ q / (2*κ) := by
      rw [alphaTerm_zero, hzero]
      field_simp
    rw [hbase]
    apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero n (neg_ne_zero.mpr (pow_ne_zero 2 hd))))
    rw [mul_add, Finset.mul_sum, quadratic_last_coefficient _ hd]
    have hsum := Finset.sum_congr (s₁ := Finset.range n) rfl fun j hj =>
      quadratic_coefficient (2*κ) hd (Finset.mem_range.mp hj) (Q j q)
    rw [hsum, Finset.sum_neg_distrib, ha]
    calc
      _ = (-4*κ^2)^n * I 0 κ q := by field_simp
      _ = _ := by linarith only [hit]
  · intro hdom
    have hN := alpha_sub_quadratic_eq_tsum κ hκ (schwartzToHMinusOne q) hdom
    change alpha κ hκ (schwartzToHMinusOne q) - ‖A κ hκ (schwartzToHMinusOne q)‖^2 / 2 =
      N κ hκ q at hN
    rw [← hN]
    calc
      _ = _ := hit
      _ = _ := by rw [hzero]; ring

end KdV
