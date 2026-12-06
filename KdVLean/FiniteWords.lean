import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Finite noncommutative word coefficients

`W C D n m` is the source recurrence for the coefficient containing `m`
copies of `D` in degree `n`. The order of factors is preserved. Only the
scalar parameter commutes with the algebra elements.
-/

open scoped BigOperators

namespace KdV

variable {A : Type*} [Semiring A]

/-- The exact finite-word recurrence from the Stage 1 source. -/
def W (C D : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => W C D n 0 * C
  | n + 1, m + 1 => W C D n (m + 1) * C + W C D n m * D

@[simp]
theorem W_zero_zero (C D : A) : W C D 0 0 = 1 := rfl

@[simp]
theorem W_zero_succ (C D : A) (m : ℕ) : W C D 0 (m + 1) = 0 := rfl

@[simp]
theorem W_succ_zero (C D : A) (n : ℕ) : W C D (n + 1) 0 = W C D n 0 * C := rfl

@[simp]
theorem W_succ_succ (C D : A) (n m : ℕ) :
    W C D (n + 1) (m + 1) = W C D n (m + 1) * C + W C D n m * D := rfl

/-- The coefficient with no `D` factors is the ordered power of `C`. -/
@[simp]
theorem W_zero (C D : A) (n : ℕ) : W C D n 0 = C ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

/-- There are no words with more `D` factors than the total degree. -/
theorem W_eq_zero_of_lt (C D : A) {n m : ℕ} (h : n < m) : W C D n m = 0 := by
  induction n generalizing m with
  | zero => cases m <;> simp_all
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ m => simp [ih (Nat.lt_of_succ_lt h), ih (Nat.succ_lt_succ_iff.mp h)]

section ScalarExpansion

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 A]

/-- The finite noncommutative expansion with a central scalar parameter. -/
theorem pow_add_smul_eq_sum_W (C D : A) (ε : 𝕜) (n : ℕ) :
    (C + ε • D) ^ n = ∑ m ∈ Finset.range (n + 1), ε ^ m • W C D n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih,
      Finset.sum_range_succ' (fun m => ε ^ m • W C D (n + 1) m)]
    simp only [W_succ_succ, W_succ_zero, pow_zero, one_smul, smul_add,
      Finset.sum_add_distrib, mul_add]
    have hD : (∑ m ∈ Finset.range (n + 1), ε ^ m • W C D n m) * (ε • D) =
        ∑ m ∈ Finset.range (n + 1), ε ^ (m + 1) • (W C D n m * D) := by
      simp [Finset.sum_mul, Finset.smul_sum, pow_succ', smul_smul]
    have hC : (∑ m ∈ Finset.range (n + 1), ε ^ m • W C D n m) * C =
        (∑ m ∈ Finset.range (n + 1), ε ^ (m + 1) • (W C D n (m + 1) * C)) +
          W C D n 0 * C := by
      rw [Finset.sum_range_succ' (fun m => ε ^ m • W C D n m), add_mul,
        Finset.sum_mul, Finset.sum_range_succ]
      simp [W_eq_zero_of_lt C D (Nat.lt_succ_self n)]
    rw [hC, hD, add_right_comm]

end ScalarExpansion

/-- The coefficient with one `D` is the ordered sum over its possible positions. -/
theorem W_one_succ (C D : A) (n : ℕ) :
    W C D (n + 1) 1 =
      ∑ j ∈ Finset.range (n + 1), C ^ j * D * C ^ (n - j) := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [W_succ_succ, ih, W_zero, Finset.sum_mul,
      Finset.sum_range_succ (fun j => C ^ j * D * C ^ (n + 1 - j)) (n + 1)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), pow_succ, mul_assoc]

/-- The one-`D` coefficient with the source's positive-degree indexing. -/
theorem W_one (C D : A) {n : ℕ} (hn : 0 < n) :
    W C D n 1 = ∑ j ∈ Finset.range n, C ^ j * D * C ^ (n - 1 - j) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n => simpa using W_one_succ C D n

end KdV
