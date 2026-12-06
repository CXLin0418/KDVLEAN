import KdVLean.Stage4.CubicSecondMoments
import KdVLean.SchwartzFundamentals

noncomputable section
open MeasureTheory Finset
namespace KdV
open Stage4

private theorem orderTwo_indices : piAntidiag (univ : Finset (Fin 2)) 2 =
    {![2,0], ![1,1], ![0,2]} := by
  ext a
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Fin.sum_univ_two,
    mem_insert, mem_singleton]
  constructor
  · intro h
    have he (i j : ℕ) (h₀ : a 0 = i) (h₁ : a 1 = j) : a = ![i,j] := by
      funext k; fin_cases k <;> assumption
    have : a 0 = 2 ∨ a 0 = 1 ∨ a 0 = 0 := by omega
    rcases this with h0|h0|h0
    · exact Or.inl (he 2 0 h0 (by omega))
    · exact Or.inr (Or.inl (he 1 1 h0 (by omega)))
    · exact Or.inr (Or.inr (he 0 2 h0 (by omega)))
  · rintro (rfl|rfl|rfl) <;> decide

theorem cubic_spatial_ibp (q : Profile) :
    (∫ x : ℝ, (q x)^2 * iteratedDeriv 2 (q : ℝ → ℝ) x) =
      -2 * ∫ x : ℝ, q x * (deriv (q : ℝ → ℝ) x)^2 := by
  let qx := schwartz_deriv q
  let qq := schwartz_mul q q
  have h := schwartz_integral_mul_deriv_antisymm qq qx
  have hd (x : ℝ) : deriv (qq : ℝ → ℝ) x = 2*q x*qx x := by
    change deriv (fun y : ℝ => q y * q y) x = _
    rw [deriv_fun_mul q.differentiableAt q.differentiableAt]
    change _ = 2*q x*deriv (q : ℝ → ℝ) x
    ring
  simp_rw [hd] at h
  calc
    _ = ∫ x : ℝ, qq x * deriv (qx : ℝ → ℝ) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (q x)^2*iteratedDeriv 2 (q : ℝ → ℝ) x = (q x*q x)*deriv (deriv (q : ℝ → ℝ)) x
      simp [iteratedDeriv_succ, sq]
    _ = _ := h.trans (by
      rw [neg_mul, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp [qx,schwartz_deriv_apply]; ring)

theorem stage4_C_three_one (q : Profile) :
    C 3 1 q = -(15:ℝ)/64 * ∫ x : ℝ, q x * (deriv (q : ℝ → ℝ) x)^2 := by
  let D := fun x : ℝ => deriv (q : ℝ → ℝ) x
  let U := ∫ x : ℝ, q x*(D x)^2
  let V := ∫ x : ℝ, (q x)^2*iteratedDeriv 2 (q : ℝ → ℝ) x
  have hV : V = -2*U := cubic_spatial_ibp q
  let term (a : Fin 2 → ℕ) := ((∫ y : Fin 2 → ℝ, Real.exp (-L y)*∏ i, (y i)^(a i)) /
      ∏ i, ((a i).factorial : ℝ)) * shiftedSpatialTerm (0 : Fin 2 → ℝ) q 0 a
  have hs : C 3 1 q = (∑ a ∈ ({![2,0], ![1,1], ![0,2]} : Finset (Fin 2 → ℕ)), term a)/8 := by
    have h := stage4_cycle_spatial_coefficient 1 1 q
    change C 3 1 q = (∑ a ∈ piAntidiag (univ : Finset (Fin 2)) 2, term a)/(2:ℝ)^3 at h
    norm_num1 at h
    rwa [orderTwo_indices] at h
  have mval (i j : ℕ) : (∫ y : Fin 2 → ℝ, Real.exp (-L y)*∏ k, (y k)^(![i,j] k)) = cubicMoment i j := by
    simp [cubicMoment,Fin.prod_univ_two,mul_assoc]
  have t20 : term ![2,0] = (5/4:ℝ)/2*V := by
    unfold term
    rw [mval 2 0, cubic_second_moments.1]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have t02 : term ![0,2] = (5/4:ℝ)/2*V := by
    unfold term
    rw [mval 0 2, cubic_second_moments.2.1]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have t11 : term ![1,1] = (5/8:ℝ)*U := by
    unfold term
    rw [mval 1 1, cubic_second_moments.2.2]
    norm_num [Fin.prod_univ_two, shiftedSpatialTerm, V, U, D, sq, mul_assoc, mul_comm, mul_left_comm]
  have n₁ : (![2,0] : Fin 2 → ℕ) ≠ ![1,1] := by decide
  have n₂ : (![2,0] : Fin 2 → ℕ) ≠ ![0,2] := by decide
  have n₃ : (![1,1] : Fin 2 → ℕ) ≠ ![0,2] := by decide
  rw [hs]
  simp [n₁,n₂,n₃,t20,t02,t11,hV]
  change _ = -(15:ℝ)/64*U
  ring

end KdV
