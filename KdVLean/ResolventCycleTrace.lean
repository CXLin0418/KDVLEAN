import KdVLean.ResolventPathKernel

/-!
# The actual mixed trace as a finite Green-kernel cycle

The last profile factor is cyclically moved to the first vertex. Separating
the first and last coordinates then closes the checked finite path integral.
Every use of Fubini comes with the existing absolute-integrability proof.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate

namespace KdV

private theorem cycleKernel_cons_eq (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ)
    (x : Fin (n + 2) → ℝ) :
    cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q)) x =
      (∏ i : Fin (n + 1), freeKernel κ (x i.castSucc - x i.succ) * q (x i.succ)) *
        freeKernel κ (x (Fin.last (n + 1)) - x 0) * h (x 0) := by
  simp only [cycleKernel, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_castSucc (fun i => freeKernel κ (x i - x (finRotate (n + 2) i))),
    Fin.prod_univ_succ (fun i : Fin (n + 2) =>
      ((Fin.cons h (fun _ => q) : Fin (n + 2) → 𝓢(ℝ, ℝ)) i) (x i))]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- Closing a finite path at its endpoints gives the cycle with h at its first vertex. -/
theorem cycleKernel_cons_path (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ)
    (a b : ℝ) (v : Fin n → ℝ) :
    cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q))
        (Fin.cons a (Fin.snoc v b)) =
      pathWeight κ q n a b v * freeKernel κ (b - a) * h a := by
  simpa [pathWeight, ← Fin.cons_snoc_eq_snoc_cons] using
    cycleKernel_cons_eq κ q h n (Fin.cons a (Fin.snoc v b))

/-- The source's final h factor can be moved to the first vertex by cyclic relabeling. -/
theorem integral_mixedCycleKernel_eq_cons (κ : ℝ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x, mixedCycleKernel κ q h n x) =
      ∫ x, cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q)) x := by
  simpa [mixedCycleKernel, Fin.snoc_eq_cons_rotate] using
    integral_cycleKernel_rotate κ (Fin.cons h (fun _ : Fin (n + 1) => q))

/-- The source cycle integral equals the paired endpoint integral of its finite path. -/
theorem integral_mixedCycleKernel_eq_path (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ x, mixedCycleKernel κ q h n x) =
      ∫ a : ℝ, ∫ b : ℝ, (∫ v : Fin n → ℝ, pathWeight κ q n a b v) *
        freeKernel κ (b - a) * h a := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
  have hi : Integrable (fun z : ℝ × (Fin (n + 1) → ℝ) =>
      cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q)) (Fin.cons z.1 z.2))
        (volume.prod volume) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Measure.volume_eq_prod, Function.comp_def] using
      hm.integrable_comp_of_integrable
        (integrable_cycleKernel κ hκ (Fin.cons h (fun _ : Fin (n + 1) => q)))
  rw [integral_mixedCycleKernel_eq_cons, integral_fin_insertNth_real (n + 1) 0
    (cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q)))
    (integrable_cycleKernel κ hκ _)]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with a ha
  simpa [cycleKernel_cons_path, integral_mul_const] using
    integral_fin_insertNth_real n (Fin.last n)
      (fun v => cycleKernel κ (Fin.cons h (fun _ : Fin (n + 1) => q)) (Fin.cons a v)) ha

/-- The actual mixed operator trace equals the absolutely convergent source cycle integral. -/
theorem T_eq_cycle_integral (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    T κ hκ q (n + 2) h = ∫ x, mixedCycleKernel κ q h n x := by
  apply Complex.ofReal_injective
  rw [ofReal_T_eq_power_kernel_integral, integral_mixedCycleKernel_eq_path κ hκ]
  rw [integral_prod _ (integrable_kernel_product (resolventPowerKernel_memLp κ hκ q n)
    (resolventProfileKernel_memLp κ hκ h))]
  simp [resolventPowerKernel_eq_path_integral κ hκ, resolventProfileKernel,
    ← Complex.ofReal_mul, integral_complex_ofReal, mul_assoc]

end KdV
