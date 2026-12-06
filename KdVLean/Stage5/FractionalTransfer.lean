import KdVLean.Stage5.Detectors

/-! Integrated orbital comparison and independent low and high frequency cutoffs. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KdV.Stage5

/-- The constant in the uniform orbital moment difference, fixed by order and radius. -/
def orbitalConstant (n : ℕ) (M : ℝ) : ℝ :=
  (2 : ℝ)^(2*n+2)*remainderPolynomial n (integerRadius M (n-1))

theorem fractional_energy_transport : ∀ (n : ℕ) (s K D : ℝ), s < n → 0 < K → ∀ p q : Profile,
    (∀ κ ≥ K, |spectralI n κ q - spectralI n κ p| ≤ D/κ^2) →
    fractionalEnergy n s K q ≤ fractionalEnergy n s K p + D/(2*((n : ℝ)-s))*K^(-2*((n : ℝ)-s)) := by
  intro n s K D hhigh hK p q hcmp
  let a : ℝ := 1+2*(s-n)
  have he : a-2 < -1 := by dsimp [a]; linarith
  have hint (f : Profile) : IntegrableOn (fun κ : ℝ => κ^a * spectralI n κ f) (Ioi K) :=
    (spectralI_integral_hasSum n (s-n) K f (by linarith) hK).1
  have herr := (integrableOn_Ioi_rpow_of_lt he hK).const_mul D
  have mono : (∫ κ : ℝ in Ioi K, κ^a*spectralI n κ q) ≤
      ∫ κ : ℝ in Ioi K, κ^a*spectralI n κ p + D*κ^(a-2) := by
    apply setIntegral_mono_on (hint _) ((hint p).add herr) measurableSet_Ioi
    intro κ hk
    have hκ := hK.trans hk
    have hsingle := hcmp κ hk.le
    have hl : spectralI n κ q ≤ spectralI n κ p + D/κ^2 := by
      linarith only [le_abs_self (spectralI n κ q-spectralI n κ p), hsingle]
    calc
      _ ≤ κ^a*(spectralI n κ p+D/κ^2) := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hκ.le _)
      _ = _ := by
        change κ^a * (spectralI n κ p+D/κ^2) = κ^a * spectralI n κ p + D*κ^(a-2)
        rw [Real.rpow_sub hκ, Real.rpow_two]
        ring
  rw [integral_add (hint p) herr, integral_const_mul, integral_Ioi_rpow_of_lt he hK] at mono
  have alg : a-2+1 = -(2*((n:ℝ)-s)) := by dsimp [a]; ring
  rw [alg, div_neg] at mono
  apply mono.trans_eq
  congr 1
  rw [show -2*((n:ℝ)-s) = -(2*((n:ℝ)-s)) by ring]
  ring

theorem fractional_orbit_estimates : ∀ (n : ℕ), 2 ≤ n → ∀ s : ℝ, (n : ℝ)-1 < s → s < n →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M : ℝ, 0 ≤ M →
    ∀ (Q : Set Profile) (q : Profile → ℝ → Profile),
      (∀ u ∈ Q, IsPeriodicSolution (q u)) → (∀ u ∈ Q, q u 0 = u) → (∀ u ∈ Q, norm4 s u ≤ M) →
      ∀ K : ℝ, kappaStar M ≤ K → ∀ u ∈ Q, ∀ t : ℝ,
        c*tail4 s K (q u t) ≤ C*M^2 + orbitalConstant n M/(2*((n : ℝ)-s))*K^(-2*((n : ℝ)-s)) ∧
        ∀ R : ℝ, 1 ≤ R → c*tail4 s K (q u t) ≤
          (R^(2*n)*M^2/(8*((n : ℝ)-s)) + orbitalConstant n M/(2*((n : ℝ)-s)))*K^(-2*((n : ℝ)-s)) +
            C*tail4 s R u := by
  intro n hn s hl hh
  obtain ⟨c,C,hc,hC,hdet⟩ := fractional_integrated_detectors n (by omega) s hl hh
  refine ⟨c,C,hc,hC,?_⟩
  intro M hM Q q hs hi hm K hcut u hu t
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hcut)
  have hgap := sub_pos.mpr hh
  have hns : ((n-1 : ℕ) : ℝ) ≤ s := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact hl.le
  have hM' (p : Profile) (hp : p ∈ Q) := (norm4_mono hns p).trans (hm p hp)
  have hcmp := fractional_energy_transport n s K (orbitalConstant n M) hh (zero_lt_one.trans_le hK) u (q u t)
    (fun κ hk => orbital_moment_bound n hn M hM Q q hs hi hM' κ (hcut.trans hk) u hu t)
  have h := (hdet K hK (q u t)).1.trans hcmp
  have hp := hdet K hK u
  have hmass : ‖toSobolev 0 u‖^2 ≤ M^2 := by
    rw [← norm4_zero]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((norm4_mono ((Nat.cast_nonneg (n-1)).trans hns) u).trans (hm u hu)) 2
  constructor
  · exact h.trans (add_le_add_left (hp.2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm u hu) 2) hC.le)) _)
  · intro R hR
    let A := R^(2*n)/(8*((n : ℝ)-s))*K^(-2*((n : ℝ)-s))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hinit := (hp.2.2 R (zero_le_one.trans hR)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hmass hA) _)
    apply (h.trans (add_le_add_left hinit _)).trans_eq
    dsimp only [A]
    ring

theorem smallTails_of_split : ∀ (s K₀ b c C : ℝ), 0 < b → 0 < c → 0 < C → ∀ (A : ℝ → ℝ) (Q : Set Profile) (q : Profile → ℝ → Profile),
    (∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, K₀ ≤ K → ∀ u ∈ Q, ∀ t : ℝ,
      c*tail4 s K (q u t) ≤ A R * K^(-b) + C*tail4 s R u) →
    smallTails s Q → smallTails s (orbit Q q) := by
  intro s K₀ b c C hb hc hC A Q q hsplit ht ε hε
  obtain ⟨R₀,_,hr⟩ := ht (c*ε/(2*C)) (by positivity)
  let R := max 1 R₀
  have hpow : Tendsto (fun K : ℝ => A R*K^(-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hb).const_mul (A R)
  obtain ⟨K₁,hK⟩ := eventually_atTop.mp (hpow.eventually_lt_const (by positivity : 0 < c*ε/2))
  let K := max 0 (max K₀ K₁)
  refine ⟨K,le_max_left _ _,?_⟩
  rintro k hk v ⟨u,hu,t,rfl⟩
  have hcut : max K₀ K₁ ≤ k := (le_max_right _ _).trans hk
  have h := hsplit R (le_max_left _ _) k ((le_max_left _ _).trans hcut) u hu t
  have hlow := hK k ((le_max_right _ _).trans hcut)
  have htail := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (hr R (le_max_right _ _) u hu)
  exact (mul_lt_mul_iff_right₀ hc).mp (by linarith only [h,hlow,htail])

end KdV.Stage5
