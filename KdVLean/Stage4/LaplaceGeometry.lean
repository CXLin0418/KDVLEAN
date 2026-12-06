import KdVLean.Stage4.FourierCycle
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Real
namespace KdV.Stage4

abbrev Triple := Fin 3 → ℝ
def laplaceMap (x : Triple) : Triple :=
  ![x 0*(1-x 1-x 2),x 0*x 1,x 0*x 2]
def laplaceDomain : Set Triple := {x | 0<x 0 ∧ 0≤x 1 ∧ 0≤x 2 ∧ x 1+x 2≤1}
def laplaceOrthant : Set Triple := Set.univ.pi fun _ => Ici (0:ℝ)

private abbrev π₃ (i : Fin 3) : Triple →L[ℝ] ℝ := ContinuousLinearMap.proj i

def laplaceDerivative (x : Triple) : Triple →L[ℝ] Triple :=
  ContinuousLinearMap.pi ![(1-x 1-x 2) • π₃ 0 + x 0 • (-π₃ 1-π₃ 2),
    x 1 • π₃ 0 + x 0 • π₃ 1, x 2 • π₃ 0 + x 0 • π₃ 2]

theorem hasFDerivAt_laplace (x : Triple) : HasFDerivAt laplaceMap (laplaceDerivative x) x := by
  have pr (i : Fin 3) := hasFDerivAt_apply (𝕜:=ℝ) i x
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · have hh := (pr 0).mul (((hasFDerivAt_const (c:=(1:ℝ)) x).sub (pr 1)).sub (pr 2))
    change HasFDerivAt (fun h : Triple => h 0*(1-h 1-h 2)) _ x
    convert hh using 1
    simp [π₃,sub_eq_add_neg,add_comm]
  · change HasFDerivAt (fun h : Triple => h 0*h 1) _ x
    convert (pr 0).mul (pr 1) using 1
    simp [π₃,add_comm]
  · change HasFDerivAt (fun h : Triple => h 0*h 2) _ x
    convert (pr 0).mul (pr 2) using 1
    simp [π₃,add_comm]

theorem det_laplaceDerivative (x : Triple) : (laplaceDerivative x).det = (x 0)^2 := by
  change LinearMap.det ((laplaceDerivative x : Triple →ₗ[ℝ] Triple)) = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply,laplaceDerivative,π₃,Pi.single_apply]
  ring

theorem measurable_laplaceDomain : MeasurableSet laplaceDomain := by
  unfold laplaceDomain
  measurability

private theorem laplace_sum (x : Triple) : laplaceMap x 0 + laplaceMap x 1 + laplaceMap x 2 = x 0 := by
  simp [laplaceMap]; ring

theorem laplace_injective : InjOn laplaceMap laplaceDomain := by
  intro x hx y hy he
  have h0 : x 0 = y 0 := by rw [← laplace_sum x, he, laplace_sum]
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp [laplaceMap,← h0] at h1 h2
  have hp : x 0 ≠ 0 := hx.1.ne'
  funext i
  fin_cases i
  · exact h0
  · exact h1.resolve_right hp
  · exact h2.resolve_right hp

theorem laplace_image : laplaceMap '' laplaceDomain = laplaceOrthant \ {0} := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hr,h₁,h₂,h₃⟩ := hx
    refine ⟨?_, ?_⟩
    · intro i _
      fin_cases i
      · exact mul_nonneg hr.le (by linarith)
      · exact mul_nonneg hr.le h₁
      · exact mul_nonneg hr.le h₂
    · change laplaceMap x ≠ 0
      intro he
      have h := laplace_sum x
      rw [he] at h
      simp at h
      linarith
  · rintro ⟨hu,hn⟩
    have h (i : Fin 3) : 0 ≤ u i := hu i (mem_univ _)
    let r := u 0+u 1+u 2
    have hr : 0<r := by
      by_contra! hc
      apply hn
      change u = 0
      funext i
      dsimp only [r] at hc
      fin_cases i
      · change u 0 = 0; linarith [h 0,h 1,h 2]
      · change u 1 = 0; linarith [h 0,h 1,h 2]
      · change u 2 = 0; linarith [h 0,h 1,h 2]
    refine ⟨![r,u 1/r,u 2/r], ⟨hr,div_nonneg (h 1) hr.le,div_nonneg (h 2) hr.le,?_⟩, ?_⟩
    · change u 1/r + u 2/r ≤ 1
      rw [← add_div,div_le_iff₀ hr]; dsimp [r]; linarith [h 0]
    · funext i
      fin_cases i <;> simp [laplaceMap,hr.ne',mul_div_cancel₀] <;> field_simp <;> dsimp [r] <;> ring

end KdV.Stage4
