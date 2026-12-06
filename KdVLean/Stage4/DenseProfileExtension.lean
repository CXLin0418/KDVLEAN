import KdVLean.Stage4.SourceNotation
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Extend a bounded real multilinear profile form along the dense Sobolev embedding. -/
noncomputable section
open Finset
namespace KdV.Stage4

/-- A mixed bound in the norm of the dense embedding suffices even when the domain
carries a different topology. The output agrees on every tuple of dense inputs. -/
theorem extend_profile_form (s : ℝ) (n : ℕ) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (B : MultilinearMap ℝ (fun _ : Fin n => Profile) F)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ p, ‖B p‖ ≤ K*∏ i, ‖schwartzToSobolevReal s (p i)‖) :
    ∃ G : ContinuousMultilinearMap ℝ (fun _ : Fin n => SobolevReal s) F,
      ∀ p : Fin n → Profile, G (fun i => schwartzToSobolevReal s (p i)) = B p := by
  let e := (schwartzToSobolevReal s).toLinearMap
  have hd : DenseRange e := denseRange_schwartzToSobolevReal s
  induction n generalizing F with
  | zero =>
    refine ⟨ContinuousMultilinearMap.uncurry0 ℝ (SobolevReal s) (B (fun _ => 0)),?_⟩
    intro p
    change B _ = B p
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    let k := fun p : Fin n → Profile => K*∏ i, ‖e (p i)‖
    have hbound (p : Fin n → Profile) (x : Profile) : ‖B.curryRight p x‖ ≤ k p*‖e x‖ := by
      have h := hb (Fin.snoc p x)
      rw [Fin.prod_univ_castSucc] at h
      simpa only [MultilinearMap.curryRight_apply,Fin.snoc_castSucc,Fin.snoc_last,k,e,
        ContinuousLinearMap.coe_coe,mul_assoc] using h
    let G := fun p : Fin n → Profile => (B.curryRight p).extendOfNorm e
    have agree (p : Fin n → Profile) (x : Profile) : G p (e x) = B.curryRight p x :=
      LinearMap.extendOfNorm_eq hd ⟨_,hbound p⟩ x
    have extL (f g : SobolevReal s →L[ℝ] F) (h : ∀ x : Profile, f (e x) = g (e x)) : f = g :=
      DFunLike.ext' (hd.equalizer f.continuous g.continuous (funext h))
    let M : MultilinearMap ℝ (fun _ : Fin n => Profile) (SobolevReal s →L[ℝ] F) := {
      toFun := G
      map_update_add' := by
        intro _ p i x y
        apply extL
        intro z
        simp only [add_apply,agree,B.curryRight.map_update_add,LinearMap.add_apply]
      map_update_smul' := by
        intro _ p i c x
        apply extL
        intro z
        simp only [smul_apply,agree,B.curryRight.map_update_smul,LinearMap.smul_apply] }
    have hm (p : Fin n → Profile) : ‖M p‖ ≤ K*∏ i, ‖schwartzToSobolevReal s (p i)‖ :=
      LinearMap.opNorm_extendOfNorm_le hd (mul_nonneg hK (prod_nonneg fun _ _ => norm_nonneg _)) (hbound p)
    obtain ⟨N,hN⟩ := ih (F:=SobolevReal s →L[ℝ] F) M hm
    refine ⟨N.uncurryRight,?_⟩
    intro p
    change N (fun i => schwartzToSobolevReal s (p i.castSucc)) (e (p (Fin.last n))) = B p
    rw [hN (fun i => p i.castSucc)]
    change G (Fin.init p) (e (p (Fin.last n))) = B p
    rw [agree,MultilinearMap.curryRight_apply,Fin.snoc_init_self]

end KdV.Stage4
