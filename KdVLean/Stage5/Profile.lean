import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Real smooth profiles on the unit circle and their ordinary spatial derivatives. -/

noncomputable section
open scoped ContDiff

namespace KdV.Stage5

/-- A smooth real function on the circle, with smoothness tested on its periodic lift. -/
structure Profile where
  toContinuousMap : C(AddCircle (1 : ℝ), ℝ)
  smooth : ContDiff ℝ ∞ (fun x : ℝ => toContinuousMap (x : AddCircle (1 : ℝ)))

namespace Profile

def pullback (q : Profile) (x : ℝ) : ℝ := q.toContinuousMap (x : AddCircle (1 : ℝ))

/-- Descend any real smooth one-periodic function along the quotient map. -/
def ofPeriodic (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) : Profile where
  toContinuousMap := ⟨hp.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hf.continuous⟩
  smooth := hf

private theorem pullback_periodic (q : Profile) : Function.Periodic q.pullback 1 :=
  fun x => congrArg q.toContinuousMap (AddCircle.coe_add_period (1 : ℝ) x)

/-- The ordinary iterated derivative of the real periodic lift, descended to the circle. -/
def spatialDeriv (q : Profile) (m : ℕ) : Profile :=
  ofPeriodic (iteratedDeriv m q.pullback)
    (by simpa only [iteratedDeriv_eq_iterate] using ContDiff.iterate_deriv m (f := q.pullback) q.smooth)
    (fun x => congrFun ((iteratedDeriv_comp_add_const m q.pullback 1).symm.trans
      (congrArg (iteratedDeriv m) (funext q.pullback_periodic))) x)

def translate (q : Profile) (h : ℝ) : Profile :=
  ofPeriodic (fun x => q.pullback (x + h)) (q.smooth.comp (contDiff_id.add contDiff_const))
    (fun x => (congrArg q.pullback (add_right_comm x 1 h)).trans (q.pullback_periodic (x + h)))

def coeff (q : Profile) (j : ℤ) : ℂ :=
  fourierCoeff (fun z => (q.toContinuousMap z : ℂ)) j

end Profile

/-- Angular frequency on the torus of period one. -/
def frequency (j : ℤ) : ℝ := 2 * Real.pi * (j : ℝ)

end KdV.Stage5
