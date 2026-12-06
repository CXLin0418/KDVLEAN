import KdVLean
import Lean.Util.FoldConsts

/-! Audit the compiled proof dependencies of every theorem in `KdVLean`.
Fails unless the axioms used are exactly `propext`, `Classical.choice` and `Quot.sound`
and no dependency is unsafe. Run with `lake env lean scripts/AuditAxioms.lean`. -/
open Lean Elab Command

private def stageClosure (roots : List Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let mut pending := roots.toArray
  for n in roots do
    let some (.thmInfo _) := kernel.find? n | throwError "Missing checked theorem: {n}"
    pure ()
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut modules : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | throwError "Missing compiled dependency: {n}"
    if ci.isUnsafe then throwError "Unsafe dependency: {n}"
    if ci matches .axiomInfo _ then axioms := axioms.insert n
    if let some i := env.getModuleIdxFor? n then modules := modules.insert env.allImportedModuleNames[i.toNat]!
    let mut refs := ci.getUsedConstantsAsSet
    match ci with
    | .inductInfo i => for x in i.all do refs := refs.insert x
    | .ctorInfo c => refs := refs.insert c.induct
    | .recInfo r => for rule in r.rules do refs := (refs.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
    | _ => pure ()
    for x in refs do
      unless seen.contains x do pending := pending.push x
  unless (axioms.toArray.qsort Name.lt) == ([``propext, ``Classical.choice, ``Quot.sound].toArray.qsort Name.lt) do
    throwError "Unexpected integration axiom set {axioms.toList}"
  logInfo <| Json.compress <| Json.mkObj [("theorems",toJson roots.length),("declarations",toJson seen.size),
    ("modules",toJson modules.size),("axioms",toJson (axioms.toArray.map Name.toString)),("unsafe",Json.arr #[])]


run_cmd do
  let env := (← getEnv).setExporting false
  let mut roots := #[]
  let mut unified := 0
  for (n, ci) in env.constants.map₁ do
    if ci matches .thmInfo _ then
      if let some i := env.getModuleIdxFor? n then
        let mod := env.allImportedModuleNames[i.toNat]!
        if (`KdVLean).isPrefixOf mod then
          roots := roots.push n
          if mod == `KdVLean.UnifiedOrbit then unified := unified + 1
  for required in #[``KdV.alpha_poisson_kdv_eq_zero, ``KdV.alpha_conserved_on_domain,
      ``KdV.stage2_bounded_spatialEquicontinuous_orbit,
      ``KdV.stage3_bounded_spatialEquicontinuous_orbit,
      ``KdV.stage4_bounded_spatialEquicontinuous_orbit,
      ``KdV.unified_bounded_spatialEquicontinuous_orbit,
      ``KdV.Stage5.periodic_bounded_spatialEquicontinuous_orbit,
      ``KdV.OperatorIdeals.TraceClass.trace_rankOne, ``KdV.trace_kernel_product,
      ``KdV.OperatorIdeals.tracePow_hasFDerivAt] do
    unless roots.contains required do throwError "Missing audited export: {required}"
  logInfo m!"UnifiedOrbit theorems: {unified}; all project theorem roots: {roots.size}"
  stageClosure roots.toList

#check @KdV.alpha_poisson_kdv_eq_zero
#check @KdV.alpha_conserved_on_domain
#check @KdV.stage2_bounded_spatialEquicontinuous_orbit
#check @KdV.stage3_bounded_spatialEquicontinuous_orbit
#check @KdV.stage4_bounded_spatialEquicontinuous_orbit
#print axioms KdV.alpha_poisson_kdv_eq_zero
#print axioms KdV.alpha_conserved_on_domain
#print axioms KdV.stage2_bounded_spatialEquicontinuous_orbit
#print axioms KdV.stage3_bounded_spatialEquicontinuous_orbit
#print axioms KdV.stage4_bounded_spatialEquicontinuous_orbit
#print axioms KdV.unified_bounded_spatialEquicontinuous_orbit
#print axioms KdV.Stage5.periodic_bounded_spatialEquicontinuous_orbit
