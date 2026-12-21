import RoleFloor
import RoleTripleFamily

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true
set_option maxHeartbeats 0

#check SquareRoles.role_floor
#print axioms SquareRoles.role_floor
#check SquareRoles.role_floor_of_mod_five
#print axioms SquareRoles.role_floor_of_mod_five
#check SquareRoles.role_family
#print axioms SquareRoles.role_family

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `RoleTripleDefs,
    `RoleTriplePell,
    `PowerfulProgression,
    `RoleShape,
    `RoleTripleCongruence,
    `RoleTripleNorms,
    `RolesForms,
    `RoleTriplePairwise,
    `RoleTriplePrimitive,
    `RolesLower,
    `RoleTripleOrbit,
    `RoleFloor,
    `RoleTripleFamily]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      let deps ← collectAxioms info.name
      for ax in deps do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      logInfo m!"Declaration {mod} {info.name} {deps}"
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  unless count == modules.size do throwError "Missing local modules"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in [``SquareRoles.role_floor, ``SquareRoles.role_floor_of_mod_five, ``SquareRoles.role_family] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    unless info.levelParams.isEmpty do throwError "Universe parameters on {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
