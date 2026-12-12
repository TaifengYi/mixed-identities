module

import Lean
import all BackForth
import all DualAction
import all DualInfinite
import all DualSurj
import all ExampleGeometry
import all Examples
import all ExtrasTopology
import all FreeExamples
import all FullSp
import all MPGeometry
import all MPLinear
import all MPSimple
import all MixedIdentities
import all Mycielski
import all Obstruction
import all Oligomorphic
import all Patterns
import all PlaneSpace
import all Realize
import all Relative
import all Roelcke
import all Sampling
import all Solution
import all SpDensity
import all SpSimple
import all SpUnion
import all Symplectic
import all SymplecticResults
import all Trajectory
import all Transport
import all TransvectionData
import all WalkOrder

/-! Check every declaration loaded from the proof modules, including helpers.
The comparison statement file must remain in a separate environment. -/
open Lean

run_cmd do
  let modules : List String := [
    "BackForth", "DualAction", "DualInfinite", "DualSurj", "ExampleGeometry",
    "Examples", "ExtrasTopology", "FreeExamples", "FullSp", "MPGeometry",
    "MPLinear", "MPSimple", "MixedIdentities", "Mycielski", "Obstruction",
    "Oligomorphic", "Patterns", "PlaneSpace", "Realize", "Relative",
    "Roelcke", "Sampling", "Solution", "SpDensity", "SpSimple",
    "SpUnion", "Symplectic", "SymplecticResults", "Trajectory", "Transport",
    "TransvectionData", "WalkOrder"]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut checked : Nat := 0
  let mut proofs : Nat := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod.toString do continue
    seen := seen.insert mod
    let axs ← collectAxioms n
    for ax in axs do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
    checked := checked + 1
    if info.isTheorem then proofs := proofs + 1
  for mod in modules do
    unless seen.contains (.str .anonymous mod) do throwError "Missing module {mod}"
  logInfo m!"Checked {checked} declarations including {proofs} theorems in {modules.length} modules."
  logInfo m!"All dependencies permitted by {allowed}."

#print axioms BST.PlaneSpace.symplectic_comparison
#print axioms BST.natural_failures
#print axioms BST.full_geometry
#print axioms BST.finitary_algebraicity
#print axioms BST.sp_singular_of_full
#print axioms BST.nonzero_discontinuous
#print axioms BST.symplectic_acl
#print axioms BST.symplectic_descent
