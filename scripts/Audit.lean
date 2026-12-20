module

import all Spectra.Binary
import all Spectra.Blocks
import all Spectra.Bridge
import all Spectra.Collision
import all Spectra.Digits
import all Spectra.Divisor
import all Spectra.Fibers
import all Spectra.Field
import all Spectra.Finite
import all Spectra.Hermite
import all Spectra.Induction
import all Spectra.Isolation
import all Spectra.LargeBase
import all Spectra.Numbers
import all Spectra.Orbit
import all Spectra.Permutation
import all Spectra.Powers
import all Spectra.Presentation
import all Spectra.Primitive
import all Spectra.Search
import all Spectra.Spectrum
import all Spectra.Trace
import all Spectra.Vandermonde
import all Spectra
import all Solution
meta import Lean

#print axioms Question85.sharp_spectrum
#print axioms Question85.sharp_mock
#print axioms Question85.v_collision
#print axioms Question85.v_spectrum_of_dvd
#print axioms Question85.v_spectrum
#print axioms Question85.v_residual

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`Spectra).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
