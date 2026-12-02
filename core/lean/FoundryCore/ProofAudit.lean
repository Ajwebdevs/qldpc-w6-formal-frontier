import Lean.Util.CollectAxioms
import Lean.PrivateName
import Lean.Elab.Command

namespace FoundryCore.ProofAudit

open Lean Elab Command

def description : String :=
  "Zero-cheat Lean 4 axiom auditor checking all required declarations, theorems, and definitions against [propext, Classical.choice, Quot.sound]."

def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

def matchesAnyPrefix (target : String) (prefixes : Array String) : Bool :=
  prefixes.any fun pref => target == pref || target.startsWith (pref ++ ".")

def checkAxiomsAllowed (name : Name) : CommandElabM Unit := do
  for axiomName in ← collectAxioms name do
    unless allowedAxioms.contains axiomName do
      throwError "Unapproved axiom {axiomName} in {name}"

def auditRegisteredTheorems (modulePrefixes : Array String) (required : Array Name) :
    CommandElabM Unit := do
  for name in required do
    let _ ← getConstInfo name
    checkAxiomsAllowed name
  let env ← getEnv
  let mut theoremCount : Nat := 0
  let mut defCount : Nat := 0
  for (name, info) in env.constants.toList do
    let inScope :=
      match env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) with
      | some mod => matchesAnyPrefix mod.module.toString modulePrefixes
      | none => matchesAnyPrefix (privateToUserName name).toString modulePrefixes
    if inScope then
      match info with
      | .axiomInfo _ =>
        unless allowedAxioms.contains name do
          throwError "Unapproved project axiom {name}"
      | .thmInfo _ =>
        theoremCount := theoremCount + 1
        checkAxiomsAllowed name
      | .defnInfo _ =>
        defCount := defCount + 1
        checkAxiomsAllowed name
      | _ => pure ()
  logInfo m!"PROOF_AUDIT_PASS: {theoremCount} theorems and {defCount} defs use only propext, Classical.choice, Quot.sound"

end FoundryCore.ProofAudit
