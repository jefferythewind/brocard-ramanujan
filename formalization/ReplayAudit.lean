import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Additional audit outside the proof. Uses Lean.Kernel.Environment.replay.
The idea of replaying just the transitive dependency graph also appears
in Alex Berish's brocard-ramanujan/external/Replay.lean.
-/
open Lean

private def gather (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut found : Std.HashMap Name ConstantInfo := {}
  repeat
    let some key := todo.back? | break
    todo := todo.pop
    if found.contains key then continue
    let some info := env.find? key | throw (IO.userError s!"Cannot find {key}")
    if info.isPartial || info.isUnsafe then throw (IO.userError s!"Unsupported definition {key}")
    if let .axiomInfo _ := info then
      unless #[`propext, `Quot.sound, `Classical.choice].contains key do
        throw (IO.userError s!"Nonstandard axiom {key}")
      IO.println s!"Axiom in proof graph: {key}"
    found := found.insert key info
    if let .inductInfo ind := info then todo := todo ++ ind.all.toArray
    todo := info.getUsedConstantsAsSet.foldl (fun work k => work.push k) todo
  return found

def main (args : List String) : IO Unit := do
  let (moduleName, targets, required) ← match args with
    | ["bridge"] => pure (`TwoPoint,
        #[`Weighted.sharpened_of_global, `Weighted.cutoff_of_weighted, `Weighted.weighted_of_global,`Weighted.paired_of_global],
        #[`OAI.NumberTheory.Beal.Cyclic.Global])
    | ["full"] => pure (`JointAudit, #[`JointAudit.paired, `JointAudit.pairs, `Audit.brocard, `Audit.height, `Weighted.refined, `Weighted.indices],
        #[`OAI.NumberTheory.Beal.Spectral.inequality, `BrocardKernel.finite,
          `Weighted.cutoff_of_weighted, `Weighted.sharpened_of_global])
    | _ => throw (IO.userError "Specify bridge or full")
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := moduleName},{module := `Factorial}] {}
  let graph ← gather env targets
  for key in required do
    unless graph.contains key do throw (IO.userError s!"Missing dependency {key}")
    IO.println s!"Confirmed dependency: {key}"
  for key in #[`erdos_398, `Erdos398.erdos_398, `brocard_bound, `Brocard.pairs] do
    if graph.contains key then throw (IO.userError s!"Unexpected external classification {key}")
  IO.println s!"Rechecking {graph.size} declarations in an empty Lean kernel environment."
  let fresh ← mkEmptyEnvironment
  let verified ← fresh.toKernelEnv.replay graph
  for key in targets do
    unless (verified.find? key).any (fun d => d matches .thmInfo _) do
      throw (IO.userError s!"No theorem {key} in replay")
    IO.println s!"Replayed theorem: {key}"
