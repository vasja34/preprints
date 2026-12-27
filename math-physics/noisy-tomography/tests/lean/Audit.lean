import Lean

/-!
Inspect the private kernel environment of the target. The module list comes
from the shipped source tree. Walk types, values (including opaque values),
constructors and recursors independently of the axiom cache. Fail closed on
a missing constant, an unsafe dependency, a partial definition or any axiom
outside the approved foundations.
-/

open Lean

private def tag : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"

private def approved (n : Name) : Bool :=
  [``propext, ``Classical.choice, ``Quot.sound].contains n

private def readNames (file : String) : IO NameSet := do
  let mut set : NameSet := {}
  for line in (← IO.FS.lines file) do
    if !line.isEmpty then set := set.insert line.toName
  if set.isEmpty then throw (IO.userError "Empty module list")
  return set

-- Lean generates a runtime tag reader for a multi-constructor inductive.
-- Check the exact shape of that implementation, catalogue it separately,
-- and still fail if *any* kernel declaration reaches it. The generator is
-- Lean.Meta.Constructions.CtorIdx in the pinned Lean source distribution.
private def runtimeTag (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  let .str parent "_impl" := d.name | return false
  let .str ind "ctorIdx" := parent | return false
  let some (.inductInfo iv) := env.toKernelEnv.find? ind | return false
  let some (.defnInfo safe) := env.toKernelEnv.find? parent | return false
  if iv.isUnsafe || iv.ctors.length < 2 || safe.safety != .safe || d.type != safe.type then
    return false
  let mut body := d.value
  let mut ty := d.type
  while body.isLambda && ty.isForall do
    if body.bindingDomain! != ty.bindingDomain! then return false
    body := body.bindingBody!
    ty := ty.bindingBody!
  return body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0 &&
    body.appFn!.appArg!.isAppOf ind && ty.isConstOf ``Nat

-- Lean.Elab.PreDefinition.Basic.addAndCompilePartialRec creates an
-- executable mirror of a safe recursive definition. Validate the pairing
-- and visit its external references. A proof reaching a mirror still fails.
private def runtimeMirror (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  let .str parent "_unsafe_rec" := d.name | return false
  let some (.defnInfo safe) := env.toKernelEnv.find? parent | return false
  return d.safety == .partial && safe.safety == .safe && d.type == safe.type &&
    d.levelParams == safe.levelParams && env.getModuleIdxFor? parent == env.getModuleIdxFor? d.name

-- Test options only add obligations. They cannot expand the foundation list.
private def inspect (baseline env : Environment) (requested : NameSet)
    (extra : Array Name) (denyExt : Bool) (out : IO.FS.Handle) : IO Unit := do
  let mut registered : NameSet := {}
  let mut pending : Array Name := extra
  let mut visited : NameSet := {}
  let mut foundations : NameSet := {}
  let mut roots := 0
  out.putStrLn "module\tkind\tdeclaration"
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if requested.contains m then
      registered := registered.insert m
      for ci in env.header.moduleData[i]!.constants do
        if approved ci.name then throw (IO.userError s!"Reserved name {ci.name} in {m}")
        out.putStrLn s!"{m}\t{tag ci}\t{ci.name}"
        if ci.isUnsafe then
          if !runtimeTag env ci then throw (IO.userError s!"Unexpected runtime declaration {ci.name}")
          IO.println s!"Compiler tag reader {ci.name}"
          pending := pending ++ ci.type.getUsedConstants
          if let some value := ci.value? (allowOpaque := true) then
            for dep in value.getUsedConstants do
              if dep != ``getObjTagNat then pending := pending.push dep
        else if ci.isPartial then
          if !runtimeMirror env ci then throw (IO.userError s!"Unpaired runtime definition {ci.name}")
          IO.println s!"Compiler recursive mirror {ci.name}"
          pending := pending ++ ci.type.getUsedConstants
          let some value := ci.value? | throw (IO.userError s!"Missing runtime body {ci.name}")
          for dep in value.getUsedConstants do
            if dep != ci.name then pending := pending.push dep
        else
          pending := pending.push ci.name
        roots := roots + 1
  for m in requested do
    if !registered.contains m then throw (IO.userError s!"Unloaded project module {m}")
  if roots == 0 then throw (IO.userError "No declarations to inspect")
  let kernel := env.toKernelEnv
  while pending.size > 0 do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := kernel.find? n | throw (IO.userError s!"Unresolved reference {n}")
    if ci.isUnsafe then throw (IO.userError s!"Unsafe dependency {n}")
    match ci with
    | .axiomInfo _ =>
      if !approved n || (denyExt && n == ``propext) then throw (IO.userError s!"Unexpected axiom {n}")
      let some (.axiomInfo original) := baseline.toKernelEnv.find? n |
        throw (IO.userError s!"Missing foundation {n} in Init")
      unless ci.type == original.type && ci.levelParams == original.levelParams &&
          (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?) ==
          (baseline.getModuleIdxFor? n).bind (baseline.header.moduleNames[·]?) do
        throw (IO.userError s!"Changed foundation {n}")
      foundations := foundations.insert n
    | .defnInfo d =>
      if d.safety == .partial then throw (IO.userError s!"Partial definition {n}")
    | .inductInfo d => pending := pending ++ d.ctors.toArray
    | .recInfo d =>
      for rule in d.rules do
        pending := pending.push rule.ctor
        pending := pending ++ rule.rhs.getUsedConstants
    | _ => pure ()
    pending := pending ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
  out.flush
  IO.println s!"Project modules {registered.toArray.size}"
  IO.println s!"Project declarations {roots}"
  IO.println s!"Reachable constants {visited.toArray.size}"
  for ax in foundations do
    IO.println s!"Foundation {ax}"
    IO.println s!"Matched Init type and origin for {ax}"

def main (args : List String) : IO Unit := do
  let target :: modules :: inventory :: opts := args |
    throw (IO.userError "Expected a target module, module list and inventory output")
  let (extra, denyExt) ← match opts with
    | [] => pure (#[], false)
    | ["--deny-propext"] => pure (#[], true)
    | ["--inspect-also", name] => pure (#[name.toName], false)
    | _ => throw (IO.userError "Unknown audit option")
  initSearchPath (← findSysroot)
  let requested ← readNames modules
  let baseline ← importModules #[{module := `Init}] {} (trustLevel := 0)
  let env ← importModules #[{module := target.toName}] {} (trustLevel := 0)
  IO.FS.withFile inventory .write (inspect baseline env requested extra denyExt)
