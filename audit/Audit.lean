import BookConjecture
import Lean.Compiler.NameMangling

open Lean Elab Command BookConjecture

#check @bookSufficiency
#check @publishedNecessity
#check @conjecture9
#check @conjecture9Original
#check @conjecture9Literal
#check @Cone.cone_theorem
#check @ingletonRegionBooks
#check @ray_books
#check @hasBook_iff_abstract
#check @hasBook_iff_hasBookOriginal

#print axioms bookSufficiency
#print axioms publishedNecessity
#print axioms conjecture9
#print axioms conjecture9Original
#print axioms conjecture9Literal
#print axioms Cone.cone_theorem
#print axioms ingletonRegionBooks
#print axioms ray_books

/-- Walk kernel declaration types and values, including opaque proofs and internal names. -/
def kernelClosure (env : Environment) (roots : Array Name) : NameSet × Array Name :=
  Id.run do
    let mut queue := roots
    let mut seen : NameSet := {}
    let mut missing := #[]
    while !queue.isEmpty do
      let name := queue.back!
      queue := queue.pop
      if !seen.contains name then
        seen := seen.insert name
        match env.checked.get.find? name with
        | none => missing := missing.push name
        | some info =>
          queue := queue ++ info.type.getUsedConstants
          if let some value := info.value? (allowOpaque := true) then
            queue := queue ++ value.getUsedConstants
          match info with
          | .inductInfo decl => queue := queue ++ decl.ctors.toArray
          | .recInfo decl => queue := queue ++ decl.all.toArray
          | _ => pure ()
    return (seen, missing)

set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut theoremRoots := #[]
  let mut packageAxioms := #[]
  let mut projectDecls := #[]
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := names[idx]!
      if (`BookConjecture).isPrefixOf m then
        let info := (env.checked.get.find? name).get!
        projectDecls := projectDecls.push name
        match info with
        | .thmInfo _ => theoremRoots := theoremRoots.push name
        | .axiomInfo _ => packageAxioms := packageAxioms.push (name, m, info.isUnsafe)
        | _ => pure ()
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let heads := [``bookSufficiency, ``publishedNecessity, ``conjecture9, ``conjecture9Original,
    ``conjecture9Literal, ``Cone.cone_theorem, ``ingletonRegionBooks, ``ray_books]
  for root in heads ++ [`BookAudit.allProjectTheorems] do
    let selected := if root == `BookAudit.allProjectTheorems then theoremRoots else #[root]
    let (seen, missing) := kernelClosure env selected
    let axioms := seen.toList.filter fun name =>
      match env.checked.get.find? name with
      | some (.axiomInfo _) => true
      | _ => false
    let unsafeDeps := seen.toList.filter fun name =>
      ((env.checked.get.find? name).map ConstantInfo.isUnsafe).getD false
    let localReach := projectDecls.filter fun name => seen.contains name
    let unexpected := axioms.filter fun name => !standard.contains name
    logInfo m!"CLOSURE {root} nodes={seen.toList.length} project={localReach.size} missing={missing.size} unsafe={unsafeDeps.length} axioms={axioms}"
    unless missing.isEmpty && unexpected.isEmpty && unsafeDeps.isEmpty do
      throwError "Kernel closure failed the trust check for {root}: {missing}, {unexpected}, {unsafeDeps}"
    if root == ``ray_books then
      for j in [:35] do
        let name := Name.str (`BookConjecture) s!"ray_book_{j}"
        unless seen.contains name do
          throwError "Missing ray witness {name}"
  let sorted := packageAxioms.qsort fun x y => x.1.toString < y.1.toString
  logInfo m!"PROJECT declarations={projectDecls.size} theorem roots={theoremRoots.size} axiom-kind entries={sorted.size}"
  for (name, m, isUnsafe) in sorted do
    logInfo m!"AUX {m} {name.mangle} unsafe={isUnsafe} {name}"
