import BookConjecture

/-! Checkpoint report (not part of the library): prints the exact final statements, the
definitions they mention, `#print axioms` for the headline theorems, and an axiom audit of
every declaration defined in the `BookConjecture.*` modules.
Run from the project root after `lake build`:
  lake env lean reports/StatementsAndAxioms.lean -/

open Lean Elab Command

namespace BookConjecture

/-! ## Final theorems (types) -/
#check @conjecture9Literal
#check @conjecture9
#check @conjecture9Original
#check @publishedNecessity
#check @publishedNecessityOriginal
#check @bookSufficiency
#check @hasBook_iff_abstract
#check @hasBook_iff_hasBookOriginal

/-! ## Statements and the definitions they use -/
#print Conjecture9Literal
#print HasBookAbstract
#print IsBookAbstract
#print Conjecture9
#print HasBook
#print IsBook
#print Conjecture9Original
#print HasBookOriginal
#print IsBookOriginal
#print allPages
#print PublishedNecessity
#print PublishedNecessityOriginal
#print BookSufficiency
#print HasSymmetricBook
#print PageSymmetric
#print permutePage
#print BookInequalities
#print BookInequalitiesOrder
#print FirstBookInequalities
#print SecondBookInequalities
#print BookDownset
#print ingleton
#print slope
#print I
#print cmi
#print condRank
#print IsPolymatroid
#print Rank
#print Base
#print PageGround
#print a
#print b
#print c
#print d
#print baseSpine
#print spine
#print pageMap
#print pagePart

/-! ## Axioms of the headline theorems -/
#print axioms conjecture9Literal
#print axioms conjecture9
#print axioms conjecture9Original
#print axioms publishedNecessity
#print axioms publishedNecessityOriginal
#print axioms bookSufficiency
#print axioms hasBook_iff_abstract
#print axioms hasBook_iff_hasBookOriginal

end BookConjecture

/-! ## Whole-library axiom audit

Every declaration whose defining module is `BookConjecture.*` is examined with `collectAxioms`.
Two classes are reported separately:
* kernel-relevant declarations: every theorem (including auxiliary `_proof_` lemmas) and every
  declaration whose name is not compiler-internal (`Name.isInternal` false);
* compiler-internal auxiliaries that are not theorems (`_cstage`, `_spec`, `_at` and similar names
  created by the code generator for evaluation; the old code generator registers some
  specializations as axiom-kind entries). The check below confirms that no declaration of the
  first class depends on any of them. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut main0 : Array (String × String × Array Name) := #[]
  let mut aux0 : Array (String × String × Array Name) := #[]
  for (name, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let m := mods[idx]!
      if (`BookConjecture).isPrefixOf m then
        let ax ← collectAxioms name
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
        let entry := (name.toString, kind, ax.qsort (fun x y => x.toString < y.toString))
        if kind == "theorem" || !name.isInternal then main0 := main0.push entry
        else aux0 := aux0.push entry
    | none => pure ()
  let main := main0.qsort (fun x y => x.1 < y.1)
  let aux := aux0.qsort (fun x y => x.1 < y.1)
  let nonstd := main.filter (fun (_, _, ax) => ax.any (fun x => !std.contains x))
  let mainAxioms := main.filter (fun (_, k, _) => k == "axiom")
  let thms := main.filter (fun (_, k, _) => k == "theorem")
  let mut union : Array Name := #[]
  for (_, _, ax) in main do
    for x in ax do
      if !union.contains x then union := union.push x
  let auxAxioms := aux.filter (fun (_, k, _) => k == "axiom")
  let auxNonstd := aux.filter (fun (_, _, ax) => ax.any (fun x => !std.contains x))
  logInfo m!"AUDIT kernel-relevant declarations in BookConjecture.* modules: {main.size} (theorems: {thms.size})"
  logInfo m!"AUDIT axiom-kind declarations among them: {mainAxioms.size}"
  logInfo m!"AUDIT union of axioms used by them: {(union.qsort (fun x y => x.toString < y.toString)).toList}"
  logInfo m!"AUDIT of them, using an axiom outside [propext, Classical.choice, Quot.sound]: {nonstd.size}"
  for (n, k, ax) in nonstd do
    logInfo m!"AUDIT NONSTANDARD {k} {n}: {ax.toList}"
  logInfo m!"AUDIT compiler-internal non-theorem auxiliaries: {aux.size} (axiom-kind: {auxAxioms.size}; depending on a compiler axiom: {auxNonstd.size})"
  let body := main.foldl (fun acc (n, k, ax) => acc ++ s!"{k} {n}: {ax.toList}\n") ""
  logInfo m!"AUDIT per-declaration listing (kernel-relevant) follows\n{body}"
  let abody := aux.foldl (fun acc (n, k, ax) => acc ++ s!"{k} {n}: {ax.toList}\n") ""
  logInfo m!"AUDIT compiler-internal auxiliaries listing follows\n{abody}"
