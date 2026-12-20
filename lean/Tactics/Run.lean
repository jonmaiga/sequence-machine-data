import Lean

/-! The proof tactics of the Lean project as functions. A tactic is a function from a claim (`Claim`) to the text of its
script, and `sequence_tactic Tactics.<name> ...` in a proof runs that script where it stands: the script is in the
file of the tactic once, not in every proof. -/

namespace SequenceTactics
open Lean Elab Tactic

/-- The version of how a script is run: the position and the recursion depth of its steps, how its text is parsed
and indented, how the slots of a template are filled in. Raise it with a change of any of these, and when in doubt:
scripts/leancheck.py then tries the attempts again that failed before. Not with a change that leaves all of them as
they are, e.g. new syntax beside the old. -/
def version : Nat := 1

/-- The value of a fact of a claim: a number, a name, or a list of values. -/
inductive Fact where
  | number (value : Int)
  | name (value : String)
  | list (values : List Fact)
  deriving Inhabited, BEq

/-- What a tactic is told about the claim it is tried on: the sequence, the definitions of the program and of the
canonical program, the sequences that they reference with the definitions of those, and the facts that the export
found for the tactic, by name. -/
structure Claim where
  sequence : String
  definitions : List String
  references : List String
  facts : List (String × Fact) := []

namespace Claim

def fact? (c : Claim) (key : String) : Option Fact := (c.facts.find? (·.1 == key)).map (·.2)

/-- A fact that is a number. -/
def number? (c : Claim) (key : String) : Option Int :=
  match c.fact? key with
  | some (.number i) => some i
  | _ => none

/-- A fact that is a name. -/
def name? (c : Claim) (key : String) : Option String :=
  match c.fact? key with
  | some (.name s) => some s
  | _ => none

/-- A fact that is a list of numbers. -/
def numbers? (c : Claim) (key : String) : Option (List Int) :=
  match c.fact? key with
  | some (.list xs) => xs.mapM fun | .number i => some i | _ => none
  | _ => none

/-- A fact that is a list of names. -/
def names? (c : Claim) (key : String) : Option (List String) :=
  match c.fact? key with
  | some (.list xs) => xs.mapM fun | .name s => some s | _ => none
  | _ => none

end Claim

/-- The script of a template: its slots filled in. None when it uses the references and the claim has none. -/
def fill (template : String) (c : Claim) : Option String :=
  if (template.splitOn "{references}").length > 1 && c.references.isEmpty then none
  else some (((template.replace "{sequence}" c.sequence).replace "{definitions}" (", ".intercalate c.definitions)).replace
    "{references}" (", ".intercalate c.references))

/-- The text of a script as it stands in the proof of a theorem, after `by` and two spaces. -/
def indent (script : String) : String := script.replace "\n" "\n  "

/-- A fact in a call: `3`, `-3`, a name in quotes (a bare word may be a keyword of Lean) or a list `[1, [2, 3]]`. -/
declare_syntax_cat sequenceFact
syntax num : sequenceFact
syntax "-" num : sequenceFact
syntax str : sequenceFact
syntax "[" sequenceFact,* "]" : sequenceFact
syntax sequenceFactEntry := ident " := " sequenceFact

/-- `sequence_tactic Tactics.name [sequence] [definitions] [references] {fact := value, ...}` runs the script that
the function `Tactics.name` gives for the claim. The facts may be left out. -/
syntax (name := sequenceTactic) "sequence_tactic " ident " [" ident,* "]" " [" ident,* "]" " [" ident,* "]"
  (" {" sequenceFactEntry,* "}")? : tactic

partial def toFact : Syntax → Except String Fact
  | `(sequenceFact| $n:num) => pure (.number (Int.ofNat n.getNat))
  | `(sequenceFact| - $n:num) => pure (.number (-(Int.ofNat n.getNat)))
  | `(sequenceFact| $s:str) => pure (.name s.getString)
  | `(sequenceFact| [$xs,*]) => do pure (.list (← xs.getElems.toList.mapM fun x => toFact x.raw))
  | stx => throw s!"not a fact: {stx}"

/-- Runs a script as if its text stood where the call stands.

Every node of the script gets the position of the call: the text has positions of its own, and Lean would report an
error of the script at that offset of the file. The position is the one that the syntax of a macro gets (synthetic,
not canonical). With a canonical one the linters take all steps of the script for one piece of text of the file, and
the linter of unused simp arguments fails a proof that has two `simp` with lists of different length.

The steps run as the steps of the proof, not as a block inside the call, and one level up in Lean's count of the
recursion depth: the call is a step itself, so a step of the script starts at the depth where it would start
written out. Deeper, a `simp` close to `maxRecDepth` fails in the call and not written out. -/
def runScript (script : String) : TacticM Unit := do
  let ref ← getRef
  -- A block, with every step of the script in the same column.
  match Parser.runParserCategory (← getEnv) `tactic ("(\n  " ++ indent script ++ ")") with
  | .error e => throwError "the script does not parse: {e}"
  | .ok stx =>
    let info := SourceInfo.fromRef ref
    -- stx is `( steps )`: paren, tacticSeq, tacticSeq1Indented, the steps.
    let steps := (stx.rewriteBottomUp fun s => s.setInfo info)[1][0][0]
    withTheReader Core.Context (fun c => { c with currRecDepth := c.currRecDepth - 1 }) (evalSepTactics steps)

/-- The elaborator of `sequence_tactic name ...` for the script function of the tactic `name`. -/
def elabWith (name : Name) (script : Claim → Option String) : Tactic := fun stx => do
  match stx with
  | `(tactic| sequence_tactic $n:ident [$s,*] [$d,*] [$r,*] $[{ $fs,* }]?) =>
    unless n.getId == name do throwUnsupportedSyntax
    let names (xs : Array (TSyntax `ident)) : List String := xs.toList.map (·.getId.toString)
    let mut facts : List (String × Fact) := []
    for f in (fs.map (·.getElems)).getD #[] do
      match f with
      | `(sequenceFactEntry| $k:ident := $v) =>
        match toFact v with
        | .ok fact => facts := facts ++ [(k.getId.toString, fact)]
        | .error e => throwError e
      | _ => throwError "not a fact: {f}"
    match script { sequence := ", ".intercalate (names s.getElems), definitions := names d.getElems,
                   references := names r.getElems, facts } with
    | some text => runScript text
    | none => throwError "the tactic {name} does not apply to this claim"
  | _ => throwUnsupportedSyntax

/-- `register_sequence_tactic Tactics.name` makes `sequence_tactic Tactics.name ...` run the script function
`Tactics.name`. The name has a namespace so that a tactic may be called as a keyword of Lean (`unfold`).
There is no elaborator for an unknown name: Lean tries the elaborators in the order they were declared and reports
the first error, so one that always fails would replace the error of the script. -/
macro "register_sequence_tactic " name:ident : command =>
  let elaborator := mkIdent (name.getId ++ `elaborator)
  let script := mkIdent (`_root_ ++ name.getId)
  -- The kind as a plain name: a name of the quotation gets the scope of the macro, which the attribute does not strip.
  let kind := mkIdent `SequenceTactics.sequenceTactic
  `(@[tactic $kind] def $elaborator : Lean.Elab.Tactic.Tactic :=
      SequenceTactics.elabWith $(quote name.getId) $script)

end SequenceTactics
