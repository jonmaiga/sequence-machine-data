import Lean

/-! The proof tactics of the Lean project as functions. A tactic is a function from a claim (`Claim`) to the text of its
script, and `sequence_tactic Tactics.<name> ...` in a proof runs that script where it stands: the script is in the
file of the tactic once, not in every proof. -/

namespace SequenceTactics
open Lean Elab Tactic

/-- What a tactic is told about the claim it is tried on: the sequence, the definitions of the program and of the
canonical program, and the sequences that they reference with the definitions of those. -/
structure Claim where
  sequence : String
  definitions : List String
  references : List String

/-- The script of a template: its slots filled in. None when it uses the references and the claim has none. -/
def fill (template : String) (c : Claim) : Option String :=
  if (template.splitOn "{references}").length > 1 && c.references.isEmpty then none
  else some (((template.replace "{sequence}" c.sequence).replace "{definitions}" (", ".intercalate c.definitions)).replace
    "{references}" (", ".intercalate c.references))

/-- The text of a script as it stands in the proof of a theorem, after `by` and two spaces. -/
def indent (script : String) : String := script.replace "\n" "\n  "

/-- `sequence_tactic Tactics.name [sequence] [definitions] [references]` runs the script that the function
`Tactics.name` gives for the claim. -/
syntax (name := sequenceTactic) "sequence_tactic " ident " [" ident,* "]" " [" ident,* "]" " [" ident,* "]" : tactic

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
  | `(tactic| sequence_tactic $n:ident [$s,*] [$d,*] [$r,*]) =>
    unless n.getId == name do throwUnsupportedSyntax
    let names (xs : Array (TSyntax `ident)) : List String := xs.toList.map (·.getId.toString)
    match script { sequence := ", ".intercalate (names s.getElems), definitions := names d.getElems,
                   references := names r.getElems } with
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
