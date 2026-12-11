import Mathlib
import SequenceMachineLib

/-! Prints the tables `COMMAND_WORDS`, `GLUE_TOKENS` and `QUOTE_TOKENS` of check_proofs.py, from the syntax of Lean,
Mathlib and the other packages of the project, also the syntax that only an `open` turns on. Run it after a change of
the toolchain or of Mathlib and paste the output over the tables:

    cd lean && lake env lean ../.github/scripts/lean_tables.lean
-/

open Lean Parser

/-- The token ends in a name or a number that does not start it, as check_proofs.py reads it: text after such a token
would be read as part of that name. -/
def isGlue (token : String) : Bool := Id.run do
  let chars := token.toList.toArray
  let mut inWord := false
  let mut start := 0
  for i in [0:chars.size] do
    let c := chars[i]!
    if inWord then
      unless isIdRest c || (c == '.' && i + 1 < chars.size && isIdFirst chars[i + 1]!) do
        inWord := false
    else if isIdFirst c || c.isDigit then
      inWord := true
      start := i
  return inWord && start > 0

/-- A Python string of the words, in lines of at most 120 columns. -/
def pythonWords (name : String) (words : Array String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut line := ""
  for word in words.qsort (· < ·) do
    if line.length + word.length + 1 > 120 then
      lines := lines.push line
      line := ""
    line := if line.isEmpty then word else line ++ " " ++ word
  return name ++ " = r\"\"\"\n" ++ "\n".intercalate (lines.push line).toList ++ "\n\"\"\".split()\n"

#eval show CoreM Unit from do
  let env ← getEnv
  let mut tokens : Std.HashSet String := {}
  let mut commands : Std.HashSet String := {}
  for token in (getTokenTable env).findPrefix "" do
    tokens := tokens.insert token
  let some category := (parserExtension.getState env).categories.find? `command
    | throwError "no command category"
  unless category.tables.leadingParsers.isEmpty do
    throwError "a command starts with no fixed token, check_proofs.py cannot find it"
  for (token, _) in category.tables.leadingTable do
    commands := commands.insert (token.toString (escape := false))
  -- The syntax of a namespace, on after `open`.
  for (_, entries) in (parserExtension.ext.getState env).scopedEntries.map.toList do
    for entry in entries do
      match entry with
      | .token token => tokens := tokens.insert token
      | .parser `command _ _ parser _ =>
        match parser.info.firstTokens with
        | .tokens first | .optTokens first => commands := first.foldl (·.insert ·) commands
        | _ => throwError "a command starts with no fixed token, check_proofs.py cannot find it"
      | _ => pure ()
  for token in tokens do
    -- A quote or the start of a comment inside a token: the script would take it for a string or a comment.
    if token != "/--" && (token.contains '"' || token.contains ' ' || (token.drop 1).contains "--"
        || (token.drop 1).contains "/-") then
      throwError "check_proofs.py cannot read files with the token {token}"
    -- check_proofs.py takes a `'` after these for the start of a character.
    if ["('", ",'", "['"].any fun s => (token.splitOn s).length > 1 then
      throwError "check_proofs.py cannot read files with the token {token}"
  -- Commands that start with `#`, `@[` or a comment have rules of their own.
  let words := commands.toArray.filter fun c => isIdFirst c.front
  let glue := tokens.toArray.filter fun t => isGlue t && !t.startsWith "#"
  -- Notations that end in `'`, no names. Lean itself has `]'`, check_proofs.py knows it.
  let quote := tokens.toArray.filter fun t =>
    t.endsWith "'" && t != "]'" && !(isIdFirst t.front && t.all isIdRest)
  IO.println (pythonWords "COMMAND_WORDS" words)
  IO.println (pythonWords "GLUE_TOKENS" glue)
  IO.println (pythonWords "QUOTE_TOKENS" quote)
