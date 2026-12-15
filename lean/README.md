# Sequence Machine in Lean

Lean 4 definitions of OEIS sequences, generated from the formulas found by [Sequence Machine](https://sequencedb.net/).
Each sequence `Axxxxxx` is defined by one of its formulas, its canonical program. Each of its other formulas comes
with a `Spec`: the claim that a program equals the definition of its sequence at every index. A `Spec` has a
theorem `correct` once it is proven.

Every sequence has a page that explains its code, e.g. [A000217 in Lean](https://sequencedb.net/lean/A000217).

## How far a definition is trusted

The provenance of a sequence, `Axxxxxx.provenance`, tells how far its definition is trusted:

- **verified**: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS
  name, parsed automatically) or to an independent definition, e.g. from Mathlib, and every sequence that one uses is
  verified too. A formula that the name only filters or wraps, as in "Primes of the form 2^(2^n) + 27", is not a name
  formula. Lean does not check the parsing of the name.
- **OEIS-proven**, `assumedProven` in the code and the files: the Lean definition is an OEIS formula that is not marked
  as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula.
- **conditional**: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses sequences
  whose definitions are only conditional or conjectured, so it is only correct if theirs are.
- **conjectured**: the Lean definition is a formula that matches the known terms it was checked against, but it is not
  proven.
- **undefined**: none of its formulas qualifies as a definition, so it is an opaque constant: other definitions can use
  it, but Lean knows nothing about its values.

A proof of a `Spec` only shows that the program equals the Lean definition, it is as trusted as the definition.

## Layout

- `SequenceMachineLib/`: the semantics of the operations used by the formulas, e.g. recursions and rounding.
- `Seq/`: the definitions, `def Axxxxxx (n : ℕ) : ℤ`, each given by its canonical program. The bands
  `Seq/B000`, `Seq/B001`, ... are in dependency order: a definition only uses the definitions of earlier bands or
  those before it in its file. `Seq/Opaque/` holds the undefined sequences.
- `Prog/`: the other programs of each sequence with their `Spec` and the `correct` theorems found by tactics, in files
  of 100 sequences, e.g. `Prog/A000/A0002.lean` holds A000200 to A000299.
- `Proof/`: hand-written proofs, one theorem per file. `Proof/A000/A000045.lean` holds the anchor `A000045.anchor`, a
  theorem that the definition equals an independent definition. `Proof/A000/A000217/P<hash>.lean` holds the proof
  `A000217.P<hash>.correct` of one claim in `Prog/`. A proof is used once it is checked to prove its statement with
  no axioms but `propext`, `Classical.choice` and `Quot.sound`. `Proof/A000/A000002/Facts.lean` holds facts, lemmas
  about a sequence with statements that name no program, for other proofs to use. `Proof/Lib/` holds general lemmas
  that proofs share.
- `Tactics/`: the proof tactics that the export tries on every open claim, listed by number in `tactics.tsv`. A
  `.tactic` file is a script with slots that the export fills in for each claim, or only a description for the
  tactics that the export writes itself. A proof found by a tactic is a `correct` theorem in `Prog/`.
- `provenance/`: per sequence, its provenance, the sequences a conditional definition relies on, the module of its
  definition, its canonical program, the name formula that verifies it and its programs, with `?` after the ones
  whose `Spec` is open. Also the provenance of every program that is not conjectured. One file per thousand
  sequences, e.g. `provenance/A000.tsv` for A000000 to A000999 and their programs.
- `statistics.tsv`: the number of sequences, programs and proofs by kind.
- `contributors.tsv`: who contributed the files of `Proof/` and `Tactics/`: per file, the GitHub login and the pull
  request it came with, if any. The Lean page of a sequence shows them with the proof, and the
  [statistics page](https://sequencedb.net/statistics.html) lists the contributors.
- `unused-theorems.tsv`: the hand-written theorems that the project does not use, with the reason: `unchecked` (it
  does not pass its check at this release), `superseded` (a tactic proves the claim too, its proof is used) or
  `ignored` (its program or the definition of its sequence is not in the project). They are not counted as credit.
- `state/`: what the export keeps between releases. `canonical.tsv` holds the canonical program of each sequence and
  `excluded.tsv` the programs never to use. `proof-cache.tsv` holds the hand-written theorems that passed their check
  and `tactic-cache.tsv` the claims that a tactic proved, each with the key it was checked under: a change to the
  proof or its claim changes the key, and the next release checks it again.

Everything except `Proof/` and `Tactics/` is generated by the Sequence Machine export and its checks, which overwrite
changes to these files.

## Contributing

Proofs and tactics are welcome, see [`CONTRIBUTING.md`](../CONTRIBUTING.md): it has all the rules for a proof
file and a tactic.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build Seq Prog Proof
```

`lake exe cache get` downloads the built Mathlib. The whole project is several thousand modules, a full build takes
many CPU hours and more than 20 GB of disk. To build the modules of one sequence, use the script under Reproduce on its
page, which downloads only the files it needs.
