# Sequence Machine in Lean

Lean 4 definitions of OEIS sequences and proofs about them, generated from the formulas that
[Sequence Machine](https://sequencedb.net/) found.

- A sequence is `def Axxxxxx (n : ℕ) : ℤ`, where `n` is its index in the OEIS. It is defined by one of its formulas,
  its **canonical program**.
- Each formula is a **program** `Axxxxxx.P<hash>.a`, which counts from 0. Its **`Spec`** is the claim that it equals the
  definition at every index: `∀ n, P<hash>.a n = Axxxxxx (n + offset)`.
- A proof of a `Spec` is the theorem `Axxxxxx.P<hash>.correct`. It is as trusted as the definition of the sequence.
- A program that is shown to be wrong is **refuted**: it is removed from the database with its `Spec`, and
  [listed](https://sequencedb.net/refuted.html) with what shows it, a term of the OEIS or a proof of
  `¬ Axxxxxx.P<hash>.Spec`.

Every sequence has a page that explains its code, e.g. [A000217 in Lean](https://sequencedb.net/lean/A000217).

## How far a definition is trusted

`Axxxxxx.provenance` tells what the definition is:

- **verified**: proven to equal an independent definition, e.g. from Mathlib (an **anchor**), or the **name formula**,
  the formula in the OEIS name of the sequence. The sequences that this one uses are verified too. The names are parsed
  automatically, Lean does not check that.
- **OEIS-proven**, `assumedProven` in the code: an OEIS formula that is not marked as a conjecture, and that uses only
  verified or OEIS-proven sequences. Lean has not checked it.
- **conditional**: such an OEIS formula that uses conditional or conjectured sequences, so it is correct if their
  definitions are.
- **conjectured**: a formula that matches the known terms, but is not proven.
- **undefined**: no formula qualifies as a definition. Lean knows nothing about the terms, and the programs of the
  sequence have no `Spec`.

## Layout

| Path | Holds |
|---|---|
| `Seq/` | the definitions, in the order in which they use each other. `Seq/Opaque` has the undefined sequences |
| `Prog/` | the programs, their `Spec`s and the proofs found by tactics. `Prog/A000/A0002.lean` has A000200 to A000299 |
| `Proof/` | the hand-written proofs: anchors, proofs of `Spec`s, facts about sequences and shared lemmas |
| `Tactics/` | the proof tactics that the release tries on the open `Spec`s. A proof `sequence_tactic Tactics.<name> ...` runs the script of the tactic for its claim: the template `<name>.tactic` with its slots filled in, or what the function `<name>.lean` writes from the facts of the claim. `Tactics/Generated/` has the modules that the release writes from the templates |
| `SequenceMachineLib/` | the operations of the formulas that Mathlib does not have, e.g. recursions and rounding |
| `provenance/` | the provenance and the programs of each sequence, the open ones with a `?`. The first line of a file explains it |
| `statistics.tsv` | the number of sequences, programs and proofs by kind |
| `contributors.tsv` | who contributed which proofs and tactics |
| `unused-theorems.tsv` | the hand-written theorems that the release does not use, and why |
| `Refuted/` | the proofs that programs are wrong, `theorem Axxxxxx.P<hash>.incorrect : ¬ Axxxxxx.P<hash>.Spec`. Each is checked once, against the commit that its line in `state/excluded.tsv` names, and its program is removed after that: no build includes these files, they are the record |
| `state/` | what one release keeps for the next, e.g. which proofs passed. `state/excluded.tsv` lists the refuted programs: the formula, where it differs and the evidence |

Contributions go in `Proof/`, `Tactics/` and `Refuted/`, see [`CONTRIBUTING.md`](../CONTRIBUTING.md). Everything else is
overwritten at every release.

`Proof/`, `Tactics/` and `SequenceMachineLib/` are under Apache 2.0, the rest is under CC BY-SA 4.0, see
[License](../README.md#license).

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build Seq Prog Proof
```

This takes many CPU hours and more than 50 GB of disk. To build one sequence, use the script under Reproduce on its page.
For most sequences it still compiles nearly all of `Seq/`, about 11 CPU hours.
