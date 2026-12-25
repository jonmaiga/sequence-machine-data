# Sequence Machine Data

The data of [Sequence Machine](https://sequencedb.net/): formulas for the sequences of N. J. A. Sloane's
[On-Line Encyclopedia of Integer Sequences®](https://oeis.org/) (OEIS), and proofs about them in Lean.

[`oeis/`](oeis/) has up to three files for each sequence, e.g. in `oeis/A000/` for A000045:

- `A000045.meta.json`: its name and other data of its OEIS entry.
- `A000045.terms.txt`: its terms, stored with Git LFS. Many are extended with
  [jOEIS](https://github.com/archmageirvine/joeis) by Sean A. Irvine and Georg Fischer.
- `A000045.programs.json`: its formulas. Most were found by testing combinations of operations and only match the known
  terms, so they are conjectures. The ones with tags are from the OEIS: `proven` if it states the formula as a fact,
  `oeis-conjecture` if it marks it as a conjecture, and `definition` if it is the formula in the name of the sequence.

[`lean/`](lean/) is a Lean 4 project with definitions of the sequences, the claims that their formulas are right, and the
proofs found so far, see its [README](lean/README.md). More proofs are welcome, see
[`CONTRIBUTING.md`](CONTRIBUTING.md).

## License

- **[Apache 2.0](LICENSE-APACHE)**, as Mathlib: the proofs, the tactics and the other code in
  [`lean/Proof/`](lean/Proof/), [`lean/Tactics/`](lean/Tactics/), `lean/SequenceMachineLib/`,
  `lean/SequenceMachineLib.lean` and `.github/`.
- **[CC BY-SA 4.0](LICENSE)**, as the OEIS: everything else, i.e. the sequences and formulas in `oeis/`, and the files
  in `lean/` that are generated from them, e.g. in `Seq/` and `Prog/`.

Text of the OEIS in the Apache-licensed files, e.g. the name of a sequence in a comment, stays under CC BY-SA 4.0.
