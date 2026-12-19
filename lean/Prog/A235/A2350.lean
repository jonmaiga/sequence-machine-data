import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A235000: Primes which become palindromic primes when the digits are rotated once to the right.

The programs for A235000, there is no canonical definition to state claims against.
-/

/-! ## A235000.P7995968556883661346

`∩[A129621(n+1), A048307(n)]`
-/

namespace A235000.P7995968556883661346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048307 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235000.P7995968556883661346

/-! ## A235000.P8673831475332134949

`∩[A238647(n+1), A048307(n)]`
-/

namespace A235000.P8673831475332134949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238647 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048307 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235000.P8673831475332134949

/-! ## A235000.P2032708557421468145

`∩[A000040(A204388(n+1)), A182051(n+1)]`
-/

namespace A235000.P2032708557421468145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A204388 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235000.P2032708557421468145

/-!
# A235001: Odious squares.

The programs for A235001, the canonical program `A235001.P5386256768261346497` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235001 has offset 1).

The definition of A235001 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A235331, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A235001.P5386256768261346497

`A235331(n+1)²`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A235001

/-- `A235331(n+1)²` -/
def P5386256768261346497.Spec : Prop :=
  ∀ n, P5386256768261346497.a n = A235001 (n + 1)

theorem P5386256768261346497.correct : P5386256768261346497.Spec := by
  intro n
  simp only [A235001, Nat.add_sub_cancel]

end A235001

/-! ## A235001.P4979446370708647522

`lt[0, A228039(n)]²`
-/

namespace A235001.P4979446370708647522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228039 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2

end

end A235001.P4979446370708647522

namespace A235001

/-- `lt[0, A228039(n)]²` -/
def P4979446370708647522.Spec : Prop :=
  ∀ n, (P4979446370708647522.a n : ℤ) = A235001 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4979446370708647522.correct : P4979446370708647522.Spec := by
  intro n
  simp only [A235001, Nat.add_sub_cancel, A235001.P4979446370708647522.f1, A235001.P4979446370708647522.f2, A235001.P4979446370708647522.a, A235001.P5386256768261346497.a, A228039, A228039.P4227557278893953699.a, A235331, A235331.P13697845872149498502.f1, A235331.P13697845872149498502.f2, A235331.P13697845872149498502.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A235001

/-! ## A235001.P11466139346612983220

`comp[A298879(1+n)]²`
-/

namespace A235001.P11466139346612983220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298879 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n ^ 2

end

end A235001.P11466139346612983220

namespace A235001

/-- `comp[A298879(1+n)]²` -/
def P11466139346612983220.Spec : Prop :=
  ∀ n, (P11466139346612983220.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P6822451664786961993

`record[((n+1)*A228039(n+1))²]`
-/

namespace A235001.P6822451664786961993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A228039 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235001.P6822451664786961993

namespace A235001

/-- `record[((n+1)*A228039(n+1))²]` -/
def P6822451664786961993.Spec : Prop :=
  ∀ n, P6822451664786961993.a n = A235001 (n + 1)

end A235001

/-! ## A235001.P17113869360333925586

`A235331(A000027(n+1))*A235331(n+1)`
-/

namespace A235001.P17113869360333925586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235331 (A000027 (n + 1)).toNat * A235331 (n + 1)

end

end A235001.P17113869360333925586

namespace A235001

/-- `A235331(A000027(n+1))*A235331(n+1)` -/
def P17113869360333925586.Spec : Prop :=
  ∀ n, P17113869360333925586.a n = A235001 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17113869360333925586.correct : P17113869360333925586.Spec := by
  sequence_tactic Tactics.window7_closers_references [A235001] [A235001.P17113869360333925586.a, A235001.P5386256768261346497.a] [A000027, A000027.P10331202704469894836.a, A235331, A235331.P13697845872149498502.f1, A235331.P13697845872149498502.f2, A235331.P13697845872149498502.a, A228039, A228039.P4227557278893953699.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a]

end A235001

/-! ## A235001.P10534055577154917789

`lt[0, A159918(n)%2]²`
-/

namespace A235001.P10534055577154917789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159918 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2

end

end A235001.P10534055577154917789

namespace A235001

/-- `lt[0, A159918(n)%2]²` -/
def P10534055577154917789.Spec : Prop :=
  ∀ n, (P10534055577154917789.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P4421475304248438570

`A000290(eq[1, A228039(n)])`
-/

namespace A235001.P4421475304248438570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A235001.P4421475304248438570

namespace A235001

/-- `A000290(eq[1, A228039(n)])` -/
def P4421475304248438570.Spec : Prop :=
  ∀ n, P4421475304248438570.a n = A235001 (n + 1)

end A235001

/-! ## A235001.P8420356814415622263

`eq[0, A059841(A159918(n))]²`
-/

namespace A235001.P8420356814415622263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A159918 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A235001.P8420356814415622263

namespace A235001

/-- `eq[0, A059841(A159918(n))]²` -/
def P8420356814415622263.Spec : Prop :=
  ∀ n, (P8420356814415622263.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P3710766869040578625

`∩[A230745(n+1), n²]`
-/

namespace A235001.P3710766869040578625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A235001.P3710766869040578625

namespace A235001

/-- `∩[A230745(n+1), n²]` -/
def P3710766869040578625.Spec : Prop :=
  ∀ n, (P3710766869040578625.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P8483692311561481085

`∩[A000290(n), A230745(n+1)]`
-/

namespace A235001.P8483692311561481085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235001.P8483692311561481085

namespace A235001

/-- `∩[A000290(n), A230745(n+1)]` -/
def P8483692311561481085.Spec : Prop :=
  ∀ n, (P8483692311561481085.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P2634688807967275912

`∩[A188915(n), A230745(n+1)]`
-/

namespace A235001.P2634688807967275912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188915 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235001.P2634688807967275912

namespace A235001

/-- `∩[A188915(n), A230745(n+1)]` -/
def P2634688807967275912.Spec : Prop :=
  ∀ n, (P2634688807967275912.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P8205729394716687584

`∩[A028982(n+1), A230745(n+1)]`
-/

namespace A235001.P8205729394716687584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235001.P8205729394716687584

namespace A235001

/-- `∩[A028982(n+1), A230745(n+1)]` -/
def P8205729394716687584.Spec : Prop :=
  ∀ n, (P8205729394716687584.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P16835630765098705231

`∩[A138326(n+1), A230745(n+1)]`
-/

namespace A235001.P16835630765098705231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235001.P16835630765098705231

namespace A235001

/-- `∩[A138326(n+1), A230745(n+1)]` -/
def P16835630765098705231.Spec : Prop :=
  ∀ n, (P16835630765098705231.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P11591602580212192501

`filter[A230745(n+1), A053866(#)]`
-/

namespace A235001.P11591602580212192501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230745 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053866 (f1 j).toNat = 1) n)

end

end A235001.P11591602580212192501

namespace A235001

/-- `filter[A230745(n+1), A053866(#)]` -/
def P11591602580212192501.Spec : Prop :=
  ∀ n, P11591602580212192501.a n = A235001 (n + 1)

end A235001

/-! ## A235001.P15088387841296941790

`eq[1, A010060(A004652(n))]²`
-/

namespace A235001.P15088387841296941790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A004652 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A235001.P15088387841296941790

namespace A235001

/-- `eq[1, A010060(A004652(n))]²` -/
def P15088387841296941790.Spec : Prop :=
  ∀ n, (P15088387841296941790.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P5760398175239900712

`eq[2, A001285(A008811(n))]²`
-/

namespace A235001.P5760398175239900712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A008811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A235001.P5760398175239900712

namespace A235001

/-- `eq[2, A001285(A008811(n))]²` -/
def P5760398175239900712.Spec : Prop :=
  ∀ n, (P5760398175239900712.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P3179512429689334777

`eq[1, A010060(A000982(n))]²`
-/

namespace A235001.P3179512429689334777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A000982 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A235001.P3179512429689334777

namespace A235001

/-- `eq[1, A010060(A000982(n))]²` -/
def P3179512429689334777.Spec : Prop :=
  ∀ n, (P3179512429689334777.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P13681697458614686334

`∩[A091855(n+1), n²]`
-/

namespace A235001.P13681697458614686334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091855 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A235001.P13681697458614686334

namespace A235001

/-- `∩[A091855(n+1), n²]` -/
def P13681697458614686334.Spec : Prop :=
  ∀ n, (P13681697458614686334.a n : ℤ) = A235001 (n + 1)

end A235001

/-! ## A235001.P14317339929995057248

`filter[A091855(n+1), A053866(#)]`
-/

namespace A235001.P14317339929995057248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053866 (f1 j).toNat = 1) n)

end

end A235001.P14317339929995057248

namespace A235001

/-- `filter[A091855(n+1), A053866(#)]` -/
def P14317339929995057248.Spec : Prop :=
  ∀ n, P14317339929995057248.a n = A235001 (n + 1)

end A235001

/-! ## A235001.P18081875170523976020

`∩[A000290(n), A091855(n+1)]`
-/

namespace A235001.P18081875170523976020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091855 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235001.P18081875170523976020

namespace A235001

/-- `∩[A000290(n), A091855(n+1)]` -/
def P18081875170523976020.Spec : Prop :=
  ∀ n, (P18081875170523976020.a n : ℤ) = A235001 (n + 1)

end A235001

/-!
# A235002: Number of (n+1) X (1+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235002, there is no canonical definition to state claims against.
-/

/-! ## A235002.P2213221201910463850

`A235007(∑[n]+1)`
-/

namespace A235002.P2213221201910463850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235002.P2213221201910463850

/-! ## A235002.P17899342018928347789

`record[A235007(A072735(n)+1)]`
-/

namespace A235002.P17899342018928347789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A072735 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235002.P17899342018928347789

/-! ## A235002.P11156191381879320848

`record[A235007(A114091(n+1))]`
-/

namespace A235002.P11156191381879320848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235002.P11156191381879320848

/-! ## A235002.P14209968933942139179

`record[A235007(A267104(n+1))]`
-/

namespace A235002.P14209968933942139179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A267104 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235002.P14209968933942139179

/-!
# A235003: Number of (n+1) X (2+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235003, there is no canonical definition to state claims against.
-/

/-! ## A235003.P270097961180612754

`A235007(∑[1+n]+2)`
-/

namespace A235003.P270097961180612754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235003.P270097961180612754

/-! ## A235003.P15463032939271313058

`record[A235007(A114091(n+1)+1)]`
-/

namespace A235003.P15463032939271313058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235003.P15463032939271313058

/-! ## A235003.P15308062723134442954

`record[A010054(n)*A235007(n+2)]`
-/

namespace A235003.P15308062723134442954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235007 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235003.P15308062723134442954

/-! ## A235003.P13067147671373992356

`record[root(A235007(n+2), A013610(n))]`
-/

namespace A235003.P13067147671373992356
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A235007 (n + 2) : ℝ) ^ (1 / (A013610 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235003.P13067147671373992356

/-! ## A235003.P1899049568320342785

`record[root(A235007(n+2), A013612(n))]`
-/

namespace A235003.P1899049568320342785
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A235007 (n + 2) : ℝ) ^ (1 / (A013612 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235003.P1899049568320342785

/-!
# A235004: Number of (n+1) X (3+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235004, there is no canonical definition to state claims against.
-/

/-! ## A235004.P17142742517408714913

`A235007(∑[n+2]+4)`
-/

namespace A235004.P17142742517408714913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235004.P17142742517408714913

/-!
# A235005: Number of (n+1) X (4+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235005, there is no canonical definition to state claims against.
-/

/-! ## A235005.P13750967573029901770

`A235007(A374004(n+1))`
-/

namespace A235005.P13750967573029901770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A374004 (n + 1)).toNat

end

end A235005.P13750967573029901770

/-! ## A235005.P1178847933750446657

`A235007(A141214(n+1))`
-/

namespace A235005.P1178847933750446657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A141214 (n + 1)).toNat

end

end A235005.P1178847933750446657

/-!
# A235006: Number of (n+1) X (5+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235006, there is no canonical definition to state claims against.
-/

/-! ## A235006.P7217171798685527440

`A235007(A374005(n+1))`
-/

namespace A235006.P7217171798685527440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235007 (A374005 (n + 1)).toNat

end

end A235006.P7217171798685527440

/-!
# A235010: Number of (n+1) X (n+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235010, there is no canonical definition to state claims against.
-/

/-! ## A235010.P5934026666322977211

`A235017(∑[4*n]+1)`
-/

namespace A235010.P5934026666322977211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235010.P5934026666322977211

/-! ## A235010.P11840451904669830552

`record[A235017(A003602((n+1)²))]`
-/

namespace A235010.P11840451904669830552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (A003602 ((n + 1) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235010.P11840451904669830552

/-! ## A235010.P8005769981017497999

`record[A003982(n)*A235017(n+1)]`
-/

namespace A235010.P8005769981017497999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235017 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235010.P8005769981017497999

/-! ## A235010.P10028472545356672553

`record[A214505(n)*A235017(n+1)]`
-/

namespace A235010.P10028472545356672553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A235017 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235010.P10028472545356672553

/-!
# A235011: Number of (n+1) X (2+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235011, the canonical program `A235011.P12462568280131026712` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235011 has offset 1).

The definition of A235011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 240 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235011.P12462568280131026712

`ogf((104-88x-600x^2+208x^3+832x^4)/(1-3x-4x^2+14x^3+4x^4-16x^5))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235011

/-- `ogf((104-88x-600x^2+208x^3+832x^4)/(1-3x-4x^2+14x^3+4x^4-16x^5))` -/
def P12462568280131026712.Spec : Prop :=
  ∀ n, P12462568280131026712.a n = A235011 (n + 1)

theorem P12462568280131026712.correct : P12462568280131026712.Spec := by
  intro n
  simp only [A235011, Nat.add_sub_cancel]

end A235011

/-! ## A235011.P3314427284464203684

`A235017(∑[n+1]+2)`
-/

namespace A235011.P3314427284464203684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235011.P3314427284464203684

namespace A235011

/-- `A235017(∑[n+1]+2)` -/
def P3314427284464203684.Spec : Prop :=
  ∀ n, P3314427284464203684.a n = A235011 (n + 1)

end A235011

/-! ## A235011.P11996428299190839175

`record[A010054(n)*A235017(n+2)]`
-/

namespace A235011.P11996428299190839175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235017 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235011.P11996428299190839175

namespace A235011

/-- `record[A010054(n)*A235017(n+2)]` -/
def P11996428299190839175.Spec : Prop :=
  ∀ n, P11996428299190839175.a n = A235011 (n + 1)

end A235011

/-! ## A235011.P12398757527356708466

`record[gcd(A002262(n), A235017(n+2))]`
-/

namespace A235011.P12398757527356708466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A235017 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235011.P12398757527356708466

namespace A235011

/-- `record[gcd(A002262(n), A235017(n+2))]` -/
def P12398757527356708466.Spec : Prop :=
  ∀ n, (P12398757527356708466.a n : ℤ) = A235011 (n + 1)

end A235011

/-!
# A235012: Number of (n+1) X (3+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235012, there is no canonical definition to state claims against.
-/

/-! ## A235012.P10608722356856557585

`A235017(∑[n+2]+4)`
-/

namespace A235012.P10608722356856557585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235012.P10608722356856557585

/-!
# A235013: Number of (n+1) X (4+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235013, there is no canonical definition to state claims against.
-/

/-! ## A235013.P9853405362259893125

`A235017(∑[n+3]+7)`
-/

namespace A235013.P9853405362259893125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235013.P9853405362259893125

/-!
# A235014: Number of (n+1) X (5+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235014, there is no canonical definition to state claims against.
-/

/-! ## A235014.P7994678055552393480

`A235017(∑[n+2]+13+n+n)`
-/

namespace A235014.P7994678055552393480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (∑ j ∈ Finset.range (n + 1), f1 j + 13 + n + n)

end

end A235014.P7994678055552393480

/-!
# A235015: Number of (n+1) X (6+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235015, there is no canonical definition to state claims against.
-/

/-! ## A235015.P7749196951400897983

`A235017(A374007(n+1))`
-/

namespace A235015.P7749196951400897983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (A374007 (n + 1)).toNat

end

end A235015.P7749196951400897983

/-!
# A235016: Number of (n+1) X (7+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235016, there is no canonical definition to state claims against.
-/

/-! ## A235016.P16635357045831401015

`A235017(A374008(n+1))`
-/

namespace A235016.P16635357045831401015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235017 (A374008 (n + 1)).toNat

end

end A235016.P16635357045831401015

/-!
# A235017: T(n,k) is the number of (n+1) X (k+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235017, there is no canonical definition to state claims against.
-/

/-! ## A235017.P7688908615050245827

`A235301(n+1)-A000120(A186962(n+1))`
-/

namespace A235017.P7688908615050245827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235301 (n + 1) - A000120 (A186962 (n + 1)).toNat

end

end A235017.P7688908615050245827

/-!
# A235018: Number of (n+1) X (n+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235018, there is no canonical definition to state claims against.
-/

/-! ## A235018.P18288493868149315068

`A235026(∑[4*n]+1)`
-/

namespace A235018.P18288493868149315068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235018.P18288493868149315068

/-! ## A235018.P4309399017406691695

`record[A235026(A330613(n+1))]`
-/

namespace A235018.P4309399017406691695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235018.P4309399017406691695

/-! ## A235018.P13154083310084830982

`record[A003982(n)*A235026(n+1)]`
-/

namespace A235018.P13154083310084830982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235026 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235018.P13154083310084830982

/-! ## A235018.P3771826123108567097

`record[gcd(A003987(n), A235026(n+1))]`
-/

namespace A235018.P3771826123108567097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A235026 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235018.P3771826123108567097

/-!
# A235019: Number of (n+1) X (1+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235019, there is no canonical definition to state claims against.
-/

/-! ## A235019.P9047903268744203694

`A235026(∑[n]+1)`
-/

namespace A235019.P9047903268744203694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235019.P9047903268744203694

/-! ## A235019.P17597855570084837546

`record[A235026(n+1)]`
-/

namespace A235019.P17597855570084837546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235019.P17597855570084837546

/-!
# A235020: Number of (n+1) X (2+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235020, there is no canonical definition to state claims against.
-/

/-! ## A235020.P13491201061518952336

`A235026(∑[n+1]+2)`
-/

namespace A235020.P13491201061518952336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235020.P13491201061518952336

/-! ## A235020.P18040491279972982819

`record[A010054(n)*A235026(n+2)]`
-/

namespace A235020.P18040491279972982819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235026 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235020.P18040491279972982819

/-!
# A235021: Number of (n+1) X (3+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235021, there is no canonical definition to state claims against.
-/

/-! ## A235021.P5662182233618580816

`A235026(∑[n+2]+4)`
-/

namespace A235021.P5662182233618580816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235021.P5662182233618580816

/-! ## A235021.P18042112493225676690

`record[A235026(A198455(n+1)+4)]`
-/

namespace A235021.P18042112493225676690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A198455 (n + 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235021.P18042112493225676690

/-!
# A235022: Number of (n+1) X (4+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235022, there is no canonical definition to state claims against.
-/

/-! ## A235022.P4659022699928135977

`A235026(∑[n+3]+7)`
-/

namespace A235022.P4659022699928135977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235022.P4659022699928135977

/-! ## A235022.P17855790895652708379

`lcm(2, A235026(eq[5, A131818(n+1)]))`
-/

namespace A235022.P17855790895652708379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A235026 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n))

end

end A235022.P17855790895652708379

/-! ## A235022.P8696596296005512129

`A235026(eq[5, A131818(n+1)])+A025438(n)`
-/

namespace A235022.P8696596296005512129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + A025438 n

end

end A235022.P8696596296005512129

/-! ## A235022.P10293928105114264688

`A235026(eq[5, A131818(n+1)])+A025469(n)`
-/

namespace A235022.P10293928105114264688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + A025469 n

end

end A235022.P10293928105114264688

/-! ## A235022.P15750010760745904841

`A235044(n)+A235026(eq[5, A131818(n+1)])`
-/

namespace A235022.P15750010760745904841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235044 n + A235026 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A235022.P15750010760745904841

/-!
# A235023: Number of (n+1) X (5+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235023, there is no canonical definition to state claims against.
-/

/-! ## A235023.P16968643349235971784

`A235026(∑[n+4]+11)`
-/

namespace A235023.P16968643349235971784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A235023.P16968643349235971784

/-! ## A235023.P2295593309226563763

`record[A235026(C(abs(2-n)+3, 2)+5)]`
-/

namespace A235023.P2295593309226563763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (Nat.choose (|2 - (n : ℤ)| + 3).toNat 2 + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235023.P2295593309226563763

/-!
# A235024: Number of (n+1) X (6+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235024, there is no canonical definition to state claims against.
-/

/-! ## A235024.P2932081112233300306

`A235026(A166136(n+4))`
-/

namespace A235024.P2932081112233300306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A166136 (n + 4)).toNat

end

end A235024.P2932081112233300306

/-! ## A235024.P12834274109152268721

`A235026(A374007(n+1))`
-/

namespace A235024.P12834274109152268721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A374007 (n + 1)).toNat

end

end A235024.P12834274109152268721

/-!
# A235025: Number of (n+1) X (7+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235025, there is no canonical definition to state claims against.
-/

/-! ## A235025.P14127649117256502100

`A235026(A167487(n+5))`
-/

namespace A235025.P14127649117256502100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A167487 (n + 5)).toNat

end

end A235025.P14127649117256502100

/-! ## A235025.P474536201814394782

`A235026(A374008(n+1))`
-/

namespace A235025.P474536201814394782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235026 (A374008 (n + 1)).toNat

end

end A235025.P474536201814394782

/-!
# A235027: Reverse the bits of prime divisors of n (with 2 -> 2), and multiply together: a(0)=0, a(1)=1, a(2)=2, a(p) = revbits(p) for odd primes p, a(u*v) = a(u) * a(v) for composites.

The programs for A235027, the canonical program `A235027.P14291777647997572280` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235027 has offset 0).

The definition of A235027 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056539, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A235027.P14291777647997572280

`A056539(A020639(n))*a(n/A020639(n))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A235027

/-- `A056539(A020639(n))*a(n/A020639(n))` -/
def P14291777647997572280.Spec : Prop :=
  ∀ n, P14291777647997572280.a n = A235027 n

theorem P14291777647997572280.correct : P14291777647997572280.Spec := by
  intro n
  simp only [A235027]

end A235027

/-!
# A235028: Fixed points of A235027.

The programs for A235028, the canonical program `A235028.P17084068919913851831` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235028 has offset 1).

The definition of A235028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 945 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235028.P17084068919913851831

`eq[n, A235027(n)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A235028

/-- `eq[n, A235027(n)]` -/
def P17084068919913851831.Spec : Prop :=
  ∀ n, (P17084068919913851831.a n : ℤ) = A235028 (n + 1)

theorem P17084068919913851831.correct : P17084068919913851831.Spec := by
  intro n
  simp only [A235028, Nat.add_sub_cancel]

end A235028

/-! ## A235028.P7694549028468995173

`lt[xor(n, A235027(A028310(n))), 2]`
-/

namespace A235028.P7694549028468995173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A235027 (A028310 n).toNat)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235028.P7694549028468995173

namespace A235028

/-- `lt[xor(n, A235027(A028310(n))), 2]` -/
def P7694549028468995173.Spec : Prop :=
  ∀ n, (P7694549028468995173.a n : ℤ) = A235028 (n + 1)

end A235028

/-! ## A235028.P3783135143761547848

`record[A235027(n)%A000027(n+1)]`
-/

namespace A235028.P3783135143761547848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235027 n) (A000027 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235028.P3783135143761547848

namespace A235028

/-- `record[A235027(n)%A000027(n+1)]` -/
def P3783135143761547848.Spec : Prop :=
  ∀ n, P3783135143761547848.a n = A235028 (n + 1)

end A235028

/-! ## A235028.P3591990844546686889

`record[A235027(A005206(n))%A005206(n+3)]`
-/

namespace A235028.P3591990844546686889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235027 (A005206 n).toNat) (A005206 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235028.P3591990844546686889

namespace A235028

/-- `record[A235027(A005206(n))%A005206(n+3)]` -/
def P3591990844546686889.Spec : Prop :=
  ∀ n, P3591990844546686889.a n = A235028 (n + 1)

end A235028

/-! ## A235028.P11763539600788626045

`lt[lcm(n, A235027(n)), A391579(n+1)]`
-/

namespace A235028.P11763539600788626045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A235027 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391579 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A235028.P11763539600788626045

namespace A235028

/-- `lt[lcm(n, A235027(n)), A391579(n+1)]` -/
def P11763539600788626045.Spec : Prop :=
  ∀ n, (P11763539600788626045.a n : ℤ) = A235028 (n + 1)

end A235028

/-! ## A235028.P3224923356879861374

`record[gcd(n, A235027(2*n))]`
-/

namespace A235028.P3224923356879861374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A235027 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235028.P3224923356879861374

namespace A235028

/-- `record[gcd(n, A235027(2*n))]` -/
def P3224923356879861374.Spec : Prop :=
  ∀ n, (P3224923356879861374.a n : ℤ) = A235028 (n + 1)

end A235028

/-! ## A235028.P17288118196940940209

`lt[xor(n², A235027(n²)), 3]`
-/

namespace A235028.P17288118196940940209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n ^ 2 : ℤ) (A235027 (n ^ 2))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235028.P17288118196940940209

namespace A235028

/-- `lt[xor(n², A235027(n²)), 3]` -/
def P17288118196940940209.Spec : Prop :=
  ∀ n, (P17288118196940940209.a n : ℤ) = A235028 (n + 1)

end A235028

/-! ## A235028.P10868052925631607357

`lt[A039813(A141256(n)), A118662(n)]`
-/

namespace A235028.P10868052925631607357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039813 (A141256 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118662 (n + 1900)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235028.P10868052925631607357

namespace A235028

/-- `lt[A039813(A141256(n)), A118662(n)]` -/
def P10868052925631607357.Spec : Prop :=
  ∀ n, (P10868052925631607357.a n : ℤ) = A235028 (n + 1)

end A235028

/-!
# A235030: Numbers such that A235027(A235027(n)) <> n; Numbers which are divisible by any of the odd terms of A204219.

The programs for A235030, there is no canonical definition to state claims against.
-/

/-! ## A235030.P725307936395683230

`lt[0, A235145(n)]`
-/

namespace A235030.P725307936395683230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235145 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A235030.P725307936395683230

/-! ## A235030.P6024158476480719735

`eq[3, A000040(a(A235145(n)))]` with `a(0)=1`
-/

namespace A235030.P6024158476480719735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A000040 (f2 (A235145 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235030.P6024158476480719735

/-! ## A235030.P15511468297155443090

`eq[3, A234741(a(A235145(n))+1)]` with `a(0)=1`
-/

namespace A235030.P15511468297155443090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A234741 (f2 (A235145 n).toNat + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235030.P15511468297155443090

/-! ## A235030.P5744629212663641589

`eq[0, A000038(n)^A235145(n)]`
-/

namespace A235030.P5744629212663641589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) ^ (A235145 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A235030.P5744629212663641589

/-! ## A235030.P12205495294132708965

`eq[A235145(A235027(n))+1, A235145(n)]`
-/

namespace A235030.P12205495294132708965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235145 (A235027 n).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235145 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235030.P12205495294132708965

/-!
# A235032: Numbers which are factored to the same set of primes in Z as to the binary codes of irreducible polynomials in GF(2)[X].

The programs for A235032, there is no canonical definition to state claims against.
-/

/-! ## A235032.P17328279927024696780

`∩[A235034(n+1), A235035(n+1)]`
-/

namespace A235032.P17328279927024696780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235032.P17328279927024696780

/-! ## A235032.P17659792981948732867

`∩[A235034(n+1), A236860(n+1)]`
-/

namespace A235032.P17659792981948732867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235032.P17659792981948732867

/-! ## A235032.P15433822942691147180

`∩[A235034(n+1), A236842(n+1)]`
-/

namespace A235032.P15433822942691147180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235032.P15433822942691147180

/-! ## A235032.P15720465619228907074

`∩[A235035(n+1), A236850(n+1)]`
-/

namespace A235032.P15720465619228907074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236850 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235032.P15720465619228907074

/-! ## A235032.P13046977320363244434

`∩[A235035(n+1), A236841(n+1)]`
-/

namespace A235032.P13046977320363244434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235032.P13046977320363244434

/-! ## A235032.P12834853938306914689

`comp[A235033(n+1)]`
-/

namespace A235032.P12834853938306914689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235033 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A235032.P12834853938306914689

/-! ## A235032.P4557451451781879888

`eq[A234742(n), A236851(n)]`
-/

namespace A235032.P4557451451781879888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234742 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236851 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P4557451451781879888

/-! ## A235032.P18135843812001669060

`eq[A235042(n), A236851(n)]`
-/

namespace A235032.P18135843812001669060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236851 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P18135843812001669060

/-! ## A235032.P12071287147462611064

`eq[A236836(n), A236852(n)]`
-/

namespace A235032.P12071287147462611064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236836 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236852 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P12071287147462611064

/-! ## A235032.P7037747220095872927

`eq[A236846(n), A236852(n)]`
-/

namespace A235032.P7037747220095872927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236852 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P7037747220095872927

/-! ## A235032.P2442196226017375124

`filter[A235034(n+1), A236862(#)]`
-/

namespace A235032.P2442196226017375124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A236862 (f1 j).toNat = 1) n)

end

end A235032.P2442196226017375124

/-! ## A235032.P13744572223020670291

`filter[A235035(n+1), A236861(#)]`
-/

namespace A235032.P13744572223020670291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A236861 (f1 j).toNat = 1) n)

end

end A235032.P13744572223020670291

/-! ## A235032.P5593306864341912340

`filter[A235045(n+1), A236862(#)]`
-/

namespace A235032.P5593306864341912340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A236862 (f1 j).toNat = 1) n)

end

end A235032.P5593306864341912340

/-! ## A235032.P8568282774434282824

`eq[n, A234742(n)*A236833(n)]`
-/

namespace A235032.P8568282774434282824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234742 n * A236833 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235032.P8568282774434282824

/-! ## A235032.P4371609071824392481

`eq[0, A235046(n)]`
-/

namespace A235032.P4371609071824392481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235032.P4371609071824392481

/-! ## A235032.P9982218739121939093

`eq[0, A236380(n)]`
-/

namespace A235032.P9982218739121939093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235032.P9982218739121939093

/-! ## A235032.P13096223423778812088

`eq[A236378(n)², A236379(n)]`
-/

namespace A235032.P13096223423778812088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P13096223423778812088

/-! ## A235032.P16686623466135625796

`eq[n, A236378(n)+A234742(n)]`
-/

namespace A235032.P16686623466135625796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n + A234742 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235032.P16686623466135625796

/-! ## A235032.P10397943606736873325

`eq[A236837(2*n), A236851(2*n)]`
-/

namespace A235032.P10397943606736873325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236837 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236851 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P10397943606736873325

/-! ## A235032.P13605851576424965962

`eq[A236378(2*n), A236379(n)]`
-/

namespace A235032.P13605851576424965962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235032.P13605851576424965962

/-!
# A235033: Numbers which are factored to a different set of primes in Z as to the irreducible polynomials in GF(2)[X].

The programs for A235033, there is no canonical definition to state claims against.
-/

/-! ## A235033.P16694533749432941065

`comp[A235032(1+n)]`
-/

namespace A235033.P16694533749432941065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A235033.P16694533749432941065

/-! ## A235033.P4846773527780147042

`lt[0, A235046(n)]`
-/

namespace A235033.P4846773527780147042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A235033.P4846773527780147042

/-! ## A235033.P1227969033168561120

`lt[0, A236380(n)]`
-/

namespace A235033.P1227969033168561120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A235033.P1227969033168561120

/-! ## A235033.P2267813445075672123

`eq[1, A235046(n+1)]+1`
-/

namespace A235033.P2267813445075672123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A235033.P2267813445075672123

/-! ## A235033.P5574630112715509372

`filter[A057716(n), A235046(#)]`
-/

namespace A235033.P5574630112715509372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A235046 (f1 j).toNat = 1) n)

end

end A235033.P5574630112715509372

/-! ## A235033.P5932196374519590046

`filter[A116451(n), A235046(#)]`
-/

namespace A235033.P5932196374519590046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A235046 (f1 j).toNat = 1) n)

end

end A235033.P5932196374519590046

/-! ## A235033.P5552189278990561019

`filter[A153152(n), A235046(#)]`
-/

namespace A235033.P5552189278990561019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A235046 (f1 j).toNat = 1) n)

end

end A235033.P5552189278990561019

/-! ## A235033.P10171608198909857538

`eq[A054977(n), A235046(n)]`
-/

namespace A235033.P10171608198909857538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P10171608198909857538

/-! ## A235033.P1575801266633317960

`eq[A141044(n), A235046(n)]`
-/

namespace A235033.P1575801266633317960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P1575801266633317960

/-! ## A235033.P17643498209926292702

`eq[A158388(n), A235046(n)]`
-/

namespace A235033.P17643498209926292702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P17643498209926292702

/-! ## A235033.P16293865137460474562

`eq[A235046(n), A261143(n)]`
-/

namespace A235033.P16293865137460474562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P16293865137460474562

/-! ## A235033.P6667551833126271814

`eq[A235046(n), A293668(n)]`
-/

namespace A235033.P6667551833126271814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293668 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P6667551833126271814

/-! ## A235033.P14833665815116314591

`eq[A235046(n), A329684(n)]`
-/

namespace A235033.P14833665815116314591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P14833665815116314591

/-! ## A235033.P4497322329555695127

`eq[A235046(n), A373565(n)]`
-/

namespace A235033.P4497322329555695127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P4497322329555695127

/-! ## A235033.P4691028184709701776

`eq[A008461(n+1), A235046(n)]`
-/

namespace A235033.P4691028184709701776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P4691028184709701776

/-! ## A235033.P7492036275798234760

`eq[A121273(n+1), A235046(n)]`
-/

namespace A235033.P7492036275798234760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P7492036275798234760

/-! ## A235033.P11186925768411134780

`eq[A171624(n+1), A235046(n)]`
-/

namespace A235033.P11186925768411134780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P11186925768411134780

/-! ## A235033.P17512581724993052374

`eq[A235046(n), A358691(n+1)]`
-/

namespace A235033.P17512581724993052374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358691 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235033.P17512581724993052374

/-! ## A235033.P232487871784022054

`lt[1, (A236836(n)-A236852(n))²]`
-/

namespace A235033.P232487871784022054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A236836 n - A236852 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A235033.P232487871784022054

/-! ## A235033.P4040816722074277812

`lt[A235042(n), A236379(n)²+n]`
-/

namespace A235033.P4040816722074277812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n ^ 2 + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235033.P4040816722074277812

/-!
# A235034: Numbers whose prime divisors, when multiplied together without carry-bits (as encodings of polynomials over GF(2), with A048720), produce the original number; numbers for which A234741(n) = n.

The programs for A235034, there is no canonical definition to state claims against.
-/

/-! ## A235034.P4070212411167936280

`lt[A325562(floor(sqrt(n²+1))), 1]`
-/

namespace A235034.P4070212411167936280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325562 (Nat.sqrt (n ^ 2 + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235034.P4070212411167936280

/-! ## A235034.P5178124133586353755

`eq[A028310(n), A234741(A028310(n))]`
-/

namespace A235034.P5178124133586353755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234741 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235034.P5178124133586353755

/-! ## A235034.P9697766314072385095

`eq[n, A236836(n)]`
-/

namespace A235034.P9697766314072385095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236836 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235034.P9697766314072385095

/-! ## A235034.P4489543950787123520

`record[A236836(gcd(n, A236836(n)))]`
-/

namespace A235034.P4489543950787123520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236836 (Int.gcd (n : ℤ) (A236836 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235034.P4489543950787123520

/-! ## A235034.P15319494204139958478

`eq[0, A236378(n)]`
-/

namespace A235034.P15319494204139958478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235034.P15319494204139958478

/-! ## A235034.P13447559406385600289

`eq[A236379(n), A236380(n)]`
-/

namespace A235034.P13447559406385600289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235034.P13447559406385600289

/-! ## A235034.P15790779798844441739

`lt[A236378(n), A177704(n)]`
-/

namespace A235034.P15790779798844441739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177704 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235034.P15790779798844441739

/-! ## A235034.P2673183917061813299

`eq[A236380(n)+n, A234742(n)]`
-/

namespace A235034.P2673183917061813299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234742 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235034.P2673183917061813299

/-! ## A235034.P3059887921713778968

`record[A236836(n)%A000463(A005408(n))]`
-/

namespace A235034.P3059887921713778968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A236836 n) (A000463 (A005408 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235034.P3059887921713778968

/-! ## A235034.P3938898210398733947

`lt[A236378(2*n), 1]`
-/

namespace A235034.P3938898210398733947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235034.P3938898210398733947

/-! ## A235034.P13511245164914921965

`record[n-A236378(A005843(n))]`
-/

namespace A235034.P13511245164914921965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A236378 (A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235034.P13511245164914921965

/-!
# A235035: Numbers n for which A234742(n) = n: numbers n whose binary representation encodes a GF(2)[X]-polynomial such that when its irreducible factors are multiplied together as ordinary integers (with carry-bits), the result is n.

The programs for A235035, there is no canonical definition to state claims against.
-/

/-! ## A235035.P743118005343417720

`eq[n, A234742(n)]`
-/

namespace A235035.P743118005343417720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234742 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235035.P743118005343417720

/-! ## A235035.P17532807527001643416

`eq[n, A236847(n)]`
-/

namespace A235035.P17532807527001643416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236847 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235035.P17532807527001643416

/-! ## A235035.P31470020081541134

`lt[A234742(n), A000027(n+1)]`
-/

namespace A235035.P31470020081541134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234742 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235035.P31470020081541134

/-! ## A235035.P16414067324691021228

`eq[0, A236379(n)]`
-/

namespace A235035.P16414067324691021228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235035.P16414067324691021228

/-! ## A235035.P666124823878476943

`lt[A236379(A057889(n)), 1]`
-/

namespace A235035.P666124823878476943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 (A057889 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235035.P666124823878476943

/-! ## A235035.P2592594109072412547

`eq[A236378(n), A236380(n)]`
-/

namespace A235035.P2592594109072412547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235035.P2592594109072412547

/-! ## A235035.P2096407448290491289

`lt[A236379(n), A040002(n)]`
-/

namespace A235035.P2096407448290491289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235035.P2096407448290491289

/-! ## A235035.P6722900856888235438

`lt[A236379(2*n), 1]`
-/

namespace A235035.P6722900856888235438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236379 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235035.P6722900856888235438

/-!
# A235036: Nonprime numbers which are factored to the same set of primes in Z as to the irreducible polynomials in GF(2)[X].

The programs for A235036, there is no canonical definition to state claims against.
-/

/-! ## A235036.P6824935291494390512

`filter[A235032(n+2), A005171(#)]`
-/

namespace A235036.P6824935291494390512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A235036.P6824935291494390512

/-! ## A235036.P11983895666225286178

`∩[A205783(n+1), A235032(n+1)]`
-/

namespace A235036.P11983895666225286178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235036.P11983895666225286178

/-! ## A235036.P5119682563120749714

`∩[A018252(n+1), A235032(n+1)]`
-/

namespace A235036.P5119682563120749714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235036.P5119682563120749714

/-! ## A235036.P7184889640510181019

`eq[A049084(n+1), A236380(n+1)]+1`
-/

namespace A235036.P7184889640510181019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A235036.P7184889640510181019

/-! ## A235036.P7847672361268586136

`eq[A055671(n+1), A235046(n+1)]+1`
-/

namespace A235036.P7847672361268586136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A235036.P7847672361268586136

/-! ## A235036.P11177991555056827597

`eq[A055671(n+1), A236380(n+1)]+1`
-/

namespace A235036.P11177991555056827597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A235036.P11177991555056827597

/-! ## A235036.P2100356531714150607

`eq[A055671(A000038(n)+n), A235046(n)]`
-/

namespace A235036.P2100356531714150607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P2100356531714150607

/-! ## A235036.P7419861012003600112

`eq[A055671(A000038(n)+n), A236380(n)]`
-/

namespace A235036.P7419861012003600112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P7419861012003600112

/-! ## A235036.P14791069492801332761

`eq[A055671(A063667(n)+n), A235046(n)]`
-/

namespace A235036.P14791069492801332761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A063667 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P14791069492801332761

/-! ## A235036.P9351145122599796719

`eq[A055671(A063667(n)+n), A236380(n)]`
-/

namespace A235036.P9351145122599796719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A063667 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P9351145122599796719

/-! ## A235036.P13887007223697472649

`eq[A000038(n)-A055671(n), A235046(n)]`
-/

namespace A235036.P13887007223697472649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P13887007223697472649

/-! ## A235036.P17424923214954493265

`eq[A000038(n)-A055671(n), A236380(n)]`
-/

namespace A235036.P17424923214954493265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P17424923214954493265

/-! ## A235036.P17101259399142583269

`eq[A063667(n)-A055671(n), A235046(n)]`
-/

namespace A235036.P17101259399142583269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063667 n - A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P17101259399142583269

/-! ## A235036.P6022200215466484523

`eq[A063667(n)-A055671(n), A236380(n)]`
-/

namespace A235036.P6022200215466484523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063667 n - A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235036.P6022200215466484523

/-!
# A235037: Number of terms of A014847 that are not greater than n.

The programs for A235037, the canonical program `A235037.P2716469781095852394` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235037 has offset 1).

The definition of A235037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235037.P13234396898774424082

`fp[A014847(n+1)-1]`
-/

namespace A235037.P13234396898774424082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014847 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235037.P13234396898774424082

namespace A235037

/-- `fp[A014847(n+1)-1]` -/
def P13234396898774424082.Spec : Prop :=
  ∀ n, (P13234396898774424082.a n : ℤ) = A235037 (n + 1)

end A235037

/-! ## A235037.P2716469781095852394

`∑[C(2, A059288(n+1)²)]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A235037

/-- `∑[C(2, A059288(n+1)²)]` -/
def P2716469781095852394.Spec : Prop :=
  ∀ n, (P2716469781095852394.a n : ℤ) = A235037 (n + 1)

theorem P2716469781095852394.correct : P2716469781095852394.Spec := by
  intro n
  simp only [A235037, Nat.add_sub_cancel]

end A235037

/-! ## A235037.P8121711701887289771

`∑[char[A014847(1+n)-1]]`
-/

namespace A235037.P8121711701887289771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014847 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P8121711701887289771

namespace A235037

/-- `∑[char[A014847(1+n)-1]]` -/
def P8121711701887289771.Spec : Prop :=
  ∀ n, (P8121711701887289771.a n : ℤ) = A235037 (n + 1)

end A235037

/-! ## A235037.P13537225990214082906

`∑[C(A071416(n+1), n+1)]`
-/

namespace A235037.P13537225990214082906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A071416 (n + 1)).toNat (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P13537225990214082906

namespace A235037

/-- `∑[C(A071416(n+1), n+1)]` -/
def P13537225990214082906.Spec : Prop :=
  ∀ n, (P13537225990214082906.a n : ℤ) = A235037 (n + 1)

end A235037

/-! ## A235037.P3185722708369271589

`∑[A000007(A059288(n+1))]`
-/

namespace A235037.P3185722708369271589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A059288 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P3185722708369271589

namespace A235037

/-- `∑[A000007(A059288(n+1))]` -/
def P3185722708369271589.Spec : Prop :=
  ∀ n, P3185722708369271589.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P10027011518756389399

`∑[A000217(C(2, 2*A059288(n+1)))]`
-/

namespace A235037.P10027011518756389399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (Nat.choose 2 (2 * A059288 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P10027011518756389399

namespace A235037

/-- `∑[A000217(C(2, 2*A059288(n+1)))]` -/
def P10027011518756389399.Spec : Prop :=
  ∀ n, P10027011518756389399.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P14456823146460420838

`∑[A001318(C(2, 2*A059288(n+1)))]`
-/

namespace A235037.P14456823146460420838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (Nat.choose 2 (2 * A059288 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P14456823146460420838

namespace A235037

/-- `∑[A001318(C(2, 2*A059288(n+1)))]` -/
def P14456823146460420838.Spec : Prop :=
  ∀ n, P14456823146460420838.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P1515341307280623254

`∑[A030106(C(2, 2*A059288(n+1)))]`
-/

namespace A235037.P1515341307280623254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030106 (Nat.choose 2 (2 * A059288 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P1515341307280623254

namespace A235037

/-- `∑[A030106(C(2, 2*A059288(n+1)))]` -/
def P1515341307280623254.Spec : Prop :=
  ∀ n, P1515341307280623254.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P16023160211707760812

`∑[C(2, A059288(n+1)*A246593(n))]`
-/

namespace A235037.P16023160211707760812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A059288 (n + 1) * A246593 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P16023160211707760812

namespace A235037

/-- `∑[C(2, A059288(n+1)*A246593(n))]` -/
def P16023160211707760812.Spec : Prop :=
  ∀ n, (P16023160211707760812.a n : ℤ) = A235037 (n + 1)

end A235037

/-! ## A235037.P15062935995348958442

`∑[A000217(C(n, A059288(n+1)+n))]`
-/

namespace A235037.P15062935995348958442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (Nat.choose n (A059288 (n + 1) + (n : ℤ)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P15062935995348958442

namespace A235037

/-- `∑[A000217(C(n, A059288(n+1)+n))]` -/
def P15062935995348958442.Spec : Prop :=
  ∀ n, P15062935995348958442.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P3554159318523246826

`∑[A067770(A104635(A059289(n+1)))]`
-/

namespace A235037.P3554159318523246826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 (A104635 (A059289 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P3554159318523246826

namespace A235037

/-- `∑[A067770(A104635(A059289(n+1)))]` -/
def P3554159318523246826.Spec : Prop :=
  ∀ n, P3554159318523246826.a n = A235037 (n + 1)

end A235037

/-! ## A235037.P16226758483631138584

`∑[A067770(A059289(n+1)²-1)]`
-/

namespace A235037.P16226758483631138584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 (A059289 (n + 1) ^ 2 - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235037.P16226758483631138584

namespace A235037

/-- `∑[A067770(A059289(n+1)²-1)]` -/
def P16226758483631138584.Spec : Prop :=
  ∀ n, P16226758483631138584.a n = A235037 (n + 1)

end A235037

/-!
# A235038: E.g.f. satisfies: A(x) = sinh(x + Integral A(x) dx).

The programs for A235038, there is no canonical definition to state claims against.
-/

/-! ## A235038.P17283969999882055307

`A014085(A070960(n+1))-A000048(n)`
-/

namespace A235038.P17283969999882055307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 (A070960 (n + 1)).toNat - A000048 n

end

end A235038.P17283969999882055307

/-! ## A235038.P17025793620029809461

`A008616(A148441(n)*A187219(2*(n+2)))`
-/

namespace A235038.P17025793620029809461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A148441 n * A187219 (2 * (n + 2))).toNat

end

end A235038.P17025793620029809461

/-!
# A235039: Odd numbers which are factored to the same set of primes in Z as to the irreducible polynomials in GF(2)[X]; odd terms of A235036.

The programs for A235039, there is no canonical definition to state claims against.
-/

/-! ## A235039.P9395417234359499341

`∩[2*n+1, A235036(n)]`
-/

namespace A235039.P9395417234359499341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235036 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235039.P9395417234359499341

/-! ## A235039.P408605653722346541

`filter[A235036(n), A294905(#)]`
-/

namespace A235039.P408605653722346541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294905 (f1 j).toNat = 1) n)

end

end A235039.P408605653722346541

/-! ## A235039.P4982183473834312614

`filter[A235036(n), A323239(#)]`
-/

namespace A235039.P4982183473834312614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A235039.P4982183473834312614

/-! ## A235039.P6707682530943969194

`filter[A235036(n), A353557(#)]`
-/

namespace A235039.P6707682530943969194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353557 (f1 j).toNat = 1) n)

end

end A235039.P6707682530943969194

/-! ## A235039.P9544718925268324712

`filter[A235036(n), A353675(#)]`
-/

namespace A235039.P9544718925268324712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353675 (f1 j).toNat = 1) n)

end

end A235039.P9544718925268324712

/-!
# A235040: After 1, composite odd numbers, whose prime divisors, when multiplied together without carry-bits (as codes for GF(2)[X]-polynomials, with A048720), yield the same number back.

The programs for A235040, there is no canonical definition to state claims against.
-/

/-! ## A235040.P13253820142501417018

`∩[A067800(n+1), A235034(n+1)]`
-/

namespace A235040.P13253820142501417018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235040.P13253820142501417018

/-! ## A235040.P16993490006038890493

`∩[A014076(n+1), A235034(n+1)]`
-/

namespace A235040.P16993490006038890493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235040.P16993490006038890493

/-! ## A235040.P16744898867595451802

`eq[A236378(n), A370482(n)]`
-/

namespace A235040.P16744898867595451802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370482 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235040.P16744898867595451802

/-! ## A235040.P13381681562137396980

`eq[n, A236836(A014683(A093178(n)))]`
-/

namespace A235040.P13381681562137396980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236836 (A014683 (A093178 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235040.P13381681562137396980

/-! ## A235040.P2999305880790261896

`eq[n, A236836(A063928(A008486(n)))]`
-/

namespace A235040.P2999305880790261896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236836 (A063928 (A008486 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235040.P2999305880790261896

/-!
# A235041: Factorization-preserving bijection from nonnegative integers to GF(2)[X]-polynomials, version which fixes the elements that are irreducible in both semirings.

The programs for A235041, there is no canonical definition to state claims against.
-/

/-! ## A235041.P6672925345549159877

`fo[A235042(n)]`
-/

namespace A235041.P6672925345549159877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235042 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A235041.P6672925345549159877

/-!
# A235042: Factorization-preserving bijection from GF(2)[X]-polynomials to nonnegative integers, version which fixes the elements that are irreducible in both semirings.

The programs for A235042, there is no canonical definition to state claims against.
-/

/-! ## A235042.P9043869649397064467

`fo[A235041(n)]`
-/

namespace A235042.P9043869649397064467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235041 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A235042.P9043869649397064467

/-! ## A235042.P9898866757605209823

`A234742(n)%Δ[A014580(A264354(n+1))]`
-/

namespace A235042.P9898866757605209823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014580 (A264354 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A234742 n) (f1 (n + 1) - f1 n)

end

end A235042.P9898866757605209823

/-! ## A235042.P14604712477000441064

`gcd(A045840(A207908(n+1)), A234742(n))`
-/

namespace A235042.P14604712477000441064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A045840 (A207908 (n + 1)).toNat) (A234742 n)

end

end A235042.P14604712477000441064

/-! ## A235042.P16673510236322721687

`A000196(A236837(n)²+n)`
-/

namespace A235042.P16673510236322721687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A236837 n ^ 2 + (n : ℤ)).toNat

end

end A235042.P16673510236322721687

/-!
# A235043: Partial sums of the characteristic function of A091209.

The programs for A235043, there is no canonical definition to state claims against.
-/

/-! ## A235043.P13691629415127255660

`fp[A091209(n+1)]`
-/

namespace A235043.P13691629415127255660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091209 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P13691629415127255660

/-! ## A235043.P17129354306121629226

`fp[p?[A091242(n+1)]]`
-/

namespace A235043.P17129354306121629226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091242 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P17129354306121629226

/-! ## A235043.P7670587297418936517

`fp[p?[A235033(n+1)]]`
-/

namespace A235043.P7670587297418936517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235033 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P7670587297418936517

/-! ## A235043.P6270576732580396169

`fp[p?[A236844(n+1)]]`
-/

namespace A235043.P6270576732580396169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236844 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P6270576732580396169

/-! ## A235043.P9170319289864248021

`fp[p?[A236848(n+1)]]`
-/

namespace A235043.P9170319289864248021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236848 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P9170319289864248021

/-! ## A235043.P319762201500827182

`fp[p?[A246156(n+1)]]`
-/

namespace A235043.P319762201500827182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246156 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A235043.P319762201500827182

/-!
# A235044: Partial sums of the characteristic function of A091214.

The programs for A235044, there is no canonical definition to state claims against.
-/

/-! ## A235044.P4222789730757763745

`∑[char[A091214(1+n)]]`
-/

namespace A235044.P4222789730757763745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091214 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P4222789730757763745

/-! ## A235044.P15401572913738311083

`∑[char[A235041(A091209(n+1))]]`
-/

namespace A235044.P15401572913738311083
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235041 (A091209 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P15401572913738311083

/-! ## A235044.P8609248941994773498

`∑[A091225(n)*A323162(n+1)]`
-/

namespace A235044.P8609248941994773498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 n * A323162 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P8609248941994773498

/-! ## A235044.P17196314230772053192

`∑[A235046(n*A091225(n))]`
-/

namespace A235044.P17196314230772053192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235046 ((n : ℤ) * A091225 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P17196314230772053192

/-! ## A235044.P5540634819471234739

`∑[and(A091225(n), A235046(n))]`
-/

namespace A235044.P5540634819471234739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A091225 n) (A235046 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P5540634819471234739

/-! ## A235044.P13582852077225277403

`∑[A091225(n*A008683(A030664(n)))]`
-/

namespace A235044.P13582852077225277403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 ((n : ℤ) * A008683 (A030664 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P13582852077225277403

/-! ## A235044.P46376672427151766

`∑[A000035(C(n, A236836(n)+1)²)]`
-/

namespace A235044.P46376672427151766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Nat.choose n (A236836 n + 1).toNat ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P46376672427151766

/-! ## A235044.P6783327419912133851

`∑[A010052(A024645(2*n+3))]`
-/

namespace A235044.P6783327419912133851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A024645 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P6783327419912133851

/-! ## A235044.P1400175502233192454

`∑[A232747(n+1)²%A089608(n+1)]`
-/

namespace A235044.P1400175502233192454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A232747 (n + 1) ^ 2) (A089608 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235044.P1400175502233192454

/-! ## A235044.P18383085415695791627

`val(A025505(A025510(n+3)), 3)`
-/

namespace A235044.P18383085415695791627
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025505 (A025510 (n + 3)).toNat).toNat 3

end

end A235044.P18383085415695791627

/-!
# A235045: Fixed points of permutations A235041/A235042.

The programs for A235045, there is no canonical definition to state claims against.
-/

/-! ## A235045.P11623564016803594607

`eq[n, A235041(n)]`
-/

namespace A235045.P11623564016803594607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235041 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235045.P11623564016803594607

/-! ## A235045.P1242687664573642751

`eq[n, A235042(n)]`
-/

namespace A235045.P1242687664573642751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235042 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235045.P1242687664573642751

/-! ## A235045.P12413020617168892814

`record[gcd(A008585(n), A235042(n))]`
-/

namespace A235045.P12413020617168892814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008585 n) (A235042 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235045.P12413020617168892814

/-! ## A235045.P16227699796745469950

`A235042(record[n/(1-A235042(n)+n)])`
-/

namespace A235045.P16227699796745469950
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (1 - A235042 n + (n : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235042 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A235045.P16227699796745469950

/-! ## A235045.P3205858810842611898

`lt[(A235042(n)%A065033(2*n))^3, 2]`
-/

namespace A235045.P3205858810842611898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235042 n) (A065033 (2 * n)) ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A235045.P3205858810842611898

/-! ## A235045.P14165788117102022540

`record[A235042(n)%A233583(n+2)]`
-/

namespace A235045.P14165788117102022540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235042 n) (A233583 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235045.P14165788117102022540

/-!
# A235046: Characteristic function for A235033.

The programs for A235046, there is no canonical definition to state claims against.
-/

/-! ## A235046.P18312720963357646228

`char[A235033(1+n)]`
-/

namespace A235046.P18312720963357646228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235033 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A235046.P18312720963357646228

/-! ## A235046.P13976404976448266013

`1-C(2, A236380(n))`
-/

namespace A235046.P13976404976448266013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose 2 (A236380 n).toNat : ℤ)

end

end A235046.P13976404976448266013

/-! ## A235046.P15931671156518113158

`char[comp[A235032(1+n)]]`
-/

namespace A235046.P15931671156518113158
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A235046.P15931671156518113158

/-! ## A235046.P2021079306702766660

`1-char[A235032(n+1)]`
-/

namespace A235046.P2021079306702766660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235032 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235046.P2021079306702766660

/-! ## A235046.P5560682354932409157

`A000007(C(2, A236380(n)))`
-/

namespace A235046.P5560682354932409157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose 2 (A236380 n).toNat)

end

end A235046.P5560682354932409157

/-! ## A235046.P16407261761177080290

`A052887(C(2, A236380(n)))`
-/

namespace A235046.P16407261761177080290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052887 (Nat.choose 2 (A236380 n).toNat)

end

end A235046.P16407261761177080290

/-! ## A235046.P1335707125102561785

`A072233(C(2, A236380(n)))`
-/

namespace A235046.P1335707125102561785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (Nat.choose 2 (A236380 n).toNat)

end

end A235046.P1335707125102561785

/-! ## A235046.P4367218154515860259

`A118199(C(2, A236380(n)))`
-/

namespace A235046.P4367218154515860259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118199 (Nat.choose 2 (A236380 n).toNat)

end

end A235046.P4367218154515860259

/-! ## A235046.P12147036605392791715

`A126869(C(2, A236380(n)))`
-/

namespace A235046.P12147036605392791715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 (Nat.choose 2 (A236380 n).toNat)

end

end A235046.P12147036605392791715

/-! ## A235046.P14860849371583109571

`ceil(A236380(n)/A038764(n))`
-/

namespace A235046.P14860849371583109571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A236380 n : ℚ) / (A038764 n : ℚ)⌉

end

end A235046.P14860849371583109571

/-! ## A235046.P1457138307624314052

`ceil(A236380(n)/A299263(n))`
-/

namespace A235046.P1457138307624314052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A236380 n : ℚ) / (A299263 n : ℚ)⌉

end

end A235046.P1457138307624314052

/-! ## A235046.P14232818321253495905

`ceil(A236380(n)/A299272(n))`
-/

namespace A235046.P14232818321253495905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A236380 n : ℚ) / (A299272 n : ℚ)⌉

end

end A235046.P14232818321253495905

/-! ## A235046.P14351914733656985608

`A010060(C(2, A236380(n))+2)`
-/

namespace A235046.P14351914733656985608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.choose 2 (A236380 n).toNat + 2)

end

end A235046.P14351914733656985608

/-! ## A235046.P15887412859002250831

`A033264(C(2, A236380(n))+2)`
-/

namespace A235046.P15887412859002250831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 (Nat.choose 2 (A236380 n).toNat + 2)

end

end A235046.P15887412859002250831

/-! ## A235046.P16036866924187846148

`1-C(A236851(n), A234742(n))`
-/

namespace A235046.P16036866924187846148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (A236851 n).toNat (A234742 n).toNat : ℤ)

end

end A235046.P16036866924187846148

/-! ## A235046.P6469699773269990475

`C(4, A003349(C(2, A236380(n))+1))`
-/

namespace A235046.P6469699773269990475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A003349 (Nat.choose 2 (A236380 n).toNat + 1)).toNat

end

end A235046.P6469699773269990475

/-! ## A235046.P2068230978666292599

`A001222(A001222(C(2, A236380(n))+4))`
-/

namespace A235046.P2068230978666292599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001222 (Nat.choose 2 (A236380 n).toNat + 4)).toNat

end

end A235046.P2068230978666292599

/-! ## A235046.P14980867396064279127

`char[lt[0, A236380(n)]]`
-/

namespace A235046.P14980867396064279127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A235046.P14980867396064279127

/-! ## A235046.P8006491559679010465

`A006530(A236380(n)+2)%2`
-/

namespace A235046.P8006491559679010465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (A236380 n + 2).toNat) 2

end

end A235046.P8006491559679010465

/-!
# A235047: Permutation of nonnegative integers: a(n) = A235199(A234840(n+1)-1).

The programs for A235047, there is no canonical definition to state claims against.
-/

/-! ## A235047.P16812563391310230354

`A235199(A234840(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A235047.P16812563391310230354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235199 (A234840 (n + 1) - 1).toNat

end

end A235047.P16812563391310230354

/-! ## A235047.P169065744234865573

`fo[A235048(n)]`
-/

namespace A235047.P169065744234865573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235048 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A235047.P169065744234865573

/-! ## A235047.P8689152385542705537

`A234840(A234744(A235048(A235199(n))))`
-/

namespace A235047.P8689152385542705537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234840 (A234744 (A235048 (A235199 n).toNat).toNat).toNat

end

end A235047.P8689152385542705537

/-!
# A235048: Permutation of nonnegative integers: a(n) = A234840(A235199(n)+1) - 1.

The programs for A235048, there is no canonical definition to state claims against.
-/

/-! ## A235048.P2927421053401927672

`A234840(A235199(n)+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A235048.P2927421053401927672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234840 (A235199 n + 1).toNat - 1

end

end A235048.P2927421053401927672

/-! ## A235048.P9418148483419436876

`A235199(A235047(A235199(n)))`
-/

namespace A235048.P9418148483419436876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235199 (A235047 (A235199 n).toNat).toNat

end

end A235048.P9418148483419436876

/-! ## A235048.P7840534024635225754

`fo[A235047(n)]`
-/

namespace A235048.P7840534024635225754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235047 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A235048.P7840534024635225754

/-! ## A235048.P18135125979404157912

`A234840(A234744(A235047(A234743(A234743(n)))))`
-/

namespace A235048.P18135125979404157912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234840 (A234744 (A235047 (A234743 (A234743 n).toNat).toNat).toNat).toNat

end

end A235048.P18135125979404157912

/-!
# A235049: Subtract one from each nonzero digit in decimal representation of n.

The programs for A235049, there is no canonical definition to state claims against.
-/

/-! ## A235049.P12792651378615168677

`n-A136400(n)`
-/

namespace A235049.P12792651378615168677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A136400 n

end

end A235049.P12792651378615168677

/-! ## A235049.P9706088558076906997

`n-A064770(A064770(n))`
-/

namespace A235049.P9706088558076906997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A064770 (A064770 n).toNat

end

end A235049.P9706088558076906997

/-! ## A235049.P17335878013749870251

`-(A136400(n)+A001489(n))`
-/

namespace A235049.P17335878013749870251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A136400 n + A001489 n)

end

end A235049.P17335878013749870251

/-! ## A235049.P16363605567734753057

`A061601(A136400(n)+A061601(n))`
-/

namespace A235049.P16363605567734753057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 (A136400 n + A061601 n).toNat

end

end A235049.P16363605567734753057

/-! ## A235049.P1511689757075303373

`A016777(n)%(A136400(n)+A005408(n))`
-/

namespace A235049.P1511689757075303373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016777 n) (A136400 n + A005408 n)

end

end A235049.P1511689757075303373

/-! ## A235049.P12095942442202112289

`n-A059995(A055120(n)+n)`
-/

namespace A235049.P12095942442202112289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A059995 (A055120 n + (n : ℤ)).toNat

end

end A235049.P12095942442202112289

/-! ## A235049.P13233749190813728420

`n-A261684(A000124(n+1))`
-/

namespace A235049.P13233749190813728420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A261684 (A000124 (n + 1)).toNat

end

end A235049.P13233749190813728420

/-! ## A235049.P255735309830344767

`n-A261684(A034856(n+1))`
-/

namespace A235049.P255735309830344767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A261684 (A034856 (n + 1)).toNat

end

end A235049.P255735309830344767

/-! ## A235049.P4457239685421687836

`n-A261684(A134869(n+1))`
-/

namespace A235049.P4457239685421687836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A261684 (A134869 (n + 1)).toNat

end

end A235049.P4457239685421687836

/-!
# A235050: Squarefree numbers such that none of their prime factors share common 1-bits in the same bit-position of their binary representations.

The programs for A235050, the canonical program `A235050.P8647976439226390156` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235050 has offset 1).

The definition of A235050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235050.P8647976439226390156

`∪[A000040(n+1), A281292(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A235050

/-- `∪[A000040(n+1), A281292(n+1)]` -/
def P8647976439226390156.Spec : Prop :=
  ∀ n, (P8647976439226390156.a n : ℤ) = A235050 (n + 1)

theorem P8647976439226390156.correct : P8647976439226390156.Spec := by
  intro n
  simp only [A235050, Nat.add_sub_cancel]

end A235050

/-! ## A235050.P13364689338703539024

`∪[A002145(n+1), A281292(n+1)]`
-/

namespace A235050.P13364689338703539024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P13364689338703539024

namespace A235050

/-- `∪[A002145(n+1), A281292(n+1)]` -/
def P13364689338703539024.Spec : Prop :=
  ∀ n, (P13364689338703539024.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P4422078507873594346

`∪[A004139(n+1), A281292(n+1)]`
-/

namespace A235050.P4422078507873594346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P4422078507873594346

namespace A235050

/-- `∪[A004139(n+1), A281292(n+1)]` -/
def P4422078507873594346.Spec : Prop :=
  ∀ n, (P4422078507873594346.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P3349484392161929329

`∪[A006005(n+1), A281292(n+1)]`
-/

namespace A235050.P3349484392161929329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P3349484392161929329

namespace A235050

/-- `∪[A006005(n+1), A281292(n+1)]` -/
def P3349484392161929329.Spec : Prop :=
  ∀ n, (P3349484392161929329.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P785060999393454461

`∪[A008578(n+1), A281292(n+1)]`
-/

namespace A235050.P785060999393454461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P785060999393454461

namespace A235050

/-- `∪[A008578(n+1), A281292(n+1)]` -/
def P785060999393454461.Spec : Prop :=
  ∀ n, (P785060999393454461.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P16317399773461543577

`∪[A040116(n+1), A281292(n+1)]`
-/

namespace A235050.P16317399773461543577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P16317399773461543577

namespace A235050

/-- `∪[A040116(n+1), A281292(n+1)]` -/
def P16317399773461543577.Spec : Prop :=
  ∀ n, (P16317399773461543577.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P4189244152181578084

`∪[A042987(n+1), A281292(n+1)]`
-/

namespace A235050.P4189244152181578084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P4189244152181578084

namespace A235050

/-- `∪[A042987(n+1), A281292(n+1)]` -/
def P4189244152181578084.Spec : Prop :=
  ∀ n, (P4189244152181578084.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P207599538901758061

`∪[A045319(n+1), A281292(n+1)]`
-/

namespace A235050.P207599538901758061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P207599538901758061

namespace A235050

/-- `∪[A045319(n+1), A281292(n+1)]` -/
def P207599538901758061.Spec : Prop :=
  ∀ n, (P207599538901758061.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P8138907824852580650

`∪[A045323(n+1), A281292(n+1)]`
-/

namespace A235050.P8138907824852580650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P8138907824852580650

namespace A235050

/-- `∪[A045323(n+1), A281292(n+1)]` -/
def P8138907824852580650.Spec : Prop :=
  ∀ n, (P8138907824852580650.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P8547233870895550443

`∪[A045326(n+1), A281292(n+1)]`
-/

namespace A235050.P8547233870895550443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P8547233870895550443

namespace A235050

/-- `∪[A045326(n+1), A281292(n+1)]` -/
def P8547233870895550443.Spec : Prop :=
  ∀ n, (P8547233870895550443.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P9712424316287350727

`∪[A045395(n+1), A281292(n+1)]`
-/

namespace A235050.P9712424316287350727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P9712424316287350727

namespace A235050

/-- `∪[A045395(n+1), A281292(n+1)]` -/
def P9712424316287350727.Spec : Prop :=
  ∀ n, (P9712424316287350727.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P18077316676249366450

`∪[A045419(n+1), A281292(n+1)]`
-/

namespace A235050.P18077316676249366450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P18077316676249366450

namespace A235050

/-- `∪[A045419(n+1), A281292(n+1)]` -/
def P18077316676249366450.Spec : Prop :=
  ∀ n, (P18077316676249366450.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P2420526500788668173

`∪[A049098(n+1), A281292(n+1)]`
-/

namespace A235050.P2420526500788668173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P2420526500788668173

namespace A235050

/-- `∪[A049098(n+1), A281292(n+1)]` -/
def P2420526500788668173.Spec : Prop :=
  ∀ n, (P2420526500788668173.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P1009591788894018723

`∪[A065091(n+1), A281292(n+1)]`
-/

namespace A235050.P1009591788894018723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P1009591788894018723

namespace A235050

/-- `∪[A065091(n+1), A281292(n+1)]` -/
def P1009591788894018723.Spec : Prop :=
  ∀ n, (P1009591788894018723.a n : ℤ) = A235050 (n + 1)

end A235050

/-! ## A235050.P12699896510497570383

`filter[A342081(n+1), A353491(#)]`
-/

namespace A235050.P12699896510497570383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342081 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353491 (f1 j).toNat = 1) n)

end

end A235050.P12699896510497570383

namespace A235050

/-- `filter[A342081(n+1), A353491(#)]` -/
def P12699896510497570383.Spec : Prop :=
  ∀ n, P12699896510497570383.a n = A235050 (n + 1)

end A235050

/-! ## A235050.P17395187106953252742

`filter[A365406(n+1), A353491(#)]`
-/

namespace A235050.P17395187106953252742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353491 (f1 j).toNat = 1) n)

end

end A235050.P17395187106953252742

namespace A235050

/-- `filter[A365406(n+1), A353491(#)]` -/
def P17395187106953252742.Spec : Prop :=
  ∀ n, P17395187106953252742.a n = A235050 (n + 1)

end A235050

/-! ## A235050.P8043194904542314943

`filter[A093641(n+1), A353491(#)]`
-/

namespace A235050.P8043194904542314943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093641 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353491 (f1 j).toNat = 1) n)

end

end A235050.P8043194904542314943

namespace A235050

/-- `filter[A093641(n+1), A353491(#)]` -/
def P8043194904542314943.Spec : Prop :=
  ∀ n, P8043194904542314943.a n = A235050 (n + 1)

end A235050

/-! ## A235050.P5523761575042678201

`filter[A196499(n+1), A340371(#)]`
-/

namespace A235050.P5523761575042678201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A235050.P5523761575042678201

namespace A235050

/-- `filter[A196499(n+1), A340371(#)]` -/
def P5523761575042678201.Spec : Prop :=
  ∀ n, P5523761575042678201.a n = A235050 (n + 1)

end A235050

/-! ## A235050.P16058444997527017741

`filter[A196499(n+1), A365716(#)]`
-/

namespace A235050.P16058444997527017741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A235050.P16058444997527017741

namespace A235050

/-- `filter[A196499(n+1), A365716(#)]` -/
def P16058444997527017741.Spec : Prop :=
  ∀ n, P16058444997527017741.a n = A235050 (n + 1)

end A235050

/-! ## A235050.P284240367935187694

`∩[A066522(n+1), A196499(n+1)]`
-/

namespace A235050.P284240367935187694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235050.P284240367935187694

namespace A235050

/-- `∩[A066522(n+1), A196499(n+1)]` -/
def P284240367935187694.Spec : Prop :=
  ∀ n, (P284240367935187694.a n : ℤ) = A235050 (n + 1)

end A235050

/-!
# A235053: Numbers k of the form p^2 + 1 (for prime p) where k^2 + 1 is also prime.

The programs for A235053, there is no canonical definition to state claims against.
-/

/-! ## A235053.P11061956087863060638

`A236068(1+n)²+1`
-/

namespace A235053.P11061956087863060638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236068 (1 + n) ^ 2 + 1

end

end A235053.P11061956087863060638

/-! ## A235053.P4029152011035476600

`A236068(n+1)^2+1`
-/

namespace A235053.P4029152011035476600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236068 (n + 1) ^ 2 + 1

end

end A235053.P4029152011035476600

/-! ## A235053.P559929725549894991

`A001157(A236068(n+1))`
-/

namespace A235053.P559929725549894991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A236068 (n + 1)).toNat

end

end A235053.P559929725549894991

/-! ## A235053.P17815626841279515561

`A246447(A236068(1+n)-2)`
-/

namespace A235053.P17815626841279515561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246447 (A236068 (1 + n) - 2).toNat

end

end A235053.P17815626841279515561

/-! ## A235053.P6128085413133529588

`∑{d}[A236068(n+1), A000290(#)]`
-/

namespace A235053.P6128085413133529588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000290 d

end

end A235053.P6128085413133529588

/-! ## A235053.P1375527295906755170

`A087279(2*A236068(n+1))`
-/

namespace A235053.P1375527295906755170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (2 * A236068 (n + 1)).toNat

end

end A235053.P1375527295906755170

/-!
# A235054: The greedy sequence of real numbers at least 1 that do not contain any 3-term geometric progressions with integer ratio.

The programs for A235054, there is no canonical definition to state claims against.
-/

/-! ## A235054.P16094642332383878365

`∩[A051234(n+1), A191285(n+1)]`
-/

namespace A235054.P16094642332383878365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235054.P16094642332383878365

/-! ## A235054.P10523926259414458933

`eq[Δ[A195868(n+2)], A025428(2*n)]`
-/

namespace A235054.P10523926259414458933
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195868 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A235054.P10523926259414458933

/-! ## A235054.P8296060994124353186

`lt[A002415(A133058(n)), A307403(n)]`
-/

namespace A235054.P8296060994124353186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 (A133058 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307403 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235054.P8296060994124353186

/-! ## A235054.P372646308302093069

`lt[A169707(A133058(n)), A126007(n+1)]`
-/

namespace A235054.P372646308302093069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169707 (A133058 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126007 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A235054.P372646308302093069

/-! ## A235054.P1367543506232858608

`A191285(n+3)%A101911(A057030(n+1))`
-/

namespace A235054.P1367543506232858608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191285 (n + 3)) (A101911 (A057030 (n + 1)).toNat)

end

end A235054.P1367543506232858608

/-!
# A235056: The greedy sequence of real numbers at least 1 that do not contain any 5-term geometric progressions with integer ratio.

The programs for A235056, there is no canonical definition to state claims against.
-/

/-! ## A235056.P16552942028065418354

`A340852(A369612(n+1))`
-/

namespace A235056.P16552942028065418354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340852 (A369612 (n + 1)).toNat

end

end A235056.P16552942028065418354

/-! ## A235056.P8352935503627482989

`A000005(A021354(n))*A311625(n)`
-/

namespace A235056.P8352935503627482989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A021354 n).toNat * A311625 n

end

end A235056.P8352935503627482989

/-!
# A235057: The greedy sequence of real numbers at least 1 that do not contain any 6-term geometric progressions with integer ratio.

The programs for A235057, there is no canonical definition to state claims against.
-/

/-! ## A235057.P5714709610988340169

`A008833(A107676(n))*A036966(n+1)`
-/

namespace A235057.P5714709610988340169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A107676 n).toNat * A036966 (n + 1)

end

end A235057.P5714709610988340169

/-!
# A235058: The greedy sequence of real numbers at least 1 that do not contain any 7-term geometric progressions with integer ratio.

The programs for A235058, there is no canonical definition to state claims against.
-/

/-! ## A235058.P13915517589325830290

`A038572(A235059(n+1))`
-/

namespace A235058.P13915517589325830290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A235059 (n + 1)).toNat

end

end A235058.P13915517589325830290

/-! ## A235058.P13418553030462950356

`A235059(n+1)/A020639(A001813(n))`
-/

namespace A235058.P13418553030462950356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235059 (n + 1) : ℚ) / (A020639 (A001813 n).toNat : ℚ)

end

end A235058.P13418553030462950356

/-!
# A235059: The greedy sequence of real numbers at least 1 that do not contain any 8-term geometric progressions with integer ratio.

The programs for A235059, there is no canonical definition to state claims against.
-/

/-! ## A235059.P4517887916673131744

`A019425(A235058(n+1)+1)`
-/

namespace A235059.P4517887916673131744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 (A235058 (n + 1) + 1).toNat

end

end A235059.P4517887916673131744

/-! ## A235059.P6146224758947088595

`A101921(A235058(n+1)+1)`
-/

namespace A235059.P6146224758947088595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101921 (A235058 (n + 1) + 1).toNat

end

end A235059.P6146224758947088595

/-!
# A235060: The greedy sequence of real numbers at least 1 that do not contain any 9-term geometric progressions with integer ratio.

The programs for A235060, there is no canonical definition to state claims against.
-/

/-! ## A235060.P9799477045203134231

`A326690(A235057(n+1)²/A235054(n+1))`
-/

namespace A235060.P9799477045203134231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326690 (SequenceMachineLib.roundAway ((A235057 (n + 1) ^ 2 : ℚ) / (A235054 (n + 1) : ℚ))).toNat

end

end A235060.P9799477045203134231

/-!
# A235061: Number of ways to write n = k*(k+1)/2 + m with k > 0 and m > 0 such that prime(k*(k+1)/2) + phi(m) is prime, where phi(.) is Euler's totient function.

The programs for A235061, there is no canonical definition to state claims against.
-/

/-! ## A235061.P14398412228854753285

`A008611(A008611(n)-A053867(A028495(n)))`
-/

namespace A235061.P14398412228854753285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A008611 n - A053867 (A028495 n).toNat).toNat

end

end A235061.P14398412228854753285

/-! ## A235061.P9133866453054456574

`xor(A010054(A000102(n)), A112221(n))`
-/

namespace A235061.P9133866453054456574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010054 (A000102 n).toNat) (A112221 n)

end

end A235061.P9133866453054456574

/-! ## A235061.P4853133317362726950

`A088205(xor(A014535(n), A102671(n)))`
-/

namespace A235061.P4853133317362726950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088205 (Int.xor (A014535 n) (A102671 n)).toNat

end

end A235061.P4853133317362726950

/-! ## A235061.P17534291477425415952

`A035232(eq[A008611(n), A230980(n)])`
-/

namespace A235061.P17534291477425415952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035232 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A235061.P17534291477425415952

/-! ## A235061.P15922356418732752156

`A039995(eq[A008611(n), A230980(n)])`
-/

namespace A235061.P15922356418732752156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039995 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A235061.P15922356418732752156

/-!
# A235062: Odd part of n-th superfactorial (A000178).

The programs for A235062, the canonical program `A235062.P12767841605931254477` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235062 has offset 1).

The definition of A235062 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A174605, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A235062.P12767841605931254477

`A000178(n+1)/2^A174605(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A235062

/-- `A000178(n+1)/2^A174605(n+1)` -/
def P12767841605931254477.Spec : Prop :=
  ∀ n, P12767841605931254477.a n = (A235062 (n + 1) : ℚ)

end A235062

/-! ## A235062.P837361163810973035

`∏[∏[(n+1)/gcd(n+1, 256)]]`
-/

namespace A235062.P837361163810973035
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 256 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A235062.P837361163810973035

namespace A235062

/-- `∏[∏[(n+1)/gcd(n+1, 256)]]` -/
def P837361163810973035.Spec : Prop :=
  ∀ n, P837361163810973035.a n = (A235062 (n + 1) : ℚ)

end A235062

/-! ## A235062.P13946867204892425326

`∏[gcd((n+1)!, ∏[2*n+1])]`
-/

namespace A235062.P13946867204892425326
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.factorial (n + 1)) (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A235062.P13946867204892425326

namespace A235062

/-- `∏[gcd((n+1)!, ∏[2*n+1])]` -/
def P13946867204892425326.Spec : Prop :=
  ∀ n, (P13946867204892425326.a n : ℤ) = A235062 (n + 1)

end A235062

/-! ## A235062.P18183729754359932346

`∏[∏[(n+1)/2^val(n+1, 2)]]`
-/

namespace A235062.P18183729754359932346
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A235062.P18183729754359932346

namespace A235062

/-- `∏[∏[(n+1)/2^val(n+1, 2)]]` -/
def P18183729754359932346.Spec : Prop :=
  ∀ n, P18183729754359932346.a n = (A235062 (n + 1) : ℚ)

end A235062

/-! ## A235062.P1980491305709509430

`∏[∏[(n+1)/(or(n, n+1)-n)]]`
-/

namespace A235062.P1980491305709509430
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((Nat.lor n (n + 1) : ℤ) - (n : ℤ) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A235062.P1980491305709509430

namespace A235062

/-- `∏[∏[(n+1)/(or(n, n+1)-n)]]` -/
def P1980491305709509430.Spec : Prop :=
  ∀ n, P1980491305709509430.a n = (A235062 (n + 1) : ℚ)

end A235062

/-!
# A235063: Continued fraction expansion of Sum(i=1..inf, 1/2^(2^i+1) ).

The programs for A235063, there is no canonical definition to state claims against.
-/

/-! ## A235063.P14521202500560612950

`A007400(1+n)/ratio[gcd(2, n)]`
-/

namespace A235063.P14521202500560612950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007400 (1 + n) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A235063.P14521202500560612950

/-! ## A235063.P17221636738520129136

`ratio[2/a(n-1)]*A007400(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A235063.P17221636738520129136
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) / f1 n * (A007400 (n + 1) : ℚ)

end

end A235063.P17221636738520129136

/-! ## A235063.P12009794740038003440

`ratio[A000034(n)]*A007400(n+1)`
-/

namespace A235063.P12009794740038003440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A007400 (n + 1) : ℚ)

end

end A235063.P12009794740038003440

/-! ## A235063.P17111868827040910724

`Δ[A073088(n+1)]*ratio[A000034(n)]`
-/

namespace A235063.P17111868827040910724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) * ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

end

end A235063.P17111868827040910724

/-! ## A235063.P14384701168638447982

`A007400(n+1)/ratio[A000034(n+1)]`
-/

namespace A235063.P14384701168638447982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007400 (n + 1) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A235063.P14384701168638447982

/-! ## A235063.P8974824331475879331

`2*A007400(n+1)/A040005(n+1)`
-/

namespace A235063.P8974824331475879331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A007400 (n + 1) : ℚ) / (A040005 (n + 1) : ℚ))

end

end A235063.P8974824331475879331

/-! ## A235063.P9005619414928288958

`A007400(n+1)*A007400(n)/a(n-1)` with `a(0)=2`
-/

namespace A235063.P9005619414928288958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (A007400 (n + 1) * A007400 n : ℚ) / a (n - 1)

end

end A235063.P9005619414928288958

/-! ## A235063.P8585759124236108244

`A040001(n)²*A088431(A028310(n))`
-/

namespace A235063.P8585759124236108244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n ^ 2 * A088431 (A028310 n).toNat

end

end A235063.P8585759124236108244

/-!
# A235064: Number of (n+1) X (1+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235064, there is no canonical definition to state claims against.
-/

/-! ## A235064.P18014766359375210754

`A235071(∑[n]+1)`
-/

namespace A235064.P18014766359375210754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235064.P18014766359375210754

/-! ## A235064.P8233796591285051733

`record[A010054(n)*A235071(n+1)]`
-/

namespace A235064.P8233796591285051733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235064.P8233796591285051733

/-! ## A235064.P17724928728496031249

`record[A235071(n+1)/A007318(n)]`
-/

namespace A235064.P17724928728496031249
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235071 (n + 1) : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235064.P17724928728496031249

/-!
# A235065: Number of (n+1) X (2+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235065, there is no canonical definition to state claims against.
-/

/-! ## A235065.P10355878068800383322

`A235071(∑[1+n]+2)`
-/

namespace A235065.P10355878068800383322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235065.P10355878068800383322

/-! ## A235065.P1593704947200322422

`record[A010054(n)*A235071(n+2)]`
-/

namespace A235065.P1593704947200322422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235065.P1593704947200322422

/-! ## A235065.P4333069943693362407

`record[A235071(n+3)/A008275(n+1)]`
-/

namespace A235065.P4333069943693362407
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235071 (n + 3) : ℚ) / (A008275 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235065.P4333069943693362407

/-! ## A235065.P7977400960185671456

`record[and(A167374(n+1), A235071(n+2))]`
-/

namespace A235065.P7977400960185671456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A167374 (n + 1)) (A235071 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235065.P7977400960185671456

/-!
# A235066: Number of (n+1) X (3+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235066, there is no canonical definition to state claims against.
-/

/-! ## A235066.P11621120189304033603

`A235071(∑[n+2]+4)`
-/

namespace A235066.P11621120189304033603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235066.P11621120189304033603

/-! ## A235066.P12295768562928062610

`record[A235071(A167614(val(n+1, 2)+1))]`
-/

namespace A235066.P12295768562928062610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (A167614 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235066.P12295768562928062610

/-!
# A235067: Number of (n+1) X (4+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235067, there is no canonical definition to state claims against.
-/

/-! ## A235067.P13039742990503730760

`A235071(∑[a(n-1)+1]+2)` with `a(0)=8, a(1)=4`
-/

namespace A235067.P13039742990503730760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 4] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235067.P13039742990503730760

/-!
# A235068: Number of (n+1) X (5+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235068, there is no canonical definition to state claims against.
-/

/-! ## A235068.P5038210364626376344

`A235071(∑[a(n-1)+1]+2)` with `a(0)=13, a(1)=5`
-/

namespace A235068.P5038210364626376344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [13, 5] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235068.P5038210364626376344

/-!
# A235069: Number of (n+1) X (6+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235069, there is no canonical definition to state claims against.
-/

/-! ## A235069.P4109800928657181049

`A235071(A374007(n+1))`
-/

namespace A235069.P4109800928657181049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (A374007 (n + 1)).toNat

end

end A235069.P4109800928657181049

/-!
# A235070: Number of (n+1) X (7+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235070, there is no canonical definition to state claims against.
-/

/-! ## A235070.P216853770016194682

`A235071(A374008(n+1))`
-/

namespace A235070.P216853770016194682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235071 (A374008 (n + 1)).toNat

end

end A235070.P216853770016194682

/-!
# A235072: Number of (n+1) X (1+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235072, there is no canonical definition to state claims against.
-/

/-! ## A235072.P6420001856428275747

`A235078(1+∑[n])`
-/

namespace A235072.P6420001856428275747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A235072.P6420001856428275747

/-! ## A235072.P11609663031778645663

`record[A235078(A056536(n+1))]`
-/

namespace A235072.P11609663031778645663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235072.P11609663031778645663

/-! ## A235072.P4734482038222704282

`record[A235078(abs(A285732(n+1)))]`
-/

namespace A235072.P4734482038222704282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 |A285732 (n + 1)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235072.P4734482038222704282

/-! ## A235072.P15920237145794439495

`record[A010054(n)*A235078(n+1)]`
-/

namespace A235072.P15920237145794439495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235072.P15920237145794439495

/-!
# A235073: Number of (n+1) X (2+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235073, there is no canonical definition to state claims against.
-/

/-! ## A235073.P5988905441177200600

`A235078(∑[1+n]+2)`
-/

namespace A235073.P5988905441177200600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235073.P5988905441177200600

/-! ## A235073.P8029040026827254544

`record[A235078(A056536(n+1)+1)]`
-/

namespace A235073.P8029040026827254544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (A056536 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235073.P8029040026827254544

/-!
# A235074: Number of (n+1) X (3+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235074, there is no canonical definition to state claims against.
-/

/-! ## A235074.P5568064420614371678

`A235078(∑[n+2]+4)`
-/

namespace A235074.P5568064420614371678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235074.P5568064420614371678

/-!
# A235075: Number of (n+1) X (4+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235075, there is no canonical definition to state claims against.
-/

/-! ## A235075.P7081951482279988274

`A235078(A374004(n+1))`
-/

namespace A235075.P7081951482279988274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (A374004 (n + 1)).toNat

end

end A235075.P7081951482279988274

/-! ## A235075.P2034379581715956427

`A235078(A141214(n+1))`
-/

namespace A235075.P2034379581715956427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (A141214 (n + 1)).toNat

end

end A235075.P2034379581715956427

/-!
# A235076: Number of (n+1) X (5+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235076, there is no canonical definition to state claims against.
-/

/-! ## A235076.P7490842062810770477

`A235078(∑[n+4]+11)`
-/

namespace A235076.P7490842062810770477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A235076.P7490842062810770477

/-!
# A235077: Number of (n+1) X (6+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 3, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235077, there is no canonical definition to state claims against.
-/

/-! ## A235077.P13848548540335474454

`A235078(A374007(n+1))`
-/

namespace A235077.P13848548540335474454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235078 (A374007 (n + 1)).toNat

end

end A235077.P13848548540335474454

/-!
# A235079: Number of (n+1) X (n+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235079, there is no canonical definition to state claims against.
-/

/-! ## A235079.P8227533761776572141

`A235087(∑[4*n]+1)`
-/

namespace A235079.P8227533761776572141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235079.P8227533761776572141

/-! ## A235079.P9946164694699944333

`record[A235087(A330613(n+1))]`
-/

namespace A235079.P9946164694699944333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235079.P9946164694699944333

/-! ## A235079.P4682751954588993279

`record[A003982(n)*A235087(n+1)]`
-/

namespace A235079.P4682751954588993279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235079.P4682751954588993279

/-!
# A235080: Number of (n+1) X (1+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235080, the canonical program `A235080.P14937879198440639663` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235080 has offset 1).

The definition of A235080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 258 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235080.P1451436702405392052

`ogf((38+14x-206x^2-86x^3)/(1-2x-6x^2+10x^3+5x^4))`
-/

namespace A235080.P1451436702405392052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [38, 14, -206, -86] [1, -2, -6, 10, 5] n

end

end A235080.P1451436702405392052

namespace A235080

/-- `ogf((38+14x-206x^2-86x^3)/(1-2x-6x^2+10x^3+5x^4))` -/
def P1451436702405392052.Spec : Prop :=
  ∀ n, P1451436702405392052.a n = A235080 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1451436702405392052.correct : P1451436702405392052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235080, Nat.add_sub_cancel, A235080.P1451436702405392052.a, A235080.P14937879198440639663.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A235080

/-! ## A235080.P14937879198440639663

`2*a(n-1)+6*a(n-2)-10*a(n-3)-5*a(n-4)` with `a(0)=38, a(1)=90, a(2)=202, a(3)=478`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235080

/-- `2*a(n-1)+6*a(n-2)-10*a(n-3)-5*a(n-4)` -/
def P14937879198440639663.Spec : Prop :=
  ∀ n, P14937879198440639663.a n = A235080 (n + 1)

theorem P14937879198440639663.correct : P14937879198440639663.Spec := by
  intro n
  simp only [A235080, Nat.add_sub_cancel]

end A235080

/-! ## A235080.P11632998872579620569

`A235087(∑[n]+1)`
-/

namespace A235080.P11632998872579620569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235080.P11632998872579620569

namespace A235080

/-- `A235087(∑[n]+1)` -/
def P11632998872579620569.Spec : Prop :=
  ∀ n, P11632998872579620569.a n = A235080 (n + 1)

end A235080

/-! ## A235080.P1370142724026729770

`record[A235087(1+n)]`
-/

namespace A235080.P1370142724026729770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235080.P1370142724026729770

namespace A235080

/-- `record[A235087(1+n)]` -/
def P1370142724026729770.Spec : Prop :=
  ∀ n, P1370142724026729770.a n = A235080 (n + 1)

end A235080

/-!
# A235081: Number of (n+1) X (2+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235081, there is no canonical definition to state claims against.
-/

/-! ## A235081.P17743949467526816303

`A235087(∑[n+1]+2)`
-/

namespace A235081.P17743949467526816303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235081.P17743949467526816303

/-!
# A235082: Number of (n+1) X (3+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235082, there is no canonical definition to state claims against.
-/

/-! ## A235082.P17876220134992509417

`A235087(∑[n+2]+4)`
-/

namespace A235082.P17876220134992509417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235082.P17876220134992509417

/-! ## A235082.P2073542967279434291

`record[A235087(n+4)/A126954(n)]`
-/

namespace A235082.P2073542967279434291
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235087 (n + 4) : ℚ) / (A126954 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235082.P2073542967279434291

/-!
# A235083: Number of (n+1) X (4+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235083, there is no canonical definition to state claims against.
-/

/-! ## A235083.P13023442764009735267

`A235087(∑[n+3]+7)`
-/

namespace A235083.P13023442764009735267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235083.P13023442764009735267

/-!
# A235084: Number of (n+1) X (5+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235084, there is no canonical definition to state claims against.
-/

/-! ## A235084.P17005832433931223672

`A235087(A167499(3+n))`
-/

namespace A235084.P17005832433931223672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A167499 (3 + n)).toNat

end

end A235084.P17005832433931223672

/-! ## A235084.P11182864499142089009

`A235087(A374005(n+1))`
-/

namespace A235084.P11182864499142089009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A374005 (n + 1)).toNat

end

end A235084.P11182864499142089009

/-!
# A235085: Number of (n+1) X (6+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235085, there is no canonical definition to state claims against.
-/

/-! ## A235085.P6727452961330197913

`A235087(A056115(n)+21)`
-/

namespace A235085.P6727452961330197913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A056115 n + 21).toNat

end

end A235085.P6727452961330197913

/-! ## A235085.P13148600027070112157

`A235087(A374007(n+1))`
-/

namespace A235085.P13148600027070112157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A374007 (n + 1)).toNat

end

end A235085.P13148600027070112157

/-!
# A235086: Number of (n+1) X (7+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235086, there is no canonical definition to state claims against.
-/

/-! ## A235086.P3758613706870295820

`A235087(A167487(n+5))`
-/

namespace A235086.P3758613706870295820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A167487 (n + 5)).toNat

end

end A235086.P3758613706870295820

/-! ## A235086.P241735466575718020

`A235087(A374008(n+1))`
-/

namespace A235086.P241735466575718020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235087 (A374008 (n + 1)).toNat

end

end A235086.P241735466575718020

/-!
# A235088: a(n)*Pi is the total length of irregular spiral (center points: 1, 2, 3, 4) after n rotations.

The programs for A235088, the canonical program `A235088.P15003846086016300947` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235088 has offset 1).

The definition of A235088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235088.P17807826763904182605

`ogf((3+5x^2)/(1-2x+2x^3-x^4))`
-/

namespace A235088.P17807826763904182605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 5] [1, -2, 0, 2, -1] n

end

end A235088.P17807826763904182605

namespace A235088

/-- `ogf((3+5x^2)/(1-2x+2x^3-x^4))` -/
def P17807826763904182605.Spec : Prop :=
  ∀ n, P17807826763904182605.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P14923448691497833646

`2*floor(n²/4)+3*ceil((n+1)²/2)`
-/

namespace A235088.P14923448691497833646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(n ^ 2 : ℚ) / 4⌋ + 3 * ⌈((n + 1) ^ 2 : ℚ) / 2⌉

end

end A235088.P14923448691497833646

namespace A235088

/-- `2*floor(n²/4)+3*ceil((n+1)²/2)` -/
def P14923448691497833646.Spec : Prop :=
  ∀ n, P14923448691497833646.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P2500705860485989127

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=3, a(1)=6, a(2)=17, a(3)=28`
-/

namespace A235088.P2500705860485989127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6, 17, 28] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A235088.P2500705860485989127

namespace A235088

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P2500705860485989127.Spec : Prop :=
  ∀ n, P2500705860485989127.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P15003846086016300947

`∑[and(record[xor(3, n)], -5)]`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235088

/-- `∑[and(record[xor(3, n)], -5)]` -/
def P15003846086016300947.Spec : Prop :=
  ∀ n, P15003846086016300947.a n = A235088 (n + 1)

theorem P15003846086016300947.correct : P15003846086016300947.Spec := by
  intro n
  simp only [A235088, Nat.add_sub_cancel]

end A235088

/-! ## A235088.P1685133589462901719

`∑[or(3, record[and(n, -6)])]`
-/

namespace A235088.P1685133589462901719
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P1685133589462901719

namespace A235088

/-- `∑[or(3, record[and(n, -6)])]` -/
def P1685133589462901719.Spec : Prop :=
  ∀ n, P1685133589462901719.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P17097721918755680335

`∑[or(1, n)*4-1]`
-/

namespace A235088.P17097721918755680335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n * 4 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P17097721918755680335

namespace A235088

/-- `∑[or(1, n)*4-1]` -/
def P17097721918755680335.Spec : Prop :=
  ∀ n, P17097721918755680335.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P3146457743637065645

`∑[lcm(4, or(1, n))-1]`
-/

namespace A235088.P3146457743637065645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 4 (Nat.lor 1 n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P3146457743637065645

namespace A235088

/-- `∑[lcm(4, or(1, n))-1]` -/
def P3146457743637065645.Spec : Prop :=
  ∀ n, P3146457743637065645.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P16719218734006991881

`∑[xor(7, 4*or(1, n))]`
-/

namespace A235088.P16719218734006991881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (4 * Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P16719218734006991881

namespace A235088

/-- `∑[xor(7, 4*or(1, n))]` -/
def P16719218734006991881.Spec : Prop :=
  ∀ n, (P16719218734006991881.a n : ℤ) = A235088 (n + 1)

end A235088

/-! ## A235088.P10991199540184426463

`∑[a(n-2)+8]` with `a(0)=3, a(1)=3`
-/

namespace A235088.P10991199540184426463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  f1 (n - 2) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P10991199540184426463

namespace A235088

/-- `∑[a(n-2)+8]` -/
def P10991199540184426463.Spec : Prop :=
  ∀ n, (P10991199540184426463.a n : ℤ) = A235088 (n + 1)

end A235088

/-! ## A235088.P13289139208992976064

`xor(1, ∑[4*n+1]+1)`
-/

namespace A235088.P13289139208992976064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235088.P13289139208992976064

namespace A235088

/-- `xor(1, ∑[4*n+1]+1)` -/
def P13289139208992976064.Spec : Prop :=
  ∀ n, (P13289139208992976064.a n : ℤ) = A235088 (n + 1)

end A235088

/-! ## A235088.P16592623417756929138

`∑[∑[8-a(n-1)]]` with `a(0)=3, a(1)=0`
-/

namespace A235088.P16592623417756929138
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 0] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235088.P16592623417756929138

namespace A235088

/-- `∑[∑[8-a(n-1)]]` -/
def P16592623417756929138.Spec : Prop :=
  ∀ n, P16592623417756929138.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P17899443809842641325

`-∑[or(5, -(4*(n+1)))]`
-/

namespace A235088.P17899443809842641325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 5 (-(4 * (n + 1) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A235088.P17899443809842641325

namespace A235088

/-- `-∑[or(5, -(4*(n+1)))]` -/
def P17899443809842641325.Spec : Prop :=
  ∀ n, P17899443809842641325.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P12525281497224696593

`xor(3, n²)+n*(n+3)`
-/

namespace A235088.P12525281497224696593
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n ^ 2) + n * (n + 3)

end

end A235088.P12525281497224696593

namespace A235088

/-- `xor(3, n²)+n*(n+3)` -/
def P12525281497224696593.Spec : Prop :=
  ∀ n, (P12525281497224696593.a n : ℤ) = A235088 (n + 1)

end A235088

/-! ## A235088.P3014251344609497583

`or(3, (n+2)*2*n)-n`
-/

namespace A235088.P3014251344609497583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 ((n + 2) * (2 * n)) : ℤ) - (n : ℤ)

end

end A235088.P3014251344609497583

namespace A235088

/-- `or(3, (n+2)*2*n)-n` -/
def P3014251344609497583.Spec : Prop :=
  ∀ n, P3014251344609497583.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P10732382455438324538

`8*n+a(n-2)-2` with `a(0)=3, a(1)=6`
-/

namespace A235088.P10732382455438324538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6] fun n a =>
  (8 * n : ℤ) + (a (n - 2) - 2)

end

end A235088.P10732382455438324538

namespace A235088

/-- `8*n+a(n-2)-2` -/
def P10732382455438324538.Spec : Prop :=
  ∀ n, P10732382455438324538.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P2355604416106786260

`8*n-(2-a(n-2))` with `a(0)=3, a(1)=6`
-/

namespace A235088.P2355604416106786260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6] fun n a =>
  (8 * n : ℤ) - (2 - a (n - 2))

end

end A235088.P2355604416106786260

namespace A235088

/-- `8*n-(2-a(n-2))` -/
def P2355604416106786260.Spec : Prop :=
  ∀ n, P2355604416106786260.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P9447627452719739828

`1-xor(1, -((2*n+1)*(n+1)))`
-/

namespace A235088.P9447627452719739828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.xor 1 (-((2 * n + 1) * (n + 1) : ℤ))

end

end A235088.P9447627452719739828

namespace A235088

/-- `1-xor(1, -((2*n+1)*(n+1)))` -/
def P9447627452719739828.Spec : Prop :=
  ∀ n, P9447627452719739828.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P15519156557448062101

`and(2, gcd(2, n))+(2*n+1)*(n+1)`
-/

namespace A235088.P15519156557448062101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Nat.gcd 2 n) + (2 * n + 1) * (n + 1)

end

end A235088.P15519156557448062101

namespace A235088

/-- `and(2, gcd(2, n))+(2*n+1)*(n+1)` -/
def P15519156557448062101.Spec : Prop :=
  ∀ n, (P15519156557448062101.a n : ℤ) = A235088 (n + 1)

end A235088

/-! ## A235088.P5311352865551647248

`abs(xor(1, (2*n+1)*(n+2)-2*n))`
-/

namespace A235088.P5311352865551647248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 (((2 * n + 1) * (n + 2) : ℤ) - (2 * n : ℤ))|

end

end A235088.P5311352865551647248

namespace A235088

/-- `abs(xor(1, (2*n+1)*(n+2)-2*n))` -/
def P5311352865551647248.Spec : Prop :=
  ∀ n, P5311352865551647248.a n = A235088 (n + 1)

end A235088

/-! ## A235088.P15344293574835430227

`Δ[or(1, n+1)]+(2*n+1)*(n+1)`
-/

namespace A235088.P15344293574835430227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((2 * n + 1) * (n + 1) : ℤ)

end

end A235088.P15344293574835430227

namespace A235088

/-- `Δ[or(1, n+1)]+(2*n+1)*(n+1)` -/
def P15344293574835430227.Spec : Prop :=
  ∀ n, P15344293574835430227.a n = A235088 (n + 1)

end A235088

/-!
# A235089: a(n)*Pi is the total length of irregular spiral (center points: 2, 1, 3, 4) after n rotations.

The programs for A235089, the canonical program `A235089.P997155930788155875` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235089 has offset 1).

The definition of A235089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235089.P7947753241499311336

`ogf((3+7x)/(1-x-x^2+x^3))`
-/

namespace A235089.P7947753241499311336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7] [1, -1, -1, 1] n

end

end A235089.P7947753241499311336

namespace A235089

/-- `ogf((3+7x)/(1-x-x^2+x^3))` -/
def P7947753241499311336.Spec : Prop :=
  ∀ n, P7947753241499311336.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P17681952942956057500

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=3, a(1)=10, a(2)=13`
-/

namespace A235089.P17681952942956057500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 10, 13] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A235089.P17681952942956057500

namespace A235089

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P17681952942956057500.Spec : Prop :=
  ∀ n, P17681952942956057500.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P3203545694191624982

`5*(n+1)-2*floor((n+2)/2)+2*floor((n+1)/2)`
-/

namespace A235089.P3203545694191624982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) : ℤ) - 2 * ⌊(n + 2 : ℚ) / 2⌋ + 2 * ⌊(n + 1 : ℚ) / 2⌋

end

end A235089.P3203545694191624982

namespace A235089

/-- `5*(n+1)-2*floor((n+2)/2)+2*floor((n+1)/2)` -/
def P3203545694191624982.Spec : Prop :=
  ∀ n, P3203545694191624982.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P997155930788155875

`∑[floor(7/gcd(2, n))]`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235089

/-- `∑[floor(7/gcd(2, n))]` -/
def P997155930788155875.Spec : Prop :=
  ∀ n, P997155930788155875.a n = A235089 (n + 1)

theorem P997155930788155875.correct : P997155930788155875.Spec := by
  intro n
  simp only [A235089, Nat.add_sub_cancel]

end A235089

/-! ## A235089.P17954617320907875589

`∑[Δ[xor(1, n)]+4]`
-/

namespace A235089.P17954617320907875589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P17954617320907875589

namespace A235089

/-- `∑[Δ[xor(1, n)]+4]` -/
def P17954617320907875589.Spec : Prop :=
  ∀ n, P17954617320907875589.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P7043841925396909005

`∑[record[xor(3, n)]%8]`
-/

namespace A235089.P7043841925396909005
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) % 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P7043841925396909005

namespace A235089

/-- `∑[record[xor(3, n)]%8]` -/
def P7043841925396909005.Spec : Prop :=
  ∀ n, (P7043841925396909005.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P16148734335254316464

`∑[and(7, record[xor(3, n)])]`
-/

namespace A235089.P16148734335254316464
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 7 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P16148734335254316464

namespace A235089

/-- `∑[and(7, record[xor(3, n)])]` -/
def P16148734335254316464.Spec : Prop :=
  ∀ n, (P16148734335254316464.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P4377839934521628444

`∑[record[or(11, n)]%8]`
-/

namespace A235089.P4377839934521628444
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 11 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) % 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P4377839934521628444

namespace A235089

/-- `∑[record[or(11, n)]%8]` -/
def P4377839934521628444.Spec : Prop :=
  ∀ n, (P4377839934521628444.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P7996085533468973011

`∑[and(7, record[or(11, n)])]`
-/

namespace A235089.P7996085533468973011
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 11 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 7 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P7996085533468973011

namespace A235089

/-- `∑[and(7, record[or(11, n)])]` -/
def P7996085533468973011.Spec : Prop :=
  ∀ n, (P7996085533468973011.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P12096589096432701757

`a(n-2)+10` with `a(0)=3, a(1)=10`
-/

namespace A235089.P12096589096432701757
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 10] fun n a =>
  a (n - 2) + 10

end

end A235089.P12096589096432701757

namespace A235089

/-- `a(n-2)+10` -/
def P12096589096432701757.Spec : Prop :=
  ∀ n, (P12096589096432701757.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P5005106490007795960

`4-xor(1, -(5*n))`
-/

namespace A235089.P5005106490007795960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - Int.xor 1 (-(5 * n : ℤ))

end

end A235089.P5005106490007795960

namespace A235089

/-- `4-xor(1, -(5*n))` -/
def P5005106490007795960.Spec : Prop :=
  ∀ n, P5005106490007795960.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P4950791863318498218

`∑[4*n%2+3]`
-/

namespace A235089.P4950791863318498218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n % 2) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P4950791863318498218

namespace A235089

/-- `∑[4*n%2+3]` -/
def P4950791863318498218.Spec : Prop :=
  ∀ n, (P4950791863318498218.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P15552900839180379439

`∑[4*and(1, n)+3]`
-/

namespace A235089.P15552900839180379439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.land 1 n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P15552900839180379439

namespace A235089

/-- `∑[4*and(1, n)+3]` -/
def P15552900839180379439.Spec : Prop :=
  ∀ n, (P15552900839180379439.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P4153476041499010646

`∑[5^and(1, n)+2]`
-/

namespace A235089.P4153476041499010646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ Nat.land 1 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P4153476041499010646

namespace A235089

/-- `∑[5^and(1, n)+2]` -/
def P4153476041499010646.Spec : Prop :=
  ∀ n, (P4153476041499010646.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P8927366180022231359

`∑[10-a(n-1)]` with `a(0)=3`
-/

namespace A235089.P8927366180022231359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P8927366180022231359

namespace A235089

/-- `∑[10-a(n-1)]` -/
def P8927366180022231359.Spec : Prop :=
  ∀ n, P8927366180022231359.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P897907156713075009

`∑[or(3, and(1, n)+3)]`
-/

namespace A235089.P897907156713075009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (Nat.land 1 n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P897907156713075009

namespace A235089

/-- `∑[or(3, and(1, n)+3)]` -/
def P897907156713075009.Spec : Prop :=
  ∀ n, (P897907156713075009.a n : ℤ) = A235089 (n + 1)

end A235089

/-! ## A235089.P6922306830040976218

`∑[Δ[or(1, n)]²+3]`
-/

namespace A235089.P6922306830040976218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2 + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P6922306830040976218

namespace A235089

/-- `∑[Δ[or(1, n)]²+3]` -/
def P6922306830040976218.Spec : Prop :=
  ∀ n, P6922306830040976218.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P10736045368501809755

`∑[or(3, Δ[or(1, n)]²)]`
-/

namespace A235089.P10736045368501809755
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P10736045368501809755

namespace A235089

/-- `∑[or(3, Δ[or(1, n)]²)]` -/
def P10736045368501809755.Spec : Prop :=
  ∀ n, P10736045368501809755.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P913596727715675983

`∑[∑[ogf((3+7x)/(1+x))]]`
-/

namespace A235089.P913596727715675983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235089.P913596727715675983

namespace A235089

/-- `∑[∑[ogf((3+7x)/(1+x))]]` -/
def P913596727715675983.Spec : Prop :=
  ∀ n, P913596727715675983.a n = A235089 (n + 1)

end A235089

/-! ## A235089.P12428980895027307627

`xor(1, 5*(n+1))-1`
-/

namespace A235089.P12428980895027307627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (5 * (n + 1)) : ℤ) - 1

end

end A235089.P12428980895027307627

namespace A235089

/-- `xor(1, 5*(n+1))-1` -/
def P12428980895027307627.Spec : Prop :=
  ∀ n, P12428980895027307627.a n = A235089 (n + 1)

end A235089

/-!
# A235090: Number of (n+1) X (n+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235090, there is no canonical definition to state claims against.
-/

/-! ## A235090.P10603456270944757386

`A235098(∑[4*n]+1)`
-/

namespace A235090.P10603456270944757386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235090.P10603456270944757386

/-! ## A235090.P3206212436249184988

`record[A003982(n)*A235098(n+1)]`
-/

namespace A235090.P3206212436249184988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235090.P3206212436249184988

/-!
# A235091: Number of (n+1) X (1+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235091, there is no canonical definition to state claims against.
-/

/-! ## A235091.P13072277034508729998

`A235098(1+∑[n])`
-/

namespace A235091.P13072277034508729998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A235091.P13072277034508729998

/-! ## A235091.P4655482703832599901

`record[A235098(n+1)]`
-/

namespace A235091.P4655482703832599901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235091.P4655482703832599901

/-!
# A235092: Number of (n+1) X (2+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235092, there is no canonical definition to state claims against.
-/

/-! ## A235092.P5243326381886443026

`A235098(∑[n+1]+2)`
-/

namespace A235092.P5243326381886443026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235092.P5243326381886443026

/-!
# A235093: Number of (n+1) X (3+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235093, there is no canonical definition to state claims against.
-/

/-! ## A235093.P7596395133391186271

`A235098(∑[n+2]+4)`
-/

namespace A235093.P7596395133391186271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235093.P7596395133391186271

/-! ## A235093.P17083518688410494409

`record[A235098(n+4)/A135224(n)]`
-/

namespace A235093.P17083518688410494409
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235098 (n + 4) : ℚ) / (A135224 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235093.P17083518688410494409

/-!
# A235094: Number of (n+1) X (4+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235094, there is no canonical definition to state claims against.
-/

/-! ## A235094.P3371496017445513215

`A235098(∑[n+3]+7)`
-/

namespace A235094.P3371496017445513215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235094.P3371496017445513215

/-!
# A235095: Number of (n+1) X (5+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235095, there is no canonical definition to state claims against.
-/

/-! ## A235095.P16487279835689333245

`A235098(C(n+6, 2)-n)`
-/

namespace A235095.P16487279835689333245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (Nat.choose (n + 6) 2 - n)

end

end A235095.P16487279835689333245

/-!
# A235096: Number of (n+1) X (6+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235096, there is no canonical definition to state claims against.
-/

/-! ## A235096.P18124677845907938217

`A235098(A056115(n)+21)`
-/

namespace A235096.P18124677845907938217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (A056115 n + 21).toNat

end

end A235096.P18124677845907938217

/-! ## A235096.P3975269046209382188

`A235098(A374007(n+1))`
-/

namespace A235096.P3975269046209382188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (A374007 (n + 1)).toNat

end

end A235096.P3975269046209382188

/-!
# A235097: Number of (n+1) X (7+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235097, there is no canonical definition to state claims against.
-/

/-! ## A235097.P2042475656370395570

`A235098(A167487(n+5))`
-/

namespace A235097.P2042475656370395570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (A167487 (n + 5)).toNat

end

end A235097.P2042475656370395570

/-! ## A235097.P12784069909016564361

`A235098(A374008(n+1))`
-/

namespace A235097.P12784069909016564361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235098 (A374008 (n + 1)).toNat

end

end A235097.P12784069909016564361

/-!
# A235099: Number of (n+1) X (n+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235099, there is no canonical definition to state claims against.
-/

/-! ## A235099.P1072619250513894551

`A235107(∑[4*n]+1)`
-/

namespace A235099.P1072619250513894551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235099.P1072619250513894551

/-! ## A235099.P13845562032832428827

`record[A003982(n)*A235107(n+1)]`
-/

namespace A235099.P13845562032832428827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235107 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235099.P13845562032832428827

/-! ## A235099.P12101077742804460870

`record[A214505(n)*A235107(n+1)]`
-/

namespace A235099.P12101077742804460870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A235107 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235099.P12101077742804460870

/-! ## A235099.P1341832434683077463

`record[gcd(A049581(n), A235107(n+1))]`
-/

namespace A235099.P1341832434683077463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A235107 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235099.P1341832434683077463

