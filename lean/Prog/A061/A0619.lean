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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B009.C000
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
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A061900: Triangular numbers that are not squarefree.

The programs for A061900, the canonical program `A061900.P12456520991291842810` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061900 has offset 1).

The definition of A061900 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061900.P9461148579317130579

`C(A067197(n+1)+1, 2)`
-/

namespace A061900.P9461148579317130579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A067197 (n + 1) + 1).toNat 2

end

end A061900.P9461148579317130579

namespace A061900

/-- `C(A067197(n+1)+1, 2)` -/
def P9461148579317130579.Spec : Prop :=
  ∀ n, (P9461148579317130579.a n : ℤ) = A061900 (n + 1)

end A061900

/-! ## A061900.P12456520991291842810

`C(1+∑[runs[A078771(1+n)]], 2)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A061900

/-- `C(1+∑[runs[A078771(1+n)]], 2)` -/
def P12456520991291842810.Spec : Prop :=
  ∀ n, (P12456520991291842810.a n : ℤ) = A061900 (n + 1)

theorem P12456520991291842810.correct : P12456520991291842810.Spec := by
  intro n
  simp only [A061900, Nat.add_sub_cancel]

end A061900

/-! ## A061900.P16530940870390941226

`C(comp[A215726(n+1)-1]+2, 2)`
-/

namespace A061900.P16530940870390941226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215726 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2

end

end A061900.P16530940870390941226

namespace A061900

/-- `C(comp[A215726(n+1)-1]+2, 2)` -/
def P16530940870390941226.Spec : Prop :=
  ∀ n, (P16530940870390941226.a n : ℤ) = A061900 (n + 1)

end A061900

/-! ## A061900.P11853752606886566026

`A000217(A067197(1+n))`
-/

namespace A061900.P11853752606886566026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A067197 (1 + n)).toNat

end

end A061900.P11853752606886566026

namespace A061900

/-- `A000217(A067197(1+n))` -/
def P11853752606886566026.Spec : Prop :=
  ∀ n, P11853752606886566026.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P16962036970036904375

`A253145(A067197(1+n)-1)`
-/

namespace A061900.P16962036970036904375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A067197 (1 + n) - 1).toNat

end

end A061900.P16962036970036904375

namespace A061900

/-- `A253145(A067197(1+n)-1)` -/
def P16962036970036904375.Spec : Prop :=
  ∀ n, P16962036970036904375.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P1812582187669302108

`A000096(A067197(n+1)-1)+1`
-/

namespace A061900.P1812582187669302108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (A067197 (n + 1) - 1).toNat + 1

end

end A061900.P1812582187669302108

namespace A061900

/-- `A000096(A067197(n+1)-1)+1` -/
def P1812582187669302108.Spec : Prop :=
  ∀ n, P1812582187669302108.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P15609772948998882807

`A161680(A067197(n+1)+1)`
-/

namespace A061900.P15609772948998882807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A067197 (n + 1) + 1).toNat

end

end A061900.P15609772948998882807

namespace A061900

/-- `A161680(A067197(n+1)+1)` -/
def P15609772948998882807.Spec : Prop :=
  ∀ n, P15609772948998882807.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P17708905110768251110

`A160791(2*A067197(n+1))`
-/

namespace A061900.P17708905110768251110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160791 (2 * A067197 (n + 1)).toNat

end

end A061900.P17708905110768251110

namespace A061900

/-- `A160791(2*A067197(n+1))` -/
def P17708905110768251110.Spec : Prop :=
  ∀ n, P17708905110768251110.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P9661463242275282912

`∩[A013929(n+1), A000217(n)]`
-/

namespace A061900.P9661463242275282912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061900.P9661463242275282912

namespace A061900

/-- `∩[A013929(n+1), A000217(n)]` -/
def P9661463242275282912.Spec : Prop :=
  ∀ n, (P9661463242275282912.a n : ℤ) = A061900 (n + 1)

end A061900

/-! ## A061900.P16754752365120413026

`∩[A013929(n+1), A253145(n)]`
-/

namespace A061900.P16754752365120413026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061900.P16754752365120413026

namespace A061900

/-- `∩[A013929(n+1), A253145(n)]` -/
def P16754752365120413026.Spec : Prop :=
  ∀ n, (P16754752365120413026.a n : ℤ) = A061900 (n + 1)

end A061900

/-! ## A061900.P4089644360459828319

`∩[A013929(n+1), A186783(n+1)]`
-/

namespace A061900.P4089644360459828319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186783 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061900.P4089644360459828319

namespace A061900

/-- `∩[A013929(n+1), A186783(n+1)]` -/
def P4089644360459828319.Spec : Prop :=
  ∀ n, (P4089644360459828319.a n : ℤ) = A061900 (n + 1)

end A061900

/-! ## A061900.P4452338764166092974

`filter[A000217(n+1), A355447(#)]`
-/

namespace A061900.P4452338764166092974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P4452338764166092974

namespace A061900

/-- `filter[A000217(n+1), A355447(#)]` -/
def P4452338764166092974.Spec : Prop :=
  ∀ n, P4452338764166092974.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P1155784669223059889

`filter[A100542(n+1), A355447(#)]`
-/

namespace A061900.P1155784669223059889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P1155784669223059889

namespace A061900

/-- `filter[A100542(n+1), A355447(#)]` -/
def P1155784669223059889.Spec : Prop :=
  ∀ n, P1155784669223059889.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P6520022442878049383

`filter[A179865(n+1), A355447(#)]`
-/

namespace A061900.P6520022442878049383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P6520022442878049383

namespace A061900

/-- `filter[A179865(n+1), A355447(#)]` -/
def P6520022442878049383.Spec : Prop :=
  ∀ n, P6520022442878049383.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P1048417840853679340

`filter[A253145(n+1), A355447(#)]`
-/

namespace A061900.P1048417840853679340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P1048417840853679340

namespace A061900

/-- `filter[A253145(n+1), A355447(#)]` -/
def P1048417840853679340.Spec : Prop :=
  ∀ n, P1048417840853679340.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P6557268197446482227

`filter[A161680(n+2), A355447(#)]`
-/

namespace A061900.P6557268197446482227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P6557268197446482227

namespace A061900

/-- `filter[A161680(n+2), A355447(#)]` -/
def P6557268197446482227.Spec : Prop :=
  ∀ n, P6557268197446482227.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P15889976840716860813

`filter[A186783(n+2), A355447(#)]`
-/

namespace A061900.P15889976840716860813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186783 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P15889976840716860813

namespace A061900

/-- `filter[A186783(n+2), A355447(#)]` -/
def P15889976840716860813.Spec : Prop :=
  ∀ n, P15889976840716860813.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P10934474731663246258

`filter[A350295(n+5), A355447(#)]`
-/

namespace A061900.P10934474731663246258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350295 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P10934474731663246258

namespace A061900

/-- `filter[A350295(n+5), A355447(#)]` -/
def P10934474731663246258.Spec : Prop :=
  ∀ n, P10934474731663246258.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P5190766824028822603

`filter[A055802(2*(n+1)), A355447(#)]`
-/

namespace A061900.P5190766824028822603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055802 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A061900.P5190766824028822603

namespace A061900

/-- `filter[A055802(2*(n+1)), A355447(#)]` -/
def P5190766824028822603.Spec : Prop :=
  ∀ n, P5190766824028822603.a n = A061900 (n + 1)

end A061900

/-! ## A061900.P9867413976609322429

`filter[A000217(n+1), A065202(#)]`
-/

namespace A061900.P9867413976609322429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A061900.P9867413976609322429

namespace A061900

/-- `filter[A000217(n+1), A065202(#)]` -/
def P9867413976609322429.Spec : Prop :=
  ∀ n, P9867413976609322429.a n = A061900 (n + 1)

end A061900

/-!
# A061901: Number of distinct numbers that can be formed from the digits of n.

The programs for A061901, there is no canonical definition to state claims against.
-/

/-! ## A061901.P17381804224633717418

`A045843(2*A123895(n))`
-/

namespace A061901.P17381804224633717418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045843 (2 * A123895 n).toNat

end

end A061901.P17381804224633717418

/-! ## A061901.P1161757032930797427

`A045843(n)+A045841(n)`
-/

namespace A061901.P1161757032930797427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045843 n + A045841 n

end

end A061901.P1161757032930797427

/-! ## A061901.P5640518801497282200

`A347627(A123895(n))`
-/

namespace A061901.P5640518801497282200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347627 (A123895 n).toNat

end

end A061901.P5640518801497282200

/-! ## A061901.P15568348046836571331

`A173304(A123895(n)+1)`
-/

namespace A061901.P15568348046836571331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173304 (A123895 n + 1).toNat

end

end A061901.P15568348046836571331

/-! ## A061901.P4443881364767236887

`A152736(A123895(n)+2)`
-/

namespace A061901.P4443881364767236887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152736 (A123895 n + 2).toNat

end

end A061901.P4443881364767236887

/-! ## A061901.P10323389384962877769

`A055642(∏{d}[A123895(n), #])`
-/

namespace A061901.P10323389384962877769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A061901.P10323389384962877769

/-! ## A061901.P17605332740437724325

`A240837(2*A123895(n)+2)`
-/

namespace A061901.P17605332740437724325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240837 (2 * A123895 n + 2).toNat

end

end A061901.P17605332740437724325

/-! ## A061901.P3300102456905854305

`A302242(∏{d}[A123895(n), #])+1`
-/

namespace A061901.P3300102456905854305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (∏ d ∈ Nat.divisors (f1 n).natAbs, d) + 1

end

end A061901.P3300102456905854305

/-! ## A061901.P18441791434672750817

`A008624(A308952(A123895(n)+3))`
-/

namespace A061901.P18441791434672750817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A308952 (A123895 n + 3).toNat).toNat

end

end A061901.P18441791434672750817

/-!
# A061902: Number of digits in n-th term of A061482.

The programs for A061902, there is no canonical definition to state claims against.
-/

/-! ## A061902.P12323017723935135040

`ceil(A008706(A131577(n))/19)`
-/

namespace A061902.P12323017723935135040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A008706 (A131577 n).toNat : ℚ) / 19⌉

end

end A061902.P12323017723935135040

/-! ## A061902.P15950268472935299625

`floor(A000040(n+2)%2+A008706(A131577(n))/19)`
-/

namespace A061902.P15950268472935299625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.tmod (A000040 (n + 2)) 2 : ℚ) + (A008706 (A131577 n).toNat : ℚ) / 19⌋

end

end A061902.P15950268472935299625

/-! ## A061902.P5956640983438459214

`floor(A186515(2^n)/11)+1`
-/

namespace A061902.P5956640983438459214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A186515 (2 ^ n) : ℚ) / 11⌋ + 1

end

end A061902.P5956640983438459214

/-! ## A061902.P3148073368498205019

`A011782(n)-A057366(2^n)`
-/

namespace A061902.P3148073368498205019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A057366 (2 ^ n)

end

end A061902.P3148073368498205019

/-! ## A061902.P15460244564763251504

`ceil(A000010(A164161(n+3))/19)`
-/

namespace A061902.P15460244564763251504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000010 (A164161 (n + 3)).toNat : ℚ) / 19⌉

end

end A061902.P15460244564763251504

/-!
# A061904: Numbers n such that the iterative cycle: n -> sum of digits of n^2 has only one distinct element.

The programs for A061904, there is no canonical definition to state claims against.
-/

/-! ## A061904.P12091091870772323738

`∪[A004663(n), A262712(n+1)]`
-/

namespace A061904.P12091091870772323738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004663 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A061904.P12091091870772323738

/-! ## A061904.P11377686481432117693

`∪[A004669(n), A262712(n+1)]`
-/

namespace A061904.P11377686481432117693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004669 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A061904.P11377686481432117693

/-! ## A061904.P4391540547444582550

`∪[A011557(n), A262712(n+1)]`
-/

namespace A061904.P4391540547444582550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A061904.P4391540547444582550

/-! ## A061904.P11703057463730784728

`eq[1, A061903(n+1)]+1`
-/

namespace A061904.P11703057463730784728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A061904.P11703057463730784728

/-! ## A061904.P10196832242332450632

`eq[0, A029350(A004159(n))]`
-/

namespace A061904.P10196832242332450632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029350 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061904.P10196832242332450632

/-! ## A061904.P11626385689297546118

`eq[A061903(n), A116891(n+1)]`
-/

namespace A061904.P11626385689297546118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116891 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061904.P11626385689297546118

/-! ## A061904.P15826321309353992503

`eq[A061903(n), A132126(n+1)]`
-/

namespace A061904.P15826321309353992503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061904.P15826321309353992503

/-! ## A061904.P12575058948500622396

`eq[A061903(n), A267084(n+1)]`
-/

namespace A061904.P12575058948500622396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267084 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061904.P12575058948500622396

/-! ## A061904.P7357562348566527988

`eq[A019426(2*n), A061903(n)]`
-/

namespace A061904.P7357562348566527988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061904.P7357562348566527988

/-! ## A061904.P15346544405146467038

`eq[n, A028310(n)*A061903(n)]`
-/

namespace A061904.P15346544405146467038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061904.P15346544405146467038

/-!
# A061905: The iterative cycle: n -> sum of digits of n^2 has only two distinct elements.

The programs for A061905, there is no canonical definition to state claims against.
-/

/-! ## A061905.P969161404609698323

`eq[2, A061903(n)]`
-/

namespace A061905.P969161404609698323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061905.P969161404609698323

/-! ## A061905.P2418351588367677252

`lt[1, A143629(A004159(n))]`
-/

namespace A061905.P2418351588367677252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143629 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061905.P2418351588367677252

/-!
# A061906: Obtain m by omitting trailing zeros from n; a(n) = smallest k such that k*m is a palindrome.

The programs for A061906, there is no canonical definition to state claims against.
-/

/-! ## A061906.P17502303267561719042

`or(A050782(n), A217096(A082216(n)))`
-/

namespace A061906.P17502303267561719042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A050782 n) (A217096 (A082216 n).toNat)

end

end A061906.P17502303267561719042

/-! ## A061906.P7216870739745683570

`A050782(n)^A050782(n)^A055641(n)`
-/

namespace A061906.P7216870739745683570
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A050782 n : ℝ) ^ ((A050782 n : ℚ) ^ (A055641 n : ℤ) : ℝ)

end

end A061906.P7216870739745683570

/-! ## A061906.P755883465903962513

`A050782(n)+A217096(A082216(n))*A232990(n)`
-/

namespace A061906.P755883465903962513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050782 n + A217096 (A082216 n).toNat * A232990 n

end

end A061906.P755883465903962513

/-! ## A061906.P2406770680785756793

`A050782(n)+A014029(n²)`
-/

namespace A061906.P2406770680785756793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050782 n + A014029 (n ^ 2)

end

end A061906.P2406770680785756793

/-! ## A061906.P8636819860171364327

`A055641(A056142(n))+A050782(n)`
-/

namespace A061906.P8636819860171364327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A056142 n).toNat + A050782 n

end

end A061906.P8636819860171364327

/-! ## A061906.P16419688698730796630

`A028310(A050782(n))`
-/

namespace A061906.P16419688698730796630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A050782 n).toNat

end

end A061906.P16419688698730796630

/-! ## A061906.P412757362646153329

`A065033(2*A050782(n))`
-/

namespace A061906.P412757362646153329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * A050782 n).toNat

end

end A061906.P412757362646153329

/-! ## A061906.P14857902894204169339

`∏{d}[A050782(n), A014963(#)]`
-/

namespace A061906.P14857902894204169339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A014963 d

end

end A061906.P14857902894204169339

/-! ## A061906.P7154440903015587631

`A050782(A118759(n))+A000007(A050782(n))`
-/

namespace A061906.P7154440903015587631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050782 (A118759 n).toNat + A000007 (A050782 n).toNat

end

end A061906.P7154440903015587631

/-!
# A061907: The iterative cycle: n -> sum of digits of n^2 has only four distinct elements.

The programs for A061907, there is no canonical definition to state claims against.
-/

/-! ## A061907.P13086784575365169018

`lt[3, A061903(n)]`
-/

namespace A061907.P13086784575365169018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061907.P13086784575365169018

/-! ## A061907.P13905653648498537472

`eq[3, A061903(A004159(n))]`
-/

namespace A061907.P13905653648498537472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061907.P13905653648498537472

/-! ## A061907.P15941019022278791892

`eq[4, A061903(A028310(n))]`
-/

namespace A061907.P15941019022278791892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061907.P15941019022278791892

/-! ## A061907.P12933276180110616300

`eq[A040002(n), A061903(n)]`
-/

namespace A061907.P12933276180110616300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P12933276180110616300

/-! ## A061907.P3173659379996686887

`eq[A061903(n), A255176(n)]`
-/

namespace A061907.P3173659379996686887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255176 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P3173659379996686887

/-! ## A061907.P1295020225928182350

`eq[A061903(n), A267649(n)]`
-/

namespace A061907.P1295020225928182350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267649 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P1295020225928182350

/-! ## A061907.P8515080479638093759

`eq[A061903(n), A297217(n+1)]`
-/

namespace A061907.P8515080479638093759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297217 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P8515080479638093759

/-! ## A061907.P17546540744869799133

`eq[(A054977(n)+1)², A061903(n)]`
-/

namespace A061907.P17546540744869799133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054977 n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P17546540744869799133

/-! ## A061907.P11764961609360342310

`eq[A040350(2*n), A061903(n)]`
-/

namespace A061907.P11764961609360342310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040350 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061903 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061907.P11764961609360342310

/-!
# A061909: Skinny numbers: numbers n such that there are no carries when n is squared by "long multiplication".

The programs for A061909, there is no canonical definition to state claims against.
-/

/-! ## A061909.P13110221364906975913

`sqrt(A129967(1+n))`
-/

namespace A061909.P13110221364906975913
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A129967 (1 + n) : ℝ)

end

end A061909.P13110221364906975913

/-! ## A061909.P13239421396334738953

`root(A129967(n+1), 2)`
-/

namespace A061909.P13239421396334738953
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A129967 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A061909.P13239421396334738953

/-! ## A061909.P7602393039473059667

`comp[A123977(n+1)]`
-/

namespace A061909.P7602393039473059667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A061909.P7602393039473059667

/-! ## A061909.P11569173892206018812

`eq[0, A067552(n)]`
-/

namespace A061909.P11569173892206018812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067552 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061909.P11569173892206018812

/-! ## A061909.P8359566561610835869

`eq[0, A069912(n)]`
-/

namespace A061909.P8359566561610835869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069912 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061909.P8359566561610835869

/-! ## A061909.P9959093733691797991

`eq[A004159(n), A118881(n)]`
-/

namespace A061909.P9959093733691797991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061909.P9959093733691797991

/-! ## A061909.P15568997356265574643

`eq[A007953(n)², A004159(n)]`
-/

namespace A061909.P15568997356265574643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061909.P15568997356265574643

/-! ## A061909.P4904047481134491970

`eq[n², A059729(n)]`
-/

namespace A061909.P4904047481134491970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061909.P4904047481134491970

/-! ## A061909.P7654303560643677122

`lt[A069912(n), char[A007094(n)]]`
-/

namespace A061909.P7654303560643677122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069912 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061909.P7654303560643677122

/-! ## A061909.P16768084889618160904

`eq[(A169805(n)/2)², A004159(n)]`
-/

namespace A061909.P16768084889618160904
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A169805 n : ℚ) / 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A061909.P16768084889618160904

/-!
# A061910: Positive numbers k such that sum of digits of k^2 is a square.

The programs for A061910, there is no canonical definition to state claims against.
-/

/-! ## A061910.P13407712385510053011

`sqrt(A053057(2+n))`
-/

namespace A061910.P13407712385510053011
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053057 (2 + n) : ℝ)

end

end A061910.P13407712385510053011

/-! ## A061910.P18328144561770054028

`root(A053057(n+2), 2)`
-/

namespace A061910.P18328144561770054028
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053057 (n + 2) : ℝ) ^ (1 / (2 : ℝ))

end

end A061910.P18328144561770054028

/-! ## A061910.P2855183176905252542

`eq[0, A390908(A004159(n))]`
-/

namespace A061910.P2855183176905252542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390908 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061910.P2855183176905252542

/-! ## A061910.P17853915588712968504

`eq[1, A010052(A004159(n+1))]+1`
-/

namespace A061910.P17853915588712968504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A004159 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A061910.P17853915588712968504

/-! ## A061910.P6392100914947957816

`eq[A000038(n), A053188(A004159(n))]`
-/

namespace A061910.P6392100914947957816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053188 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061910.P6392100914947957816

/-! ## A061910.P7501595554882943401

`eq[2, A000122(A118881(n)-A067552(n))]`
-/

namespace A061910.P7501595554882943401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A118881 n - A067552 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061910.P7501595554882943401

/-! ## A061910.P7276048154170347873

`eq[A000007(n), A053188(A004159(n))]`
-/

namespace A061910.P7276048154170347873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053188 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061910.P7276048154170347873

/-! ## A061910.P11562777857727683430

`eq[A010052(A004159(n)), A057427(n)]`
-/

namespace A061910.P11562777857727683430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A004159 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061910.P11562777857727683430

/-! ## A061910.P9016229557355402897

`A018851(A053057(n+2))`
-/

namespace A061910.P9016229557355402897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A053057 (n + 2)).toNat

end

end A061910.P9016229557355402897

/-!
# A061911: Square root of the sum of the digits of k^2 when this sum is a square.

The programs for A061911, there is no canonical definition to state claims against.
-/

/-! ## A061911.P12840697510039333381

`sqrt(A004159(A061910(n+1)))`
-/

namespace A061911.P12840697510039333381
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A004159 (A061910 (n + 1)).toNat : ℝ)

end

end A061911.P12840697510039333381

/-! ## A061911.P15972173087275899521

`sqrt(A007953(A061910(n+1)²))`
-/

namespace A061911.P15972173087275899521
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007953 (A061910 (n + 1) ^ 2).toNat : ℝ)

end

end A061911.P15972173087275899521

/-! ## A061911.P11879658344346670950

`A037213(∑{digits}[A061910(n+1)², #])`
-/

namespace A061911.P11879658344346670950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P11879658344346670950

/-! ## A061911.P14119550428707740400

`A137734(∑{digits}[A061910(n+1)², #])`
-/

namespace A061911.P14119550428707740400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137734 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P14119550428707740400

/-! ## A061911.P5505590705403824988

`A137735(∑{digits}[A061910(n+1)², #])`
-/

namespace A061911.P5505590705403824988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P5505590705403824988

/-! ## A061911.P3476274893007213223

`sqrt(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P3476274893007213223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℝ)

end

end A061911.P3476274893007213223

/-! ## A061911.P14647762382079651419

`A000188(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P14647762382079651419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P14647762382079651419

/-! ## A061911.P5437632519712244788

`A000194(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P5437632519712244788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P5437632519712244788

/-! ## A061911.P1179306104622174107

`A000196(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P1179306104622174107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P1179306104622174107

/-! ## A061911.P8123540716773422088

`A003059(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P8123540716773422088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P8123540716773422088

/-! ## A061911.P10379959853242519165

`A056926(∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P10379959853242519165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A061911.P10379959853242519165

/-! ## A061911.P4667571391170440835

`A002260(2*∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P4667571391170440835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (2 * ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum)

end

end A061911.P4667571391170440835

/-! ## A061911.P13711312108657327387

`A002262(2*∑{digits}[A053057(n+2), #])`
-/

namespace A061911.P13711312108657327387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (2 * ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum)

end

end A061911.P13711312108657327387

/-! ## A061911.P13602249432735915861

`A000267(∑{digits}[A053057(n+2), #])/2`
-/

namespace A061911.P13602249432735915861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053057 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000267 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℚ) / 2

end

end A061911.P13602249432735915861

/-!
# A061912: a(n) is the smallest m for which sqrt(sum of digits of m^2) = n.

The programs for A061912, there is no canonical definition to state claims against.
-/

/-! ## A061912.P3047216368914546978

`sqrt(A067072(n))`
-/

namespace A061912.P3047216368914546978
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A067072 n : ℝ)

end

end A061912.P3047216368914546978

/-! ## A061912.P7565760538980295652

`A067072(n)^(A054977(n)/2)`
-/

namespace A061912.P7565760538980295652
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A067072 n : ℝ) ^ ((A054977 n : ℚ) / 2 : ℝ)

end

end A061912.P7565760538980295652

/-! ## A061912.P248254723126891426

`A067072(n)^(A364388(n+1)/2)`
-/

namespace A061912.P248254723126891426
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A067072 n : ℝ) ^ ((A364388 (n + 1) : ℚ) / 2 : ℝ)

end

end A061912.P248254723126891426

/-! ## A061912.P16601859755661675320

`A358702(abs(n²-1)+1)`
-/

namespace A061912.P16601859755661675320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358702 (|(n ^ 2 : ℤ) - 1| + 1).toNat

end

end A061912.P16601859755661675320

/-!
# A061914: Let H_n = n-th Hilbert matrix; sequence gives 1 / ( det(H_n) * denominator(permanent(H_n)) ).

The programs for A061914, there is no canonical definition to state claims against.
-/

/-! ## A061914.P13829544174909394318

`record[A135451(n)]/A101812(n+1)`
-/

namespace A061914.P13829544174909394318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135451 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A101812 (n + 1) : ℚ)

end

end A061914.P13829544174909394318

/-! ## A061914.P4743778701111724031

`A005249(n+1)/A101812(n+1)`
-/

namespace A061914.P4743778701111724031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005249 (n + 1) : ℚ) / (A101812 (n + 1) : ℚ)

end

end A061914.P4743778701111724031

/-!
# A061915: Obtain m by omitting trailing zeros from n; a(n) = smallest multiple k*m which is a palindrome with even digits, or -1 if no such multiple exists.

The programs for A061915, there is no canonical definition to state claims against.
-/

/-! ## A061915.P2749780582235045012

`or(A010815(A027602(n+4)), A062293(n))`
-/

namespace A061915.P2749780582235045012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010815 (A027602 (n + 4)).toNat) (A062293 n)

end

end A061915.P2749780582235045012

/-! ## A061915.P3677425479613234168

`or(-A025441(n), A329249(n^A006723(n)))`
-/

namespace A061915.P3677425479613234168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A025441 n) (A329249 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A006723 n : ℤ))).toNat)

end

end A061915.P3677425479613234168

/-! ## A061915.P614181898776681656

`or(-A025441(n), A329249(n^A058058(n+1)))`
-/

namespace A061915.P614181898776681656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A025441 n) (A329249 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A058058 (n + 1) : ℤ))).toNat)

end

end A061915.P614181898776681656

/-!
# A061916: Obtain m by omitting trailing zeros from n; a(n) = smallest k such that k*m is a palindrome with even digits, or -1 if no such multiple exists.

The programs for A061916, there is no canonical definition to state claims against.
-/

/-! ## A061916.P17034753762170966954

`or(A061797(n), A131531(A061815(n)))`
-/

namespace A061916.P17034753762170966954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A061797 n) (A131531 (A061815 n).toNat)

end

end A061916.P17034753762170966954

/-!
# A061917: Either a palindrome or becomes a palindrome if trailing 0's are omitted.

The programs for A061917, there is no canonical definition to state claims against.
-/

/-! ## A061917.P6135127479413247196

`lt[A261424(A004086(n)), 1]`
-/

namespace A061917.P6135127479413247196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261424 (A004086 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061917.P6135127479413247196

/-! ## A061917.P5499786975579035305

`eq[A004086(n), A047813(n)]`
-/

namespace A061917.P5499786975579035305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061917.P5499786975579035305

/-! ## A061917.P9014924248721901727

`eq[A056964(n), A262223(n)]`
-/

namespace A061917.P9014924248721901727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056964 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262223 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061917.P9014924248721901727

/-! ## A061917.P16733934155924446778

`eq[A004086(n), A331472(n)]`
-/

namespace A061917.P16733934155924446778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331472 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061917.P16733934155924446778

/-! ## A061917.P3045846084279704542

`eq[A047813(n), A331472(n)]`
-/

namespace A061917.P3045846084279704542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331472 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061917.P3045846084279704542

/-! ## A061917.P779227623692411388

`eq[1, A136522(A056964(n)-n)]`
-/

namespace A061917.P779227623692411388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A056964 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061917.P779227623692411388

/-! ## A061917.P7870957555327306618

`lt[A338827(A004086(n)), A176895(n)]`
-/

namespace A061917.P7870957555327306618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061917.P7870957555327306618

/-! ## A061917.P764792451110828011

`eq[1, A061906(n)]`
-/

namespace A061917.P764792451110828011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061906 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061917.P764792451110828011

/-! ## A061917.P12672178140171561657

`lt[A338827(A004086(n)), A280193(2*n)]`
-/

namespace A061917.P12672178140171561657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061917.P12672178140171561657

/-! ## A061917.P8950059815861382668

`lt[A338827(A004086(n)), A165093(n)]`
-/

namespace A061917.P8950059815861382668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061917.P8950059815861382668

/-! ## A061917.P18100037289072501094

`eq[1, A061674(n)]`
-/

namespace A061917.P18100037289072501094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061674 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061917.P18100037289072501094

/-! ## A061917.P9437331755989205657

`lt[A338827(A004086(n)), A165074(n)]`
-/

namespace A061917.P9437331755989205657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165074 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061917.P9437331755989205657

/-! ## A061917.P7503632881003466815

`lt[A338827(A004086(n)), A340704(n+1)]`
-/

namespace A061917.P7503632881003466815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061917.P7503632881003466815

/-! ## A061917.P13083443915845296187

`eq[n, A062279(n)]`
-/

namespace A061917.P13083443915845296187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062279 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061917.P13083443915845296187

/-! ## A061917.P9174540066943013824

`record[A005843(n)-A062279(n)]`
-/

namespace A061917.P9174540066943013824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - A062279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061917.P9174540066943013824

/-!
# A061920: A list of equal temperaments (equal divisions of the octave) whose nearest scale steps are closer and closer approximations to the 7 pairs of complementary target ratios needed to express the 12 unsymmetrical steps of the untempered (Just Intonation) scale known as the Duodene: 3/2 and 4/3, 5/4 and 8/5, 6/5 and 5/3, 9/8 and 16/9, 10/9 and 9/5, 16/15 and 15/8 and 45/32 and 64/45.

The programs for A061920, there is no canonical definition to state claims against.
-/

/-! ## A061920.P14934867541552193462

`lt[2%A184257(3*(n+1)), 1]+1`
-/

namespace A061920.P14934867541552193462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 2 (A184257 (3 * (n + 1)))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A061920.P14934867541552193462

/-! ## A061920.P17933712577171342877

`∑[dr(A317081(A000927(n+1)))]`
-/

namespace A061920.P17933712577171342877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A317081 (A000927 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061920.P17933712577171342877

/-! ## A061920.P8933301522893083286

`lt[A184257(3*(n+1)), A063438(n+1)]+1`
-/

namespace A061920.P8933301522893083286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184257 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063438 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A061920.P8933301522893083286

/-! ## A061920.P17002899702915260351

`lt[A155864(3*n+1), A160761(2*(n+1))]+1`
-/

namespace A061920.P17002899702915260351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155864 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160761 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A061920.P17002899702915260351

/-! ## A061920.P10496076394896284086

`A008620(eq[A008620(n), A240808(n)])`
-/

namespace A061920.P10496076394896284086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A061920.P10496076394896284086

/-!
# A061921: A list of equal temperaments (equal divisions of the octave) whose nearest scale steps are closer and closer approximations to the 11 pairs of target ratios needed to express the 22 steps of the theoretical Hindu scale known as the 22 Srutis: 45/32 and 64/45, 27/20 and 40/27, 4/3 and 3/2, 81/64 and 128/81, 5/4 and 8/5, 6/5 and 5/3, 32/27 and 27/16, 9/8 and 16/9, 10/9 and 9/5, 16/15 and 15/8, 256/243 and 243/128.

The programs for A061921, there is no canonical definition to state claims against.
-/

/-! ## A061921.P7495994267092173676

`∑[gcd(A195882(n+1), A195930(3*(n+1)))]`
-/

namespace A061921.P7495994267092173676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A195882 (n + 1)) (A195930 (3 * (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061921.P7495994267092173676

/-! ## A061921.P18303191088833809918

`∑[gcd(A281891(3*n+4), A281922(n+4))]`
-/

namespace A061921.P18303191088833809918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A281891 (3 * n + 4)) (A281922 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061921.P18303191088833809918

/-! ## A061921.P4766256489685085194

`∑[A103760(A005472(A036026(n)))]`
-/

namespace A061921.P4766256489685085194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103760 (A005472 (A036026 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061921.P4766256489685085194

/-! ## A061921.P3841035772168373900

`∑[A003557(A065650(A008929(n+1)))]`
-/

namespace A061921.P3841035772168373900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A065650 (A008929 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061921.P3841035772168373900

/-! ## A061921.P9522075715517073889

`∑[A185294(A258851(n))+1]`
-/

namespace A061921.P9522075715517073889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185294 (A258851 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061921.P9522075715517073889

/-!
# A061922: Xcatalans - produced as a self-convolved sequence like Catalan numbers (A000108) but use carryless GF(2)[ X ] polynomial multiplication.

The programs for A061922, there is no canonical definition to state claims against.
-/

/-! ## A061922.P13466358353257740217

`A290134(n)+A084928(A131051(n+1))`
-/

namespace A061922.P13466358353257740217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290134 n + A084928 (A131051 (n + 1)).toNat

end

end A061922.P13466358353257740217

/-! ## A061922.P11334245151196524994

`A000108(n)-A344837(A126740(n+1))`
-/

namespace A061922.P11334245151196524994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n - A344837 (A126740 (n + 1)).toNat

end

end A061922.P11334245151196524994

/-! ## A061922.P5291313362408044577

`A187188(A126947(n+1))`
-/

namespace A061922.P5291313362408044577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187188 (A126947 (n + 1)).toNat

end

end A061922.P5291313362408044577

/-! ## A061922.P16017844913836660559

`A122005(A022874(n+2))`
-/

namespace A061922.P16017844913836660559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122005 (A022874 (n + 2)).toNat

end

end A061922.P16017844913836660559

/-!
# A061923: Numbers k such that the difference between k and its reversal is a nonzero cube.

The programs for A061923, there is no canonical definition to state claims against.
-/

/-! ## A061923.P524600507385537629

`∩[A029742(n+1), A061379(n+1)]`
-/

namespace A061923.P524600507385537629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061923.P524600507385537629

/-!
# A061924: Number of combinations in card games with 4 suits and 4 players.

The programs for A061924, the canonical program `A061924.P3736276386566321569` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061924 has offset 0).

The definition of A061924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061924.P3736276386566321569

`(4*n)!/(4*n-n)!`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061924

/-- `(4*n)!/(4*n-n)!` -/
def P3736276386566321569.Spec : Prop :=
  ∀ n, P3736276386566321569.a n = (A061924 n : ℚ)

end A061924

/-! ## A061924.P1807615907818920735

`C(4*n, n)*n!`
-/

namespace A061924.P1807615907818920735
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * n) n * Nat.factorial n

end

end A061924.P1807615907818920735

namespace A061924

/-- `C(4*n, n)*n!` -/
def P1807615907818920735.Spec : Prop :=
  ∀ n, (P1807615907818920735.a n : ℤ) = A061924 n

end A061924

/-! ## A061924.P10729344120264955292

`n!*A005810(n)`
-/

namespace A061924.P10729344120264955292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A005810 n

end

end A061924.P10729344120264955292

namespace A061924

/-- `n!*A005810(n)` -/
def P10729344120264955292.Spec : Prop :=
  ∀ n, P10729344120264955292.a n = A061924 n

end A061924

/-! ## A061924.P4219163766599539970

`n!*A119304(∑[n])`
-/

namespace A061924.P4219163766599539970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A119304 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061924.P4219163766599539970

namespace A061924

/-- `n!*A119304(∑[n])` -/
def P4219163766599539970.Spec : Prop :=
  ∀ n, P4219163766599539970.a n = A061924 n

end A061924

/-! ## A061924.P5469192318008500686

`n!*A264773(∑[n])`
-/

namespace A061924.P5469192318008500686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A264773 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061924.P5469192318008500686

namespace A061924

/-- `n!*A264773(∑[n])` -/
def P5469192318008500686.Spec : Prop :=
  ∀ n, P5469192318008500686.a n = A061924 n

end A061924

/-!
# A061925: a(n) = ceiling(n^2/2) + 1.

The programs for A061925, the canonical program `A061925.P12870392969338772725` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061925 has offset 0).

The definition of A061925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n²/2)+1` (program `A061925.P12870392969338772725`, by `A061925.P12870392969338772725.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061925.P12870392969338772725

`ceil(n²/2)+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061925

/-- `ceil(n²/2)+1` -/
def P12870392969338772725.Spec : Prop :=
  ∀ n, P12870392969338772725.a n = A061925 n

theorem P12870392969338772725.correct : P12870392969338772725.Spec := by
  intro n
  simp only [A061925]

end A061925

/-! ## A061925.P7160728588863209481

`ogf((1-x^2+2x^3)/(1-2x+2x^3-x^4))`
-/

namespace A061925.P7160728588863209481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 2] [1, -2, 0, 2, -1] n

end

end A061925.P7160728588863209481

namespace A061925

/-- `ogf((1-x^2+2x^3)/(1-2x+2x^3-x^4))` -/
def P7160728588863209481.Spec : Prop :=
  ∀ n, P7160728588863209481.a n = A061925 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P7160728588863209481.correct : P7160728588863209481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061925, Nat.add_sub_cancel, A061925.P7160728588863209481.a, A061925.P12870392969338772725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A061925

/-! ## A061925.P15515823507884650610

`a(n-1)+2*floor((n-1)/2)+1` with `a(0)=1`
-/

namespace A061925.P15515823507884650610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * ⌊((n : ℤ) - 1 : ℚ) / 2⌋ + 1

end

end A061925.P15515823507884650610

namespace A061925

/-- `a(n-1)+2*floor((n-1)/2)+1` -/
def P15515823507884650610.Spec : Prop :=
  ∀ n, P15515823507884650610.a n = A061925 n

end A061925

/-! ## A061925.P9813066398612082169

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=6`
-/

namespace A061925.P9813066398612082169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 6] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A061925.P9813066398612082169

namespace A061925

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P9813066398612082169.Spec : Prop :=
  ∀ n, P9813066398612082169.a n = A061925 n

end A061925

/-! ## A061925.P12531147785145106497

`∑[abs(or(1, -n))]`
-/

namespace A061925.P12531147785145106497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(n : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061925.P12531147785145106497

namespace A061925

/-- `∑[abs(or(1, -n))]` -/
def P12531147785145106497.Spec : Prop :=
  ∀ n, P12531147785145106497.a n = A061925 n

end A061925

/-! ## A061925.P13848994497863621599

`ceil(or(2, n²)/2)`
-/

namespace A061925.P13848994497863621599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 2 (n ^ 2) : ℚ) / 2⌉

end

end A061925.P13848994497863621599

namespace A061925

/-- `ceil(or(2, n²)/2)` -/
def P13848994497863621599.Spec : Prop :=
  ∀ n, P13848994497863621599.a n = A061925 n

end A061925

/-! ## A061925.P12748179369403744115

`round(or(2, n²)/2)`
-/

namespace A061925.P12748179369403744115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 2 (n ^ 2) : ℚ) / 2)

end

end A061925.P12748179369403744115

namespace A061925

/-- `round(or(2, n²)/2)` -/
def P12748179369403744115.Spec : Prop :=
  ∀ n, P12748179369403744115.a n = A061925 n

end A061925

/-! ## A061925.P17823458287629585193

`ceil(xor(2, n²)/2)`
-/

namespace A061925.P17823458287629585193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 2 (n ^ 2) : ℚ) / 2⌉

end

end A061925.P17823458287629585193

namespace A061925

/-- `ceil(xor(2, n²)/2)` -/
def P17823458287629585193.Spec : Prop :=
  ∀ n, P17823458287629585193.a n = A061925 n

end A061925

/-! ## A061925.P18265833467905011196

`round(xor(2, n²)/2)`
-/

namespace A061925.P18265833467905011196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 2 (n ^ 2) : ℚ) / 2)

end

end A061925.P18265833467905011196

namespace A061925

/-- `round(xor(2, n²)/2)` -/
def P18265833467905011196.Spec : Prop :=
  ∀ n, P18265833467905011196.a n = A061925 n

end A061925

/-! ## A061925.P7279809085421383342

`∑[or(1, abs(1-n))]`
-/

namespace A061925.P7279809085421383342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061925.P7279809085421383342

namespace A061925

/-- `∑[or(1, abs(1-n))]` -/
def P7279809085421383342.Spec : Prop :=
  ∀ n, P7279809085421383342.a n = A061925 n

end A061925

/-! ## A061925.P14126634219602933355

`∑[fp[xor(1, n+1)]]`
-/

namespace A061925.P14126634219602933355
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061925.P14126634219602933355

namespace A061925

/-- `∑[fp[xor(1, n+1)]]` -/
def P14126634219602933355.Spec : Prop :=
  ∀ n, (P14126634219602933355.a n : ℤ) = A061925 n

end A061925

/-! ## A061925.P15818371160857553533

`∑[(1-n)%2+n]`
-/

namespace A061925.P15818371160857553533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 - (n : ℤ)) 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061925.P15818371160857553533

namespace A061925

/-- `∑[(1-n)%2+n]` -/
def P15818371160857553533.Spec : Prop :=
  ∀ n, P15818371160857553533.a n = A061925 n

end A061925

/-! ## A061925.P4038470787865894610

`∑[n-(n-1)%2]`
-/

namespace A061925.P4038470787865894610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod ((n : ℤ) - 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061925.P4038470787865894610

namespace A061925

/-- `∑[n-(n-1)%2]` -/
def P4038470787865894610.Spec : Prop :=
  ∀ n, P4038470787865894610.a n = A061925 n

end A061925

/-! ## A061925.P15105512177854371578

`floor(tan(1)+n²/2)`
-/

namespace A061925.P15105512177854371578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (1 : ℝ) + ((n ^ 2 : ℚ) / 2 : ℝ)⌋

end

end A061925.P15105512177854371578

namespace A061925

/-- `floor(tan(1)+n²/2)` -/
def P15105512177854371578.Spec : Prop :=
  ∀ n, P15105512177854371578.a n = A061925 n

end A061925

/-! ## A061925.P8827206430031388882

`floor(asin(1)+n²/2)`
-/

namespace A061925.P8827206430031388882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arcsin (1 : ℝ) + ((n ^ 2 : ℚ) / 2 : ℝ)⌋

end

end A061925.P8827206430031388882

namespace A061925

/-- `floor(asin(1)+n²/2)` -/
def P8827206430031388882.Spec : Prop :=
  ∀ n, P8827206430031388882.a n = A061925 n

end A061925

/-! ## A061925.P6453356334146538657

`ceil(n²/2-cos(3))`
-/

namespace A061925.P6453356334146538657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n ^ 2 : ℚ) / 2 : ℝ) - Real.cos (3 : ℝ)⌉

end

end A061925.P6453356334146538657

namespace A061925

/-- `ceil(n²/2-cos(3))` -/
def P6453356334146538657.Spec : Prop :=
  ∀ n, P6453356334146538657.a n = A061925 n

end A061925

/-! ## A061925.P8396865568535525853

`floor(cosh(1)+n²/2)`
-/

namespace A061925.P8396865568535525853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (1 : ℝ) + ((n ^ 2 : ℚ) / 2 : ℝ)⌋

end

end A061925.P8396865568535525853

namespace A061925

/-- `floor(cosh(1)+n²/2)` -/
def P8396865568535525853.Spec : Prop :=
  ∀ n, P8396865568535525853.a n = A061925 n

end A061925

/-! ## A061925.P6798078623841156631

`round((n²-tan(2))/2)`
-/

namespace A061925.P6798078623841156631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n ^ 2 : ℝ) - Real.tan (2 : ℝ)) / 2)

end

end A061925.P6798078623841156631

namespace A061925

/-- `round((n²-tan(2))/2)` -/
def P6798078623841156631.Spec : Prop :=
  ∀ n, P6798078623841156631.a n = A061925 n

end A061925

/-! ## A061925.P6120394585636197181

`round(atan(2)+n²/2)`
-/

namespace A061925.P6120394585636197181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (2 : ℝ) + ((n ^ 2 : ℚ) / 2 : ℝ))

end

end A061925.P6120394585636197181

namespace A061925

/-- `round(atan(2)+n²/2)` -/
def P6120394585636197181.Spec : Prop :=
  ∀ n, P6120394585636197181.a n = A061925 n

end A061925

/-! ## A061925.P6784862276226996380

`floor((sinh(2)+n²)/2)`
-/

namespace A061925.P6784862276226996380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sinh (2 : ℝ) + (n ^ 2 : ℝ)) / 2⌋

end

end A061925.P6784862276226996380

namespace A061925

/-- `floor((sinh(2)+n²)/2)` -/
def P6784862276226996380.Spec : Prop :=
  ∀ n, P6784862276226996380.a n = A061925 n

end A061925

/-!
# A061926: Square table by antidiagonals where odd rows are partial sums of previous row, even rows are sums of pairs of values in previous row and initial row is 0 and 1 alternating.

The programs for A061926, there is no canonical definition to state claims against.
-/

/-! ## A061926.P17516049228231861875

`A131810(2^A131781(n+1)/2)`
-/

namespace A061926.P17516049228231861875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131810 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A131781 (n + 1) : ℤ) / 2)).toNat

end

end A061926.P17516049228231861875

/-! ## A061926.P9545614664692139371

`A357705(A118349(n+1))`
-/

namespace A061926.P9545614664692139371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357705 (A118349 (n + 1)).toNat

end

end A061926.P9545614664692139371

/-! ## A061926.P9985410928433369762

`A257992(A066119(n+1))`
-/

namespace A061926.P9985410928433369762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (A066119 (n + 1)).toNat

end

end A061926.P9985410928433369762

/-! ## A061926.P14107724147906886185

`A131576(A221929(n+1))`
-/

namespace A061926.P14107724147906886185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131576 (A221929 (n + 1)).toNat

end

end A061926.P14107724147906886185

/-!
# A061927: a(n) = n*(n+1)*(2*n+1)*(n^2+n+3)/30.

The programs for A061927, the canonical program `A061927.P12487663962227944421` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061927 has offset 0).

The definition of A061927 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A061927.anchor (n : ℕ) : (A061927 n : ℚ) = (n * (n + 1) * (2 * n + 1) * (n ^ 2 + n + 3) : ℚ) / 30` in `Proof.A061.A061927`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061927.P11851273412082840033

`ogf((x+3x^2+3x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A061927.P11851273412082840033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 3, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A061927.P11851273412082840033

namespace A061927

/-- `ogf((x+3x^2+3x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P11851273412082840033.Spec : Prop :=
  ∀ n, P11851273412082840033.a n = A061927 n

end A061927

/-! ## A061927.P12487663962227944421

`n*(n+1)*(2*n+1)*(n²+n+3)/30`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061927

/-- `n*(n+1)*(2*n+1)*(n²+n+3)/30` -/
def P12487663962227944421.Spec : Prop :=
  ∀ n, P12487663962227944421.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P13594991512442653657

`∑[∑[C(2*n, 3)]+n²]`
-/

namespace A061927.P13594991512442653657
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P13594991512442653657

namespace A061927

/-- `∑[∑[C(2*n, 3)]+n²]` -/
def P13594991512442653657.Spec : Prop :=
  ∀ n, (P13594991512442653657.a n : ℤ) = A061927 n

end A061927

/-! ## A061927.P3419868601423954668

`∑[n*n*xor(2, n²)/3]`
-/

namespace A061927.P3419868601423954668
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((n : ℚ) * ((Nat.xor 2 (n ^ 2) : ℚ) / 3))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P3419868601423954668

namespace A061927

/-- `∑[n*n*xor(2, n²)/3]` -/
def P3419868601423954668.Spec : Prop :=
  ∀ n, P3419868601423954668.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P11219067021482562122

`∑[n*(n+2*∑[C(n, 2)])]`
-/

namespace A061927.P11219067021482562122
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2 * (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P11219067021482562122

namespace A061927

/-- `∑[n*(n+2*∑[C(n, 2)])]` -/
def P11219067021482562122.Spec : Prop :=
  ∀ n, (P11219067021482562122.a n : ℤ) = A061927 n

end A061927

/-! ## A061927.P9271833141366309137

`∑[n*∑[∑[∪[2*n, 2^n]]]]`
-/

namespace A061927.P9271833141366309137
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f4 j = x) ∨ ∃ j, f5 j = x) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P9271833141366309137

namespace A061927

/-- `∑[n*∑[∑[∪[2*n, 2^n]]]]` -/
def P9271833141366309137.Spec : Prop :=
  ∀ n, (P9271833141366309137.a n : ℤ) = A061927 n

end A061927

/-! ## A061927.P11849146988581907949

`∑[C(n²+1, 2)-C(n², 2)/3]`
-/

namespace A061927.P11849146988581907949
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2 + 1) 2 : ℚ) - (Nat.choose (n ^ 2) 2 : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P11849146988581907949

namespace A061927

/-- `∑[C(n²+1, 2)-C(n², 2)/3]` -/
def P11849146988581907949.Spec : Prop :=
  ∀ n, P11849146988581907949.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P2348388951691693496

`∑[(∑[n²]-C(n, 2))*2*n]/2`
-/

namespace A061927.P2348388951691693496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)) * (2 * n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A061927.P2348388951691693496

namespace A061927

/-- `∑[(∑[n²]-C(n, 2))*2*n]/2` -/
def P2348388951691693496.Spec : Prop :=
  ∀ n, P2348388951691693496.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P549227067255023582

`n²*(n²-1)/3+a(n-1)+n²` with `a(0)=0`
-/

namespace A061927.P549227067255023582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  ((n ^ 2 : ℤ) * ((n ^ 2 : ℤ) - 1) : ℚ) / 3 + (a (n - 1) + (n ^ 2 : ℚ))

end

end A061927.P549227067255023582

namespace A061927

/-- `n²*(n²-1)/3+a(n-1)+n²` -/
def P549227067255023582.Spec : Prop :=
  ∀ n, P549227067255023582.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P7129540853163878093

`∑[A035598(n)/2]`
-/

namespace A061927.P7129540853163878093
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035598 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P7129540853163878093

namespace A061927

/-- `∑[A035598(n)/2]` -/
def P7129540853163878093.Spec : Prop :=
  ∀ n, P7129540853163878093.a n = (A061927 n : ℚ)

end A061927

/-! ## A061927.P13942528404014865949

`∑[n*A006527(n)]`
-/

namespace A061927.P13942528404014865949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006527 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P13942528404014865949

namespace A061927

/-- `∑[n*A006527(n)]` -/
def P13942528404014865949.Spec : Prop :=
  ∀ n, P13942528404014865949.a n = A061927 n

end A061927

/-! ## A061927.P11459109438320492687

`∑[A112742(n)+n²]`
-/

namespace A061927.P11459109438320492687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112742 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P11459109438320492687

namespace A061927

/-- `∑[A112742(n)+n²]` -/
def P11459109438320492687.Spec : Prop :=
  ∀ n, P11459109438320492687.a n = A061927 n

end A061927

/-! ## A061927.P6166282365045562185

`A277228(n)+∑[∑[n²]]`
-/

namespace A061927.P6166282365045562185
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277228 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A061927.P6166282365045562185

namespace A061927

/-- `A277228(n)+∑[∑[n²]]` -/
def P6166282365045562185.Spec : Prop :=
  ∀ n, P6166282365045562185.a n = A061927 n

end A061927

/-! ## A061927.P15228321488027947605

`A069038(n)-a(n-1)` with `a(0)=0`
-/

namespace A061927.P15228321488027947605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A069038 n - a (n - 1)

end

end A061927.P15228321488027947605

namespace A061927

/-- `A069038(n)-a(n-1)` -/
def P15228321488027947605.Spec : Prop :=
  ∀ n, P15228321488027947605.a n = A061927 n

end A061927

/-! ## A061927.P14057553662414816824

`a(n-1)+A014820(n-1)` with `a(0)=0`
-/

namespace A061927.P14057553662414816824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A014820 (n - 1)

end

end A061927.P14057553662414816824

namespace A061927

/-- `a(n-1)+A014820(n-1)` -/
def P14057553662414816824.Spec : Prop :=
  ∀ n, P14057553662414816824.a n = A061927 n

end A061927

/-! ## A061927.P15120784918682226060

`A277229(n)-A002415(n)`
-/

namespace A061927.P15120784918682226060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277229 n - A002415 n

end

end A061927.P15120784918682226060

namespace A061927

/-- `A277229(n)-A002415(n)` -/
def P15120784918682226060.Spec : Prop :=
  ∀ n, P15120784918682226060.a n = A061927 n

end A061927

/-! ## A061927.P2309943555889708818

`∑[A014820(n)]-A014820(n)`
-/

namespace A061927.P2309943555889708818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014820 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014820 n

end

end A061927.P2309943555889708818

namespace A061927

/-- `∑[A014820(n)]-A014820(n)` -/
def P2309943555889708818.Spec : Prop :=
  ∀ n, P2309943555889708818.a n = A061927 n

end A061927

/-! ## A061927.P11638360361518152588

`∑[A087483(n²)-1]`
-/

namespace A061927.P11638360361518152588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087483 (n ^ 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P11638360361518152588

namespace A061927

/-- `∑[A087483(n²)-1]` -/
def P11638360361518152588.Spec : Prop :=
  ∀ n, P11638360361518152588.a n = A061927 n

end A061927

/-! ## A061927.P2538607437132891362

`∑[A032765(n²)]`
-/

namespace A061927.P2538607437132891362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P2538607437132891362

namespace A061927

/-- `∑[A032765(n²)]` -/
def P2538607437132891362.Spec : Prop :=
  ∀ n, P2538607437132891362.a n = A061927 n

end A061927

/-! ## A061927.P12794221892088519765

`∑[A000212(n²+1)]`
-/

namespace A061927.P12794221892088519765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (n ^ 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061927.P12794221892088519765

namespace A061927

/-- `∑[A000212(n²+1)]` -/
def P12794221892088519765.Spec : Prop :=
  ∀ n, P12794221892088519765.a n = A061927 n

end A061927

/-!
# A061928: Array T(n,m) = 1/beta(n+1,m+1) read by antidiagonals.

The programs for A061928, the canonical program `A061928.P7626325743492745551` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061928 has offset 1).

The definition of A061928 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061928.P16731188048194251046

`(row(n)+3)*(A014430(n)+1)`
-/

namespace A061928.P16731188048194251046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 3 : ℤ) * (A014430 n + 1)

end

end A061928.P16731188048194251046

namespace A061928

/-- `(row(n)+3)*(A014430(n)+1)` -/
def P16731188048194251046.Spec : Prop :=
  ∀ n, P16731188048194251046.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P6069746649767749786

`(2+∑[char[∑[n]]])*A014410(n+2)`
-/

namespace A061928.P6069746649767749786
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A014410 (n + 2)

end

end A061928.P6069746649767749786

namespace A061928

/-- `(2+∑[char[∑[n]]])*A014410(n+2)` -/
def P6069746649767749786.Spec : Prop :=
  ∀ n, P6069746649767749786.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P17102662224507183292

`(∑[char[∑[n]]]+2)*A028327(n)/2`
-/

namespace A061928.P17102662224507183292
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℕ) : ℚ) * ((A028327 n : ℚ) / 2)

end

end A061928.P17102662224507183292

namespace A061928

/-- `(∑[char[∑[n]]]+2)*A028327(n)/2` -/
def P17102662224507183292.Spec : Prop :=
  ∀ n, P17102662224507183292.a n = (A061928 (n + 1) : ℚ)

end A061928

/-! ## A061928.P3977809604450502475

`(∑[char[∑[n]]]+2)*sqrt(A014719(n+2))`
-/

namespace A061928.P3977809604450502475
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℕ) : ℝ) * Real.sqrt (A014719 (n + 2) : ℝ)

end

end A061928.P3977809604450502475

namespace A061928

/-- `(∑[char[∑[n]]]+2)*sqrt(A014719(n+2))` -/
def P3977809604450502475.Spec : Prop :=
  ∀ n, P3977809604450502475.a n = (A061928 (n + 1) : ℝ)

end A061928

/-! ## A061928.P4432039984498385629

`A194121(n)+A059797(n)`
-/

namespace A061928.P4432039984498385629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194121 n + A059797 n

end

end A061928.P4432039984498385629

namespace A061928

/-- `A194121(n)+A059797(n)` -/
def P4432039984498385629.Spec : Prop :=
  ∀ n, P4432039984498385629.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P7626325743492745551

`A014410(n+2)*A133196(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A061928

/-- `A014410(n+2)*A133196(n+1)` -/
def P7626325743492745551.Spec : Prop :=
  ∀ n, P7626325743492745551.a n = A061928 (n + 1)

theorem P7626325743492745551.correct : P7626325743492745551.Spec := by
  intro n
  simp only [A061928, Nat.add_sub_cancel]

end A061928

/-! ## A061928.P16027867207281659540

`A014410(n+2)+A003057(n+2)*A014410(n+2)`
-/

namespace A061928.P16027867207281659540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014410 (n + 2) + A003057 (n + 2) * A014410 (n + 2)

end

end A061928.P16027867207281659540

namespace A061928

/-- `A014410(n+2)+A003057(n+2)*A014410(n+2)` -/
def P16027867207281659540.Spec : Prop :=
  ∀ n, P16027867207281659540.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P8026300816216356130

`A003506(lt[1, col(n)])`
-/

namespace A061928.P8026300816216356130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003506 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A061928.P8026300816216356130

namespace A061928

/-- `A003506(lt[1, col(n)])` -/
def P8026300816216356130.Spec : Prop :=
  ∀ n, P8026300816216356130.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P2649452679014868824

`A135853(comp[∑[n]]+comp[∑[n]]-n)`
-/

namespace A061928.P2649452679014868824
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135853 ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + ((SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℤ) - (n : ℤ))).toNat

end

end A061928.P2649452679014868824

namespace A061928

/-- `A135853(comp[∑[n]]+comp[∑[n]]-n)` -/
def P2649452679014868824.Spec : Prop :=
  ∀ n, P2649452679014868824.a n = A061928 (n + 1)

end A061928

/-! ## A061928.P16635273085253226852

`A318762(2*A098350(n+1))`
-/

namespace A061928.P16635273085253226852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (2 * A098350 (n + 1)).toNat

end

end A061928.P16635273085253226852

namespace A061928

/-- `A318762(2*A098350(n+1))` -/
def P16635273085253226852.Spec : Prop :=
  ∀ n, P16635273085253226852.a n = A061928 (n + 1)

end A061928

/-!
# A061929: Triangle with n >= k >= 0 where a(n,k) = 2^k*3^(n-k)*(C(n+1,0)+C(n+1,1)+...C(n+1,k)).

The programs for A061929, the canonical program `A061929.P2019304074523951389` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061929 has offset 0).

The definition of A061929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061929.P2019304074523951389

`A054143(C(row(n)+1, 2)+col(n))*A036561(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061929

/-- `A054143(C(row(n)+1, 2)+col(n))*A036561(C(row(n)+1, 2)+row(n)-col(n))` -/
def P2019304074523951389.Spec : Prop :=
  ∀ n, P2019304074523951389.a n = A061929 n

theorem P2019304074523951389.correct : P2019304074523951389.Spec := by
  intro n
  simp only [A061929]

end A061929

/-! ## A061929.P5451189000352294663

`A038220(n)+2*T(n-1,k-1)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A061929.P5451189000352294663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038220 n + 2 * SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A061929.P5451189000352294663

namespace A061929

/-- `A038220(n)+2*T(n-1,k-1)+2*T(n-1,k-1)` -/
def P5451189000352294663.Spec : Prop :=
  ∀ n, P5451189000352294663.a n = A061929 n

end A061929

/-! ## A061929.P10346754905062245999

`A054143(n)*A175840(n)`
-/

namespace A061929.P10346754905062245999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054143 n * A175840 n

end

end A061929.P10346754905062245999

namespace A061929

/-- `A054143(n)*A175840(n)` -/
def P10346754905062245999.Spec : Prop :=
  ∀ n, P10346754905062245999.a n = A061929 n

end A061929

/-! ## A061929.P2379899304720710524

`A036561(A061579(n))*A054143(n)`
-/

namespace A061929.P2379899304720710524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (A061579 n).toNat * A054143 n

end

end A061929.P2379899304720710524

namespace A061929

/-- `A036561(A061579(n))*A054143(n)` -/
def P2379899304720710524.Spec : Prop :=
  ∀ n, P2379899304720710524.a n = A061929 n

end A061929

/-! ## A061929.P7085971336364165634

`(A140513(n)-A104709(n))*A175840(n)`
-/

namespace A061929.P7085971336364165634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A140513 n - A104709 n) * A175840 n

end

end A061929.P7085971336364165634

namespace A061929

/-- `(A140513(n)-A104709(n))*A175840(n)` -/
def P7085971336364165634.Spec : Prop :=
  ∀ n, P7085971336364165634.a n = A061929 n

end A061929

/-! ## A061929.P18175548429111514501

`A104709(A061579(n))*A175840(n)`
-/

namespace A061929.P18175548429111514501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104709 (A061579 n).toNat * A175840 n

end

end A061929.P18175548429111514501

namespace A061929

/-- `A104709(A061579(n))*A175840(n)` -/
def P18175548429111514501.Spec : Prop :=
  ∀ n, P18175548429111514501.a n = A061929 n

end A061929

/-! ## A061929.P15237757341370991157

`A008949(A007401(n+1))*A175840(n)`
-/

namespace A061929.P15237757341370991157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008949 (A007401 (n + 1)).toNat * A175840 n

end

end A061929.P15237757341370991157

namespace A061929

/-- `A008949(A007401(n+1))*A175840(n)` -/
def P15237757341370991157.Spec : Prop :=
  ∀ n, P15237757341370991157.a n = A061929 n

end A061929

/-!
# A061930: Square array read by antidiagonals of T(n,k)=T(n-1,[k/2])+T(n-1,[k/3]) with T(0,0)=1.

The programs for A061930, there is no canonical definition to state claims against.
-/

/-! ## A061930.P16356403840112187607

`A059268(n)-A191347(A276974(n))`
-/

namespace A061930.P16356403840112187607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n - A191347 (A276974 n).toNat

end

end A061930.P16356403840112187607

/-! ## A061930.P9783654785961269174

`A341584(A061980(n))`
-/

namespace A061930.P9783654785961269174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341584 (A061980 n).toNat

end

end A061930.P9783654785961269174

/-! ## A061930.P11911501031357955047

`A366388(2^A059683(n+3)+1)`
-/

namespace A061930.P11911501031357955047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A059683 (n + 3) : ℤ) + 1)).toNat

end

end A061930.P11911501031357955047

/-! ## A061930.P16498136804623163820

`A381975(n)%(A194136(n+1)+1)`
-/

namespace A061930.P16498136804623163820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381975 n) (A194136 (n + 1) + 1)

end

end A061930.P16498136804623163820

/-! ## A061930.P16620932190850285159

`and(A005117(n+1), A048896(A001006(n)))`
-/

namespace A061930.P16620932190850285159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005117 (n + 1)) (A048896 (A001006 n).toNat)

end

end A061930.P16620932190850285159

/-!
# A061931: Numbers k such that k divides the (right) concatenation of all numbers <= k written in base 2 (most significant digit on right).

The programs for A061931, there is no canonical definition to state claims against.
-/

/-! ## A061931.P8309236464446639434

`or(2*n+1, A130575(A103529(n+1)))`
-/

namespace A061931.P8309236464446639434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n + 1 : ℤ) (A130575 (A103529 (n + 1)).toNat)

end

end A061931.P8309236464446639434

/-! ## A061931.P13947295110247300908

`or(A000009(n), A124132(A239453(n)))`
-/

namespace A061931.P13947295110247300908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000009 n) (A124132 (A239453 n).toNat)

end

end A061931.P13947295110247300908

/-!
# A061932: Numbers n such that n divides the (right) concatenation of all numbers <= n written in base 3 (most significant digit on right, least significant zeros not written).

The programs for A061932, there is no canonical definition to state claims against.
-/

/-! ## A061932.P17022078340839541829

`A002264(xor(A001111(n+1), A017113(n)))`
-/

namespace A061932.P17022078340839541829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (Int.xor (A001111 (n + 1)) (A017113 n)).toNat

end

end A061932.P17022078340839541829

/-!
# A061933: Numbers n such that n divides the (right) concatenation of all numbers <= n written in base 4 (most significant digit on right, least significant zeros not written).

The programs for A061933, there is no canonical definition to state claims against.
-/

/-! ## A061933.P18246474768951748095

`∑[A007732(∑[A305987(n)])]`
-/

namespace A061933.P18246474768951748095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305987 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007732 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061933.P18246474768951748095

/-! ## A061933.P11159564236408446072

`∑[A018679(A060473(n+1)²)]`
-/

namespace A061933.P11159564236408446072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018679 (A060473 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061933.P11159564236408446072

/-! ## A061933.P16093755676707563771

`record[A120562(∑[A098755(3*n)])]`
-/

namespace A061933.P16093755676707563771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098755 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120562 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061933.P16093755676707563771

/-!
# A061938: Numbers n such that n divides the (right) concatenation of all numbers <= n written in base 9 (most significant digit on right).

The programs for A061938, there is no canonical definition to state claims against.
-/

/-! ## A061938.P3553377900769035723

`xor(n², A342854(∑[n]+4))`
-/

namespace A061938.P3553377900769035723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n ^ 2 : ℤ) (A342854 (∑ j ∈ Finset.range (n + 1), f1 j + 4))

end

end A061938.P3553377900769035723

/-!
# A061939: Numbers n such that n divides the (right) concatenation of all numbers <= n written in base 10 (most significant digit on right).

The programs for A061939, there is no canonical definition to state claims against.
-/

/-! ## A061939.P8037736885616084445

`∑[A213939(A263144(3*n+4))]`
-/

namespace A061939.P8037736885616084445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213939 (A263144 (3 * n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061939.P8037736885616084445

/-!
# A061944: Numbers k such that k divides the (right) concatenation of all numbers <= k written in base 15 (most significant digit on right).

The programs for A061944, there is no canonical definition to state claims against.
-/

/-! ## A061944.P1184535239241889179

`A308179(A000045(3*n+1)*A237984(n+1))`
-/

namespace A061944.P1184535239241889179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308179 (A000045 (3 * n + 1) * A237984 (n + 1)).toNat

end

end A061944.P1184535239241889179

/-!
# A061949: Numbers k such that k divides the (right) concatenation of all numbers <= k written in base 20 (most significant digit on right).

The programs for A061949, there is no canonical definition to state claims against.
-/

/-! ## A061949.P9390729720413375075

`A347520(A029513(n+1))`
-/

namespace A061949.P9390729720413375075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347520 (A029513 (n + 1)).toNat

end

end A061949.P9390729720413375075

/-!
# A061955: Numbers k such that k divides the (left) concatenation of all numbers <= k written in base 2 (most significant digit on right).

The programs for A061955, there is no canonical definition to state claims against.
-/

/-! ## A061955.P15501360700253829283

`A382483(a(n-1)²)` with `a(0)=1, a(1)=3`
-/

namespace A061955.P15501360700253829283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A382483 (a (n - 1) ^ 2).toNat

end

end A061955.P15501360700253829283

/-!
# A061956: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 3 (most significant digit on right).

The programs for A061956, there is no canonical definition to state claims against.
-/

/-! ## A061956.P4798251408540212564

`∑[A370328(A370286(n))]`
-/

namespace A061956.P4798251408540212564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370328 (A370286 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061956.P4798251408540212564

/-! ## A061956.P16696912789725511825

`∑[A072994(A038059(n+1))]`
-/

namespace A061956.P16696912789725511825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072994 (A038059 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061956.P16696912789725511825

/-!
# A061960: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 7 (most significant digit on right).

The programs for A061960, there is no canonical definition to state claims against.
-/

/-! ## A061960.P7215951171472662174

`A090639(A329452(n)+A007556(n))`
-/

namespace A061960.P7215951171472662174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090639 (A329452 n + A007556 n).toNat

end

end A061960.P7215951171472662174

/-!
# A061961: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 8 (most significant digit on right).

The programs for A061961, there is no canonical definition to state claims against.
-/

/-! ## A061961.P2792932147049376804

`A209839(A038566(n+1)*A272362(n))`
-/

namespace A061961.P2792932147049376804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209839 (A038566 (n + 1) * A272362 n).toNat

end

end A061961.P2792932147049376804

/-!
# A061962: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 9 (most significant digit on right).

The programs for A061962, there is no canonical definition to state claims against.
-/

/-! ## A061962.P3287373995992128697

`A107408(A264443(n))+A033484(n)`
-/

namespace A061962.P3287373995992128697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107408 (A264443 n).toNat + A033484 n

end

end A061962.P3287373995992128697

/-!
# A061963: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 10 (most significant digit on right).

The programs for A061963, there is no canonical definition to state claims against.
-/

/-! ## A061963.P15267427478470658836

`or(1, A018627(A261931(n)))`
-/

namespace A061963.P15267427478470658836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A018627 (A261931 n).toNat)

end

end A061963.P15267427478470658836

/-!
# A061964: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 11 (most significant digit on right).

The programs for A061964, there is no canonical definition to state claims against.
-/

/-! ## A061964.P544739766801920668

`A008706(A050187(n)+A004019(n))`
-/

namespace A061964.P544739766801920668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A050187 n + A004019 n).toNat

end

end A061964.P544739766801920668

/-!
# A061968: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 15 (most significant digit on right).

The programs for A061968, there is no canonical definition to state claims against.
-/

/-! ## A061968.P6262606375049465505

`A357694(n+7)+A331423(A000272(n))`
-/

namespace A061968.P6262606375049465505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357694 (n + 7) + A331423 (A000272 n).toNat

end

end A061968.P6262606375049465505

/-!
# A061974: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 21 (most significant digit on right).

The programs for A061974, there is no canonical definition to state claims against.
-/

/-! ## A061974.P13476760905922676897

`record[(5^floor(n/2))%A336778(n+2)]`
-/

namespace A061974.P13476760905922676897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) (A336778 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061974.P13476760905922676897

/-!
# A061976: Numbers n such that n divides the (left) concatenation of all numbers <= n written in base 23 (most significant digit on right).

The programs for A061976, there is no canonical definition to state claims against.
-/

/-! ## A061976.P6814380135614457728

`11*A248213(a(n-1)+1)` with `a(0)=1`
-/

namespace A061976.P6814380135614457728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  11 * A248213 (a (n - 1) + 1).toNat

end

end A061976.P6814380135614457728

/-!
# A061979: Floor of arithmetic-geometric mean of n and prime(n).

The programs for A061979, there is no canonical definition to state claims against.
-/

/-! ## A061979.P5827683802864339958

`A004526(A006093(n+1))+A000194(A089422(n))`
-/

namespace A061979.P5827683802864339958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A006093 (n + 1)).toNat + A000194 (A089422 n).toNat

end

end A061979.P5827683802864339958

/-!
# A061981: a(n) = 3^n - 2*n - 1.

The programs for A061981, the canonical program `A061981.P3646078623781529490` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061981 has offset 0).

The definition of A061981 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n-2*n-1` (program `A061981.P3646078623781529490`, by `A061981.P3646078623781529490.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061981.P2342606990927648864

`3^n-(2*n+1)`
-/

namespace A061981.P2342606990927648864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - (2 * n + 1 : ℤ)

end

end A061981.P2342606990927648864

namespace A061981

/-- `3^n-(2*n+1)` -/
def P2342606990927648864.Spec : Prop :=
  ∀ n, P2342606990927648864.a n = A061981 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2342606990927648864.correct : P2342606990927648864.Spec := by
  intro n
  simp only [A061981, Nat.add_sub_cancel, A061981.P2342606990927648864.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A061981

/-! ## A061981.P3646078623781529490

`3^n-2*n-1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061981

/-- `3^n-2*n-1` -/
def P3646078623781529490.Spec : Prop :=
  ∀ n, P3646078623781529490.a n = A061981 n

theorem P3646078623781529490.correct : P3646078623781529490.Spec := by
  intro n
  simp only [A061981]

end A061981

/-! ## A061981.P7712697835092906438

`ogf(4x^2/(1-5x+7x^2-3x^3))`
-/

namespace A061981.P7712697835092906438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4] [1, -5, 7, -3] n

end

end A061981.P7712697835092906438

namespace A061981

/-- `ogf(4x^2/(1-5x+7x^2-3x^3))` -/
def P7712697835092906438.Spec : Prop :=
  ∀ n, P7712697835092906438.a n = A061981 n

/-- Found by the tactic `generating_function`. -/
theorem P7712697835092906438.correct : P7712697835092906438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061981, Nat.add_sub_cancel, A061981.P7712697835092906438.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A061981

/-! ## A061981.P118758287954456537

`3*a(n-1)+4*n-4` with `a(0)=0`
-/

namespace A061981.P118758287954456537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) + (4 * n : ℤ) - 4

end

end A061981.P118758287954456537

namespace A061981

/-- `3*a(n-1)+4*n-4` -/
def P118758287954456537.Spec : Prop :=
  ∀ n, P118758287954456537.a n = A061981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P118758287954456537.correct : P118758287954456537.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061981, Nat.add_sub_cancel, A061981.P118758287954456537.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061981, Nat.add_sub_cancel, A061981.P118758287954456537.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061981

/-! ## A061981.P10803667262000617989

`3^n-record[xor(1, n)]`
-/

namespace A061981.P10803667262000617989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A061981.P10803667262000617989

namespace A061981

/-- `3^n-record[xor(1, n)]` -/
def P10803667262000617989.Spec : Prop :=
  ∀ n, P10803667262000617989.a n = A061981 n

end A061981

/-! ## A061981.P13665483281458822166

`xor(1, 3^n-(n+n))`
-/

namespace A061981.P13665483281458822166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((3 ^ n : ℤ) - (n + n : ℤ))

end

end A061981.P13665483281458822166

namespace A061981

/-- `xor(1, 3^n-(n+n))` -/
def P13665483281458822166.Spec : Prop :=
  ∀ n, P13665483281458822166.a n = A061981 n

end A061981

/-! ## A061981.P6019676335486826662

`∑[ogf(4x^2/(1-4x+3x^2))]`
-/

namespace A061981.P6019676335486826662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4] [1, -4, 3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061981.P6019676335486826662

namespace A061981

/-- `∑[ogf(4x^2/(1-4x+3x^2))]` -/
def P6019676335486826662.Spec : Prop :=
  ∀ n, P6019676335486826662.a n = A061981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6019676335486826662.correct : P6019676335486826662.Spec := by
  sequence_tactic Tactics.keepers_merged [A061981] [A061981.P6019676335486826662.f1, A061981.P6019676335486826662.a, A061981.P3646078623781529490.a] []

end A061981

/-! ## A061981.P10802930447665184760

`∑[3*a(n-1)+4]` with `a(0)=0, a(1)=0`
-/

namespace A061981.P10802930447665184760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  3 * f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061981.P10802930447665184760

namespace A061981

/-- `∑[3*a(n-1)+4]` -/
def P10802930447665184760.Spec : Prop :=
  ∀ n, (P10802930447665184760.a n : ℤ) = A061981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10802930447665184760.correct : P10802930447665184760.Spec := by
  sequence_tactic Tactics.keepers_merged [A061981] [A061981.P10802930447665184760.f1, A061981.P10802930447665184760.a, A061981.P3646078623781529490.a] []

end A061981

/-! ## A061981.P6049906043622872394

`∑[∑[3*a(n-1)]]` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A061981.P6049906043622872394
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 4] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061981.P6049906043622872394

namespace A061981

/-- `∑[∑[3*a(n-1)]]` -/
def P6049906043622872394.Spec : Prop :=
  ∀ n, (P6049906043622872394.a n : ℤ) = A061981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6049906043622872394.correct : P6049906043622872394.Spec := by
  sequence_tactic Tactics.keepers_merged [A061981] [A061981.P6049906043622872394.f2, A061981.P6049906043622872394.f1, A061981.P6049906043622872394.a, A061981.P3646078623781529490.a] []

end A061981

/-! ## A061981.P17780464194744307611

`4*(n-1)+3*a(n-1)` with `a(0)=0`
-/

namespace A061981.P17780464194744307611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 * ((n : ℤ) - 1) + 3 * a (n - 1)

end

end A061981.P17780464194744307611

namespace A061981

/-- `4*(n-1)+3*a(n-1)` -/
def P17780464194744307611.Spec : Prop :=
  ∀ n, P17780464194744307611.a n = A061981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17780464194744307611.correct : P17780464194744307611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061981, Nat.add_sub_cancel, A061981.P17780464194744307611.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061981, Nat.add_sub_cancel, A061981.P17780464194744307611.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061981

/-! ## A061981.P8440918689287693455

`3*a(n-1)-4*(1-n)` with `a(0)=0`
-/

namespace A061981.P8440918689287693455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) - 4 * (1 - (n : ℤ))

end

end A061981.P8440918689287693455

namespace A061981

/-- `3*a(n-1)-4*(1-n)` -/
def P8440918689287693455.Spec : Prop :=
  ∀ n, P8440918689287693455.a n = A061981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8440918689287693455.correct : P8440918689287693455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061981, Nat.add_sub_cancel, A061981.P8440918689287693455.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061981, Nat.add_sub_cancel, A061981.P8440918689287693455.a, A061981.P3646078623781529490.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061981

/-! ## A061981.P5295479087815832493

`∑[a(n-1)+a(n-1)+a(n-1)+4]` with `a(0)=0, a(1)=0`
-/

namespace A061981.P5295479087815832493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + (f1 (n - 1) + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061981.P5295479087815832493

namespace A061981

/-- `∑[a(n-1)+a(n-1)+a(n-1)+4]` -/
def P5295479087815832493.Spec : Prop :=
  ∀ n, (P5295479087815832493.a n : ℤ) = A061981 n

end A061981

/-! ## A061981.P13976766126002555137

`4*(A111277(n)-1)`
-/

namespace A061981.P13976766126002555137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A111277 n - 1)

end

end A061981.P13976766126002555137

namespace A061981

/-- `4*(A111277(n)-1)` -/
def P13976766126002555137.Spec : Prop :=
  ∀ n, P13976766126002555137.a n = A061981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13976766126002555137.correct : P13976766126002555137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061981] [A061981.P13976766126002555137.a, A061981.P3646078623781529490.a] [A111277, A111277.P12980364291347629386.a]

end A061981

/-! ## A061981.P10210364161351947399

`2*(A003462(n)-n)`
-/

namespace A061981.P10210364161351947399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A003462 n - (n : ℤ))

end

end A061981.P10210364161351947399

namespace A061981

/-- `2*(A003462(n)-n)` -/
def P10210364161351947399.Spec : Prop :=
  ∀ n, P10210364161351947399.a n = A061981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10210364161351947399.correct : P10210364161351947399.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061981] [A061981.P10210364161351947399.a, A061981.P3646078623781529490.a] [A003462, A003462.P13985754852886705544.a]

end A061981

/-! ## A061981.P4738709356380007780

`Δ[A007051(n)-n²]`
-/

namespace A061981.P4738709356380007780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061981.P4738709356380007780

namespace A061981

/-- `Δ[A007051(n)-n²]` -/
def P4738709356380007780.Spec : Prop :=
  ∀ n, P4738709356380007780.a n = A061981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4738709356380007780.correct : P4738709356380007780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061981] [A061981.P4738709356380007780.f1, A061981.P4738709356380007780.a, A061981.P3646078623781529490.a] [A007051, A007051.P7538091996316338365.a]

end A061981

/-! ## A061981.P8164080119972738541

`Δ[A115098(n)-n²]`
-/

namespace A061981.P8164080119972738541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061981.P8164080119972738541

namespace A061981

/-- `Δ[A115098(n)-n²]` -/
def P8164080119972738541.Spec : Prop :=
  ∀ n, P8164080119972738541.a n = A061981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8164080119972738541.correct : P8164080119972738541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061981] [A061981.P8164080119972738541.f1, A061981.P8164080119972738541.a, A061981.P3646078623781529490.a] [A115098, A115098.P17482726207794591744.a]

end A061981

/-! ## A061981.P12769119475392262587

`∑[2*(A133494(n)-1)]`
-/

namespace A061981.P12769119475392262587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A133494 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061981.P12769119475392262587

namespace A061981

/-- `∑[2*(A133494(n)-1)]` -/
def P12769119475392262587.Spec : Prop :=
  ∀ n, P12769119475392262587.a n = A061981 n

end A061981

/-! ## A061981.P11798706678165279989

`abs(1-A024024(n)+n)`
-/

namespace A061981.P11798706678165279989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A024024 n + (n : ℤ)|

end

end A061981.P11798706678165279989

namespace A061981

/-- `abs(1-A024024(n)+n)` -/
def P11798706678165279989.Spec : Prop :=
  ∀ n, P11798706678165279989.a n = A061981 n

end A061981

/-! ## A061981.P17267089577444068808

`abs(2*n-A024023(n))`
-/

namespace A061981.P17267089577444068808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A024023 n|

end

end A061981.P17267089577444068808

namespace A061981

/-- `abs(2*n-A024023(n))` -/
def P17267089577444068808.Spec : Prop :=
  ∀ n, P17267089577444068808.a n = A061981 n

end A061981

/-! ## A061981.P16804813166091877990

`A132308(n)%A104743(n)`
-/

namespace A061981.P16804813166091877990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132308 n) (A104743 n)

end

end A061981.P16804813166091877990

namespace A061981

/-- `A132308(n)%A104743(n)` -/
def P16804813166091877990.Spec : Prop :=
  ∀ n, P16804813166091877990.a n = A061981 n

end A061981

/-!
# A061982: a(n) = 3^n - (n+1)*(n+2)/2.

The programs for A061982, the canonical program `A061982.P13631117991356415151` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061982 has offset 0).

The definition of A061982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n-(n+1)*(n+2)/2` (program `A061982.P1393417499741606930`, by `A061982.P1393417499741606930.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061982.P13631117991356415151

`3^n-C(n+2, 2)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061982

/-- `3^n-C(n+2, 2)` -/
def P13631117991356415151.Spec : Prop :=
  ∀ n, P13631117991356415151.a n = A061982 n

theorem P13631117991356415151.correct : P13631117991356415151.Spec := by
  intro n
  simp only [A061982]

end A061982

/-! ## A061982.P2416236973794014586

`ogf((3x^2-x^3)/(1-6x+12x^2-10x^3+3x^4))`
-/

namespace A061982.P2416236973794014586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -1] [1, -6, 12, -10, 3] n

end

end A061982.P2416236973794014586

namespace A061982

/-- `ogf((3x^2-x^3)/(1-6x+12x^2-10x^3+3x^4))` -/
def P2416236973794014586.Spec : Prop :=
  ∀ n, P2416236973794014586.a n = A061982 n

/-- Found by the tactic `generating_function`. -/
theorem P2416236973794014586.correct : P2416236973794014586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061982, Nat.add_sub_cancel, A061982.P2416236973794014586.a, A061982.P13631117991356415151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A061982

/-! ## A061982.P1393417499741606930

`3^n-(n+1)*(n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A061982.P1393417499741606930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℚ) - ((n + 1) * (n + 2) : ℚ) / 2

end

end A061982.P1393417499741606930

namespace A061982

/-- `3^n-(n+1)*(n+2)/2` -/
def P1393417499741606930.Spec : Prop :=
  ∀ n, P1393417499741606930.a n = (A061982 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1393417499741606930.correct : P1393417499741606930.Spec := by
  intro n
  simp only [A061982, Nat.add_sub_cancel, A061982.P1393417499741606930.a, A061982.P13631117991356415151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061982

/-! ## A061982.P17190558768238002107

`∑[xor(n, -1)]+3^n`
-/

namespace A061982.P17190558768238002107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (3 ^ n : ℤ)

end

end A061982.P17190558768238002107

namespace A061982

/-- `∑[xor(n, -1)]+3^n` -/
def P17190558768238002107.Spec : Prop :=
  ∀ n, P17190558768238002107.a n = A061982 n

end A061982

/-! ## A061982.P11445838008857497449

`3^n-∑[abs(xor(n, -1))]`
-/

namespace A061982.P11445838008857497449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P11445838008857497449

namespace A061982

/-- `3^n-∑[abs(xor(n, -1))]` -/
def P11445838008857497449.Spec : Prop :=
  ∀ n, P11445838008857497449.a n = A061982 n

end A061982

/-! ## A061982.P6410657963898136487

`3*a(n-1)+n²-1` with `a(0)=0`
-/

namespace A061982.P6410657963898136487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) + ((n ^ 2 : ℤ) - 1)

end

end A061982.P6410657963898136487

namespace A061982

/-- `3*a(n-1)+n²-1` -/
def P6410657963898136487.Spec : Prop :=
  ∀ n, P6410657963898136487.a n = A061982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6410657963898136487.correct : P6410657963898136487.Spec := by
  sequence_tactic Tactics.keepers_merged [A061982] [A061982.P6410657963898136487.a, A061982.P13631117991356415151.a] []

end A061982

/-! ## A061982.P2070645507222961018

`n²-(1-3*a(n-1))` with `a(0)=0`
-/

namespace A061982.P2070645507222961018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - (1 - 3 * a (n - 1))

end

end A061982.P2070645507222961018

namespace A061982

/-- `n²-(1-3*a(n-1))` -/
def P2070645507222961018.Spec : Prop :=
  ∀ n, P2070645507222961018.a n = A061982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2070645507222961018.correct : P2070645507222961018.Spec := by
  sequence_tactic Tactics.keepers_merged [A061982] [A061982.P2070645507222961018.a, A061982.P13631117991356415151.a] []

end A061982

/-! ## A061982.P16095416595490661033

`∑[∑[3*a(n-1)+2]]` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A061982.P16095416595490661033
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 3] fun n f2 =>
  3 * f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P16095416595490661033

namespace A061982

/-- `∑[∑[3*a(n-1)+2]]` -/
def P16095416595490661033.Spec : Prop :=
  ∀ n, (P16095416595490661033.a n : ℤ) = A061982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16095416595490661033.correct : P16095416595490661033.Spec := by
  sequence_tactic Tactics.keepers_merged [A061982] [A061982.P16095416595490661033.f2, A061982.P16095416595490661033.f1, A061982.P16095416595490661033.a, A061982.P13631117991356415151.a] []

end A061982

/-! ## A061982.P16084321991995806857

`∑[∑[3*a(n-1)]-n]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A061982.P16084321991995806857
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P16084321991995806857

namespace A061982

/-- `∑[∑[3*a(n-1)]-n]` -/
def P16084321991995806857.Spec : Prop :=
  ∀ n, P16084321991995806857.a n = A061982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16084321991995806857.correct : P16084321991995806857.Spec := by
  sequence_tactic Tactics.keepers_merged [A061982] [A061982.P16084321991995806857.f2, A061982.P16084321991995806857.f1, A061982.P16084321991995806857.a, A061982.P13631117991356415151.a] []

end A061982

/-! ## A061982.P4555287448585659001

`3*a(n-1)+n*n-1` with `a(0)=0`
-/

namespace A061982.P4555287448585659001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) + (n * n : ℤ) - 1

end

end A061982.P4555287448585659001

namespace A061982

/-- `3*a(n-1)+n*n-1` -/
def P4555287448585659001.Spec : Prop :=
  ∀ n, P4555287448585659001.a n = A061982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4555287448585659001.correct : P4555287448585659001.Spec := by
  sequence_tactic Tactics.keepers_merged [A061982] [A061982.P4555287448585659001.a, A061982.P13631117991356415151.a] []

end A061982

/-! ## A061982.P16494177549148830071

`∑[∑[A052156(n)-1]]`
-/

namespace A061982.P16494177549148830071
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P16494177549148830071

namespace A061982

/-- `∑[∑[A052156(n)-1]]` -/
def P16494177549148830071.Spec : Prop :=
  ∀ n, P16494177549148830071.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16494177549148830071.correct : P16494177549148830071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P16494177549148830071.f2, A061982.P16494177549148830071.f1, A061982.P16494177549148830071.a, A061982.P13631117991356415151.a] [A052156, A052156.P6548149786995819042.a]

end A061982

/-! ## A061982.P8612420551364819804

`∑[A025192(n)-(n+1)]`
-/

namespace A061982.P8612420551364819804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P8612420551364819804

namespace A061982

/-- `∑[A025192(n)-(n+1)]` -/
def P8612420551364819804.Spec : Prop :=
  ∀ n, P8612420551364819804.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8612420551364819804.correct : P8612420551364819804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P8612420551364819804.f1, A061982.P8612420551364819804.a, A061982.P13631117991356415151.a] [A025192, A025192.P8781029619259186440.a]

end A061982

/-! ## A061982.P5423094183868291736

`∑[A154992(n+1)-n]`
-/

namespace A061982.P5423094183868291736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154992 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P5423094183868291736

namespace A061982

/-- `∑[A154992(n+1)-n]` -/
def P5423094183868291736.Spec : Prop :=
  ∀ n, P5423094183868291736.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5423094183868291736.correct : P5423094183868291736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P5423094183868291736.f1, A061982.P5423094183868291736.a, A061982.P13631117991356415151.a] [A154992, A154992.P16188601840061605728.a]

end A061982

/-! ## A061982.P13897955887256772338

`∑[A052919(n)-(n+2)]`
-/

namespace A061982.P13897955887256772338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052919 n - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P13897955887256772338

namespace A061982

/-- `∑[A052919(n)-(n+2)]` -/
def P13897955887256772338.Spec : Prop :=
  ∀ n, P13897955887256772338.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13897955887256772338.correct : P13897955887256772338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P13897955887256772338.f1, A061982.P13897955887256772338.a, A061982.P13631117991356415151.a] [A052919, A052919.P10447713765188693554.a]

end A061982

/-! ## A061982.P18192432464131688287

`Δ[A003462(n)-∑[∑[n]]]`
-/

namespace A061982.P18192432464131688287
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061982.P18192432464131688287

namespace A061982

/-- `Δ[A003462(n)-∑[∑[n]]]` -/
def P18192432464131688287.Spec : Prop :=
  ∀ n, P18192432464131688287.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18192432464131688287.correct : P18192432464131688287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P18192432464131688287.f3, A061982.P18192432464131688287.f2, A061982.P18192432464131688287.f1, A061982.P18192432464131688287.a, A061982.P13631117991356415151.a] [A003462, A003462.P13985754852886705544.a]

end A061982

/-! ## A061982.P18186980548707826178

`abs(∑[n+1]-A000244(n))`
-/

namespace A061982.P18186980548707826178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000244 n|

end

end A061982.P18186980548707826178

namespace A061982

/-- `abs(∑[n+1]-A000244(n))` -/
def P18186980548707826178.Spec : Prop :=
  ∀ n, P18186980548707826178.a n = A061982 n

end A061982

/-! ## A061982.P5277603783239038625

`abs(Δ[A000292(n)]-3^n)`
-/

namespace A061982.P5277603783239038625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n - (3 ^ n : ℤ)|

end

end A061982.P5277603783239038625

namespace A061982

/-- `abs(Δ[A000292(n)]-3^n)` -/
def P5277603783239038625.Spec : Prop :=
  ∀ n, P5277603783239038625.a n = A061982 n

end A061982

/-! ## A061982.P5329082617437520695

`∑[∑[A326339(n+1)]-n]`
-/

namespace A061982.P5329082617437520695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326339 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P5329082617437520695

namespace A061982

/-- `∑[∑[A326339(n+1)]-n]` -/
def P5329082617437520695.Spec : Prop :=
  ∀ n, P5329082617437520695.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5329082617437520695.correct : P5329082617437520695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P5329082617437520695.f2, A061982.P5329082617437520695.f1, A061982.P5329082617437520695.a, A061982.P13631117991356415151.a] [A326339, A326339.P1185651992630632068.a]

end A061982

/-! ## A061982.P5136821688072794600

`∑[A182522(2*n)-(n+1)]`
-/

namespace A061982.P5136821688072794600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (2 * n) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061982.P5136821688072794600

namespace A061982

/-- `∑[A182522(2*n)-(n+1)]` -/
def P5136821688072794600.Spec : Prop :=
  ∀ n, P5136821688072794600.a n = A061982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5136821688072794600.correct : P5136821688072794600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061982] [A061982.P5136821688072794600.f1, A061982.P5136821688072794600.a, A061982.P13631117991356415151.a] [A182522, A182522.P14682687547002529594.a]

end A061982

/-!
# A061983: a(n) = 3^n - (3*n^2 + n + 2)/2.

The programs for A061983, the canonical program `A061983.P6607070204655582781` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061983 has offset 0).

The definition of A061983 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n-(3*n²+n+2)/2` (program `A061983.P12408795949296462867`, by `A061983.P12408795949296462867.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061983.P2340261219356155918

`ogf((x^2+5x^3)/(1-6x+12x^2-10x^3+3x^4))`
-/

namespace A061983.P2340261219356155918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 5] [1, -6, 12, -10, 3] n

end

end A061983.P2340261219356155918

namespace A061983

/-- `ogf((x^2+5x^3)/(1-6x+12x^2-10x^3+3x^4))` -/
def P2340261219356155918.Spec : Prop :=
  ∀ n, P2340261219356155918.a n = A061983 n

/-- Found by the tactic `generating_function`. -/
theorem P2340261219356155918.correct : P2340261219356155918.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061983, Nat.add_sub_cancel, A061983.P2340261219356155918.a, A061983.P6607070204655582781.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A061983

/-! ## A061983.P12408795949296462867

`3^n-(3*n²+n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A061983.P12408795949296462867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℚ) - (3 * n ^ 2 + n + 2 : ℚ) / 2

end

end A061983.P12408795949296462867

namespace A061983

/-- `3^n-(3*n²+n+2)/2` -/
def P12408795949296462867.Spec : Prop :=
  ∀ n, P12408795949296462867.a n = (A061983 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12408795949296462867.correct : P12408795949296462867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A061983, Nat.add_sub_cancel, A061983.P12408795949296462867.a, A061983.P6607070204655582781.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A061983, Nat.add_sub_cancel, A061983.P12408795949296462867.a, A061983.P6607070204655582781.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061983

/-! ## A061983.P6607070204655582781

`6*a(n-1)-12*a(n-2)+10*a(n-3)-3*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=11`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061983

/-- `6*a(n-1)-12*a(n-2)+10*a(n-3)-3*a(n-4)` -/
def P6607070204655582781.Spec : Prop :=
  ∀ n, P6607070204655582781.a n = A061983 n

theorem P6607070204655582781.correct : P6607070204655582781.Spec := by
  intro n
  simp only [A061983]

end A061983

/-! ## A061983.P593228493309898884

`xor(∑[3*n]-n-3^n, -1)`
-/

namespace A061983.P593228493309898884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) - (3 ^ n : ℤ)) (-1)

end

end A061983.P593228493309898884

namespace A061983

/-- `xor(∑[3*n]-n-3^n, -1)` -/
def P593228493309898884.Spec : Prop :=
  ∀ n, P593228493309898884.a n = A061983 n

end A061983

/-! ## A061983.P3093116785414585502

`∑[∑[3*(a(n-1)+2)]]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A061983.P3093116785414585502
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  3 * (f2 (n - 1) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061983.P3093116785414585502

namespace A061983

/-- `∑[∑[3*(a(n-1)+2)]]` -/
def P3093116785414585502.Spec : Prop :=
  ∀ n, (P3093116785414585502.a n : ℤ) = A061983 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3093116785414585502.correct : P3093116785414585502.Spec := by
  sequence_tactic Tactics.keepers_merged [A061983] [A061983.P3093116785414585502.f2, A061983.P3093116785414585502.f1, A061983.P3093116785414585502.a, A061983.P6607070204655582781.a] []

end A061983

/-! ## A061983.P1165564240700435279

`∑[∑[∑[3*a(n-1)]]]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8`
-/

namespace A061983.P1165564240700435279
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 8] fun n f3 =>
  3 * f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061983.P1165564240700435279

namespace A061983

/-- `∑[∑[∑[3*a(n-1)]]]` -/
def P1165564240700435279.Spec : Prop :=
  ∀ n, (P1165564240700435279.a n : ℤ) = A061983 n

end A061983

/-! ## A061983.P8477875811494998138

`3^n-∑[a(n-1)+3]` with `a(0)=1, a(1)=2`
-/

namespace A061983.P8477875811494998138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A061983.P8477875811494998138

namespace A061983

/-- `3^n-∑[a(n-1)+3]` -/
def P8477875811494998138.Spec : Prop :=
  ∀ n, P8477875811494998138.a n = A061983 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8477875811494998138.correct : P8477875811494998138.Spec := by
  sequence_tactic Tactics.keepers_merged [A061983] [A061983.P8477875811494998138.f1, A061983.P8477875811494998138.a, A061983.P6607070204655582781.a] []

end A061983

/-! ## A061983.P4737300414375120239

`abs(∑[abs(1-3*n)]-A182522(2*n+1))`
-/

namespace A061983.P4737300414375120239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (3 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - A182522 (2 * n + 1)|

end

end A061983.P4737300414375120239

namespace A061983

/-- `abs(∑[abs(1-3*n)]-A182522(2*n+1))` -/
def P4737300414375120239.Spec : Prop :=
  ∀ n, P4737300414375120239.a n = A061983 n

end A061983

/-! ## A061983.P6714368338033663271

`abs(A000124(n)-A024025(n))`
-/

namespace A061983.P6714368338033663271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000124 n - A024025 n|

end

end A061983.P6714368338033663271

namespace A061983

/-- `abs(A000124(n)-A024025(n))` -/
def P6714368338033663271.Spec : Prop :=
  ∀ n, P6714368338033663271.a n = A061983 n

end A061983

/-! ## A061983.P11441436100784982905

`abs(A005449(n)-A024023(n))`
-/

namespace A061983.P11441436100784982905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A005449 n - A024023 n|

end

end A061983.P11441436100784982905

namespace A061983

/-- `abs(A005449(n)-A024023(n))` -/
def P11441436100784982905.Spec : Prop :=
  ∀ n, P11441436100784982905.a n = A061983 n

end A061983

/-! ## A061983.P8056404739143879037

`∑[A100702(n)-A008486(n)]`
-/

namespace A061983.P8056404739143879037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100702 n - A008486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061983.P8056404739143879037

namespace A061983

/-- `∑[A100702(n)-A008486(n)]` -/
def P8056404739143879037.Spec : Prop :=
  ∀ n, P8056404739143879037.a n = A061983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8056404739143879037.correct : P8056404739143879037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061983] [A061983.P8056404739143879037.f1, A061983.P8056404739143879037.a, A061983.P6607070204655582781.a] [A008486, A008486.P11623131867527198563.a, A100702, A100702.P932307620097519804.a]

end A061983

/-!
# A061984: a(n) = 1 + a([n/2]) + a([n/3]) with a(0) = 0.

The programs for A061984, the canonical program `A061984.P13230106018589773693` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061984 has offset 0).

The definition of A061984 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061984.P13230106018589773693

`a(floor(n/2))+a(floor(n/3))+1` with `a(0)=0`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061984

/-- `a(floor(n/2))+a(floor(n/3))+1` -/
def P13230106018589773693.Spec : Prop :=
  ∀ n, (P13230106018589773693.a n : ℤ) = A061984 n

theorem P13230106018589773693.correct : P13230106018589773693.Spec := by
  intro n
  simp only [A061984]

end A061984

/-! ## A061984.P618032190984118378

`A088468(n)-1`
-/

namespace A061984.P618032190984118378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088468 n - 1

end

end A061984.P618032190984118378

namespace A061984

/-- `A088468(n)-1` -/
def P618032190984118378.Spec : Prop :=
  ∀ n, P618032190984118378.a n = A061984 n

end A061984

/-! ## A061984.P13127849585667695537

`fp[∑[A061986(n)]]`
-/

namespace A061984.P13127849585667695537
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061986 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061984.P13127849585667695537

namespace A061984

/-- `fp[∑[A061986(n)]]` -/
def P13127849585667695537.Spec : Prop :=
  ∀ n, (P13127849585667695537.a n : ℤ) = A061984 n

end A061984

/-! ## A061984.P1231286032664374799

`A289207(A088468(n)+1)`
-/

namespace A061984.P1231286032664374799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A088468 n + 1).toNat

end

end A061984.P1231286032664374799

namespace A061984

/-- `A289207(A088468(n)+1)` -/
def P1231286032664374799.Spec : Prop :=
  ∀ n, P1231286032664374799.a n = A061984 n

end A061984

/-! ## A061984.P719432838820634375

`A289207(2*A088468(n))/2`
-/

namespace A061984.P719432838820634375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289207 (2 * A088468 n).toNat : ℚ) / 2

end

end A061984.P719432838820634375

namespace A061984

/-- `A289207(2*A088468(n))/2` -/
def P719432838820634375.Spec : Prop :=
  ∀ n, P719432838820634375.a n = (A061984 n : ℚ)

end A061984

/-! ## A061984.P12002573133455807505

`(A088468(n)+A000578(n))%(n+1)`
-/

namespace A061984.P12002573133455807505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088468 n + A000578 n) (n + 1 : ℤ)

end

end A061984.P12002573133455807505

namespace A061984

/-- `(A088468(n)+A000578(n))%(n+1)` -/
def P12002573133455807505.Spec : Prop :=
  ∀ n, P12002573133455807505.a n = A061984 n

end A061984

/-! ## A061984.P11707417832031539255

`A082479(Δ[n²])-1`
-/

namespace A061984.P11707417832031539255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082479 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A061984.P11707417832031539255

namespace A061984

/-- `A082479(Δ[n²])-1` -/
def P11707417832031539255.Spec : Prop :=
  ∀ n, P11707417832031539255.a n = A061984 n

end A061984

/-! ## A061984.P14922685818592008539

`A160519(A069924(2*n+1))-1`
-/

namespace A061984.P14922685818592008539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160519 (A069924 (2 * n + 1)).toNat - 1

end

end A061984.P14922685818592008539

namespace A061984

/-- `A160519(A069924(2*n+1))-1` -/
def P14922685818592008539.Spec : Prop :=
  ∀ n, P14922685818592008539.a n = A061984 n

end A061984

/-! ## A061984.P15290654014122122435

`A099741(3*n+1)-1`
-/

namespace A061984.P15290654014122122435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099741 (3 * n + 1) - 1

end

end A061984.P15290654014122122435

namespace A061984

/-- `A099741(3*n+1)-1` -/
def P15290654014122122435.Spec : Prop :=
  ∀ n, P15290654014122122435.a n = A061984 n

end A061984

/-! ## A061984.P5852468947562111780

`(A099741(n+1+2*n)+n)%(n+1)`
-/

namespace A061984.P5852468947562111780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099741 (n + 1 + 2 * n) + (n : ℤ)) (n + 1 : ℤ)

end

end A061984.P5852468947562111780

namespace A061984

/-- `(A099741(n+1+2*n)+n)%(n+1)` -/
def P5852468947562111780.Spec : Prop :=
  ∀ n, P5852468947562111780.a n = A061984 n

end A061984

/-! ## A061984.P2247913435588624179

`1-4/2+A099741(A047241(n+1))`
-/

namespace A061984.P2247913435588624179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (4 : ℚ) / 2 + (A099741 (A047241 (n + 1)).toNat : ℚ)

end

end A061984.P2247913435588624179

namespace A061984

/-- `1-4/2+A099741(A047241(n+1))` -/
def P2247913435588624179.Spec : Prop :=
  ∀ n, P2247913435588624179.a n = (A061984 n : ℚ)

end A061984

/-! ## A061984.P195286592417977983

`A070198(n)%A088468(n)`
-/

namespace A061984.P195286592417977983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A088468 n)

end

end A061984.P195286592417977983

namespace A061984

/-- `A070198(n)%A088468(n)` -/
def P195286592417977983.Spec : Prop :=
  ∀ n, P195286592417977983.a n = A061984 n

end A061984

/-! ## A061984.P14627901289898218770

`A079782(n+1)%A088468(n)`
-/

namespace A061984.P14627901289898218770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A088468 n)

end

end A061984.P14627901289898218770

namespace A061984

/-- `A079782(n+1)%A088468(n)` -/
def P14627901289898218770.Spec : Prop :=
  ∀ n, P14627901289898218770.a n = A061984 n

end A061984

/-! ## A061984.P1625876917741618491

`A083685(n+1)%A088468(n)`
-/

namespace A061984.P1625876917741618491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A088468 n)

end

end A061984.P1625876917741618491

namespace A061984

/-- `A083685(n+1)%A088468(n)` -/
def P1625876917741618491.Spec : Prop :=
  ∀ n, P1625876917741618491.a n = A061984 n

end A061984

/-! ## A061984.P265504962527061796

`A121934(n+1)%A088468(n)`
-/

namespace A061984.P265504962527061796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A088468 n)

end

end A061984.P265504962527061796

namespace A061984

/-- `A121934(n+1)%A088468(n)` -/
def P265504962527061796.Spec : Prop :=
  ∀ n, P265504962527061796.a n = A061984 n

end A061984

/-!
# A061985: Values which can occur in sequence b(k) = 1 + b(floor(k/2)) + b(floor(k/3)) with b(0) = 0, i.e., in A061984.

The programs for A061985, there is no canonical definition to state claims against.
-/

/-! ## A061985.P5672463835429481149

`a(n-1)+C(A022328(n)+A022329(n), A022328(n))` with `a(0)=0`
-/

namespace A061985.P5672463835429481149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + Nat.choose (A022328 n + A022329 n).toNat (A022328 n).toNat

end

end A061985.P5672463835429481149

/-! ## A061985.P2303712783650121696

`A160519(1+n)-1`
-/

namespace A061985.P2303712783650121696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160519 (1 + n) - 1

end

end A061985.P2303712783650121696

/-! ## A061985.P8759950272170303949

`A023443(A160519(n+1))`
-/

namespace A061985.P8759950272170303949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A160519 (n + 1)).toNat

end

end A061985.P8759950272170303949

/-! ## A061985.P10546124597153937632

`A061984(A069353(n+1))`
-/

namespace A061985.P10546124597153937632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061984 (A069353 (n + 1)).toNat

end

end A061985.P10546124597153937632

/-!
# A061986: Number of times n appears in sequence b(k) = 1 + b(floor(k/2)) + b(floor(k/3)) with b(0) = 0, i.e., in A061984.

The programs for A061986, the canonical program `A061986.P5717714300537939233` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061986 has offset 0).

The definition of A061986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1963 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061986.P5717714300537939233

`Δ[fp[A088468(n)]]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061986

/-- `Δ[fp[A088468(n)]]` -/
def P5717714300537939233.Spec : Prop :=
  ∀ n, P5717714300537939233.a n = A061986 n

theorem P5717714300537939233.correct : P5717714300537939233.Spec := by
  intro n
  simp only [A061986]

end A061986

/-! ## A061986.P10707822151640021020

`Δ[fp[A082479(2*n+1)]]`
-/

namespace A061986.P10707822151640021020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082479 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A061986.P10707822151640021020

namespace A061986

/-- `Δ[fp[A082479(2*n+1)]]` -/
def P10707822151640021020.Spec : Prop :=
  ∀ n, P10707822151640021020.a n = A061986 n

end A061986

/-! ## A061986.P2005971949685982502

`A121361(xor(2^val(n+1, 2), A136970(n+1)))`
-/

namespace A061986.P2005971949685982502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121361 (Int.xor (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A136970 (n + 1))).toNat

end

end A061986.P2005971949685982502

namespace A061986

/-- `A121361(xor(2^val(n+1, 2), A136970(n+1)))` -/
def P2005971949685982502.Spec : Prop :=
  ∀ n, P2005971949685982502.a n = A061986 n

end A061986

/-!
# A061987: Number of times n-th distinct value is repeated in sequence b(k) = 1 + b(floor(k/2)) + b(floor(k/3)) with b(0) = 0, i.e., in A061984; also number of times n-th distinct row is repeated in square array T(n,k) = T(n-1,k) + T(n-1,floor(k/2)) + T(n-1,floor(k/3)) with T(0,0) = 1, i.e., in A061980.

The programs for A061987, there is no canonical definition to state claims against.
-/

/-! ## A061987.P11383485050213349933

`A061986(A061985(n))`
-/

namespace A061987.P11383485050213349933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061986 (A061985 n).toNat

end

end A061987.P11383485050213349933

/-! ## A061987.P5640295211679193477

`abs(Δ[A003586(abs(1-n)+1)])`
-/

namespace A061987.P5640295211679193477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A061987.P5640295211679193477

/-! ## A061987.P2640894709646007516

`ceil(A003586(n+1)-A007694(n+1)/2)`
-/

namespace A061987.P2640894709646007516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003586 (n + 1) : ℚ) - (A007694 (n + 1) : ℚ) / 2⌉

end

end A061987.P2640894709646007516

/-! ## A061987.P1558574269151513680

`Δ[floor(A007694(n+1)/2)]`
-/

namespace A061987.P1558574269151513680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007694 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061987.P1558574269151513680

/-! ## A061987.P353779752776110255

`Δ[floor(A187778(n+1)/6)]`
-/

namespace A061987.P353779752776110255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A187778 (n + 1) : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061987.P353779752776110255

/-! ## A061987.P15310755743339267711

`Δ[A007694(n+1)]/A040000(n)`
-/

namespace A061987.P15310755743339267711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040000 n : ℚ)

end

end A061987.P15310755743339267711

/-! ## A061987.P5099567149628462096

`(A000007(n)+Δ[A007694(n+1)])/2`
-/

namespace A061987.P5099567149628462096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A061987.P5099567149628462096

/-! ## A061987.P1015053109773488962

`ceil((A007694(n+2)-A007694(n+1))/2)`
-/

namespace A061987.P1015053109773488962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007694 (n + 2) - A007694 (n + 1) : ℚ) / 2⌉

end

end A061987.P1015053109773488962

/-! ## A061987.P6476528756393864936

`Δ[A007694(n+1)]/A000032(C(2, n+2))`
-/

namespace A061987.P6476528756393864936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000032 (Nat.choose 2 (n + 2)) : ℚ)

end

end A061987.P6476528756393864936

/-! ## A061987.P9325233617971580811

`Δ[A007694(n+1)]/A020639(∏{p}[2*n, #])`
-/

namespace A061987.P9325233617971580811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (∏ p ∈ Nat.primeFactors (f2 n), p) : ℚ)

end

end A061987.P9325233617971580811

/-! ## A061987.P3763425613443764743

`Δ[A007694(n+1)]/A020639(A002202(n+1))`
-/

namespace A061987.P3763425613443764743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A002202 (n + 1)).toNat : ℚ)

end

end A061987.P3763425613443764743

/-! ## A061987.P11255149612364394125

`Δ[A007694(n+1)]/A014963(A061142(n+1))`
-/

namespace A061987.P11255149612364394125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A014963 (A061142 (n + 1)).toNat : ℚ)

end

end A061987.P11255149612364394125

/-! ## A061987.P12873130593173875121

`Δ[A007694(n+1)]/A020639(A000010(n+2))`
-/

namespace A061987.P12873130593173875121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A000010 (n + 2)).toNat : ℚ)

end

end A061987.P12873130593173875121

/-! ## A061987.P13006289487618544366

`Δ[A007694(n+1)]/A000034(A000040(n+1))`
-/

namespace A061987.P13006289487618544366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000034 (A000040 (n + 1)).toNat : ℚ)

end

end A061987.P13006289487618544366

/-! ## A061987.P5764198758204229115

`Δ[A007694(n+1)]/A020639(A090778(n+1))`
-/

namespace A061987.P5764198758204229115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A090778 (n + 1)).toNat : ℚ)

end

end A061987.P5764198758204229115

/-! ## A061987.P10786909521018794784

`Δ[A007694(n+1)]/A020639(A068997(n+1))`
-/

namespace A061987.P10786909521018794784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A068997 (n + 1)).toNat : ℚ)

end

end A061987.P10786909521018794784

/-! ## A061987.P5309931329684486231

`Δ[A007694(n+1)]/A020639(A246037(n))`
-/

namespace A061987.P5309931329684486231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A246037 n).toNat : ℚ)

end

end A061987.P5309931329684486231

/-! ## A061987.P8392291178734546930

`Δ[A007694(n+1)]/A020639(A002618(n+1))`
-/

namespace A061987.P8392291178734546930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A002618 (n + 1)).toNat : ℚ)

end

end A061987.P8392291178734546930

/-! ## A061987.P4131036752849764701

`Δ[A007694(n+1)]/A020639(A000132(n))`
-/

namespace A061987.P4131036752849764701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A000132 n).toNat : ℚ)

end

end A061987.P4131036752849764701

/-! ## A061987.P12243534059237699952

`A273943(Δ[A007694(n+1)])`
-/

namespace A061987.P12243534059237699952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (f1 (n + 1) - f1 n).toNat

end

end A061987.P12243534059237699952

/-! ## A061987.P10488869191468567435

`Δ[lt[∑{p}[2*n, #], 6]]`
-/

namespace A061987.P10488869191468567435
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A061987.P10488869191468567435

/-!
# A061988: Find smallest k such that k^n is a sum of n n-th powers, say k^n = T(n,1)^n + ... + T(n,n)^n. Sequence gives triangle of successive rows T(n,1), ..., T(n,n). T(n,1) = ... = T(n,n) = 0 indicates no solution exists.

The programs for A061988, there is no canonical definition to state claims against.
-/

/-! ## A061988.P9871880752561857621

`A018293(A317573(n+4)+n)`
-/

namespace A061988.P9871880752561857621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018293 (A317573 (n + 4) + (n : ℤ)).toNat

end

end A061988.P9871880752561857621

/-!
# A061989: Number of ways to place 3 nonattacking queens on a 3 X n board.

The programs for A061989, the canonical program `A061989.P5629500545080752389` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061989 has offset 0).

The definition of A061989 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061989.P12383818250954498664

`ogf((4x^4-2x^5+4x^6)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A061989.P12383818250954498664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 4, -2, 4] [1, -4, 6, -4, 1] n

end

end A061989.P12383818250954498664

namespace A061989

/-- `ogf((4x^4-2x^5+4x^6)/(1-4x+6x^2-4x^3+x^4))` -/
def P12383818250954498664.Spec : Prop :=
  ∀ n, P12383818250954498664.a n = A061989 n

/-- Found by the tactic `generating_function`. -/
theorem P12383818250954498664.correct : P12383818250954498664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061989, Nat.add_sub_cancel, A061989.P12383818250954498664.a, A061989.P5629500545080752389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A061989

/-! ## A061989.P5629500545080752389

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=4, a(5)=14, a(6)=36`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061989

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5629500545080752389.Spec : Prop :=
  ∀ n, P5629500545080752389.a n = A061989 n

theorem P5629500545080752389.correct : P5629500545080752389.Spec := by
  intro n
  simp only [A061989]

end A061989

/-! ## A061989.P13709683185499779693

`Δ[A108625(A022856(n+2))]`
-/

namespace A061989.P13709683185499779693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108625 (A022856 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061989.P13709683185499779693

namespace A061989

/-- `Δ[A108625(A022856(n+2))]` -/
def P13709683185499779693.Spec : Prop :=
  ∀ n, P13709683185499779693.a n = A061989 n

end A061989

/-! ## A061989.P8536172498661708197

`Δ[A108625(A016028(n+1)-1)]`
-/

namespace A061989.P8536172498661708197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108625 (A016028 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061989.P8536172498661708197

namespace A061989

/-- `Δ[A108625(A016028(n+1)-1)]` -/
def P8536172498661708197.Spec : Prop :=
  ∀ n, P8536172498661708197.a n = A061989 n

end A061989

/-! ## A061989.P14634112613213474008

`Δ[A108625(A000124(n)-A004275(n))]`
-/

namespace A061989.P14634112613213474008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108625 (A000124 n - A004275 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061989.P14634112613213474008

namespace A061989

/-- `Δ[A108625(A000124(n)-A004275(n))]` -/
def P14634112613213474008.Spec : Prop :=
  ∀ n, P14634112613213474008.a n = A061989 n

end A061989

/-! ## A061989.P3976212198593619982

`A108625(A089071(n+1))-A108625(A022856(n+2))`
-/

namespace A061989.P3976212198593619982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108625 (A089071 (n + 1)).toNat - A108625 (A022856 (n + 2)).toNat

end

end A061989.P3976212198593619982

namespace A061989

/-- `A108625(A089071(n+1))-A108625(A022856(n+2))` -/
def P3976212198593619982.Spec : Prop :=
  ∀ n, P3976212198593619982.a n = A061989 n

end A061989

/-! ## A061989.P13899865518020469578

`Δ[A027689(A108561(A238531(n)))]`
-/

namespace A061989.P13899865518020469578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027689 (A108561 (A238531 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061989.P13899865518020469578

namespace A061989

/-- `Δ[A027689(A108561(A238531(n)))]` -/
def P13899865518020469578.Spec : Prop :=
  ∀ n, P13899865518020469578.a n = A061989 n

end A061989

/-!
# A061990: Number of ways to place 4 nonattacking queens on a 4 X n board.

The programs for A061990, the canonical program `A061990.P15935890733255601597` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061990 has offset 0).

The definition of A061990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061990.P15935890733255601597

`ogf((2x^4+2x^5+6x^6+10x^7-6x^8+10x^9-2x^10+2x^11)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061990

/-- `ogf((2x^4+2x^5+6x^6+10x^7-6x^8+10x^9-2x^10+2x^11)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15935890733255601597.Spec : Prop :=
  ∀ n, P15935890733255601597.a n = A061990 n

theorem P15935890733255601597.correct : P15935890733255601597.Spec := by
  intro n
  simp only [A061990]

end A061990

/-! ## A061990.P15531899308757214158

`A053186(A272395(n))`
-/

namespace A061990.P15531899308757214158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A272395 n).toNat

end

end A061990.P15531899308757214158

namespace A061990

/-- `A053186(A272395(n))` -/
def P15531899308757214158.Spec : Prop :=
  ∀ n, P15531899308757214158.a n = A061990 n

end A061990

/-! ## A061990.P12381751311036622809

`A003963(Δ[A192745(n)])-A160602(n)`
-/

namespace A061990.P12381751311036622809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192745 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (f1 (n + 1) - f1 n).toNat - A160602 n

end

end A061990.P12381751311036622809

namespace A061990

/-- `A003963(Δ[A192745(n)])-A160602(n)` -/
def P12381751311036622809.Spec : Prop :=
  ∀ n, P12381751311036622809.a n = A061990 n

end A061990

/-!
# A061991: Number of ways to place 5 nonattacking queens on a 5 X n board.

The programs for A061991, the canonical program `A061991.P1696617079389368770` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061991 has offset 0).

The definition of A061991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061991.P1696617079389368770

`ogf((10x^5-20x^6+74x^7-16x^8+16x^9+12x^10+76x^11-64x^12+14x^13+32x^14-22x^15+8x^16)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061991

/-- `ogf((10x^5-20x^6+74x^7-16x^8+16x^9+12x^10+76x^11-64x^12+14x^13+32x^14-22x^15+8x^16)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P1696617079389368770.Spec : Prop :=
  ∀ n, P1696617079389368770.a n = A061991 n

theorem P1696617079389368770.correct : P1696617079389368770.Spec := by
  intro n
  simp only [A061991]

end A061991

/-! ## A061991.P15339567594257962046

`A025437(A150380(n))`
-/

namespace A061991.P15339567594257962046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 (A150380 n).toNat

end

end A061991.P15339567594257962046

namespace A061991

/-- `A025437(A150380(n))` -/
def P15339567594257962046.Spec : Prop :=
  ∀ n, P15339567594257962046.a n = A061991 n

end A061991

/-! ## A061991.P15569216535550842734

`A375512(A148409(n))`
-/

namespace A061991.P15569216535550842734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375512 (A148409 n).toNat

end

end A061991.P15569216535550842734

namespace A061991

/-- `A375512(A148409(n))` -/
def P15569216535550842734.Spec : Prop :=
  ∀ n, P15569216535550842734.a n = A061991 n

end A061991

/-! ## A061991.P17480965506285300113

`2*A399998(A359404(n+1))`
-/

namespace A061991.P17480965506285300113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A399998 (A359404 (n + 1)).toNat

end

end A061991.P17480965506285300113

namespace A061991

/-- `2*A399998(A359404(n+1))` -/
def P17480965506285300113.Spec : Prop :=
  ∀ n, P17480965506285300113.a n = A061991 n

end A061991

/-!
# A061993: Number of ways to place 7 nonattacking queens on a 7 X n board.

The programs for A061993, there is no canonical definition to state claims against.
-/

/-! ## A061993.P8224612283465295940

`lcm(2-n, A218882(2*n+1))`
-/

namespace A061993.P8224612283465295940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 - (n : ℤ)) (A218882 (2 * n + 1))

end

end A061993.P8224612283465295940

/-! ## A061993.P16220616436271975156

`A004526(A122997(n)^4)`
-/

namespace A061993.P16220616436271975156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A122997 n ^ 4).toNat

end

end A061993.P16220616436271975156

/-! ## A061993.P16336787212553256942

`filter[A309715(n), A205808(#)]`
-/

namespace A061993.P16336787212553256942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309715 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A205808 (f1 j).toNat = 1) n)

end

end A061993.P16336787212553256942

/-!
# A061994: Number of ways to place 4 nonattacking queens on an n X n board.

The programs for A061994, there is no canonical definition to state claims against.
-/

/-! ## A061994.P5282214310425647729

`A323671(or(3, A002968(n)))`
-/

namespace A061994.P5282214310425647729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323671 (Int.lor 3 (A002968 n)).toNat

end

end A061994.P5282214310425647729

/-! ## A061994.P8075872791517202935

`A086585(n+4)%A086615(A086591(n))`
-/

namespace A061994.P8075872791517202935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086585 (n + 4)) (A086615 (A086591 n).toNat)

end

end A061994.P8075872791517202935

/-!
# A061995: Number of ways to place 2 nonattacking kings on an n X n board.

The programs for A061995, the canonical program `A061995.P13266578000142429895` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061995 has offset 0).

The definition of A061995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061995.P11514106350399753615

`ogf((16x^3-2x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A061995.P11514106350399753615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 16, -2, -2] [1, -5, 10, -10, 5, -1] n

end

end A061995.P11514106350399753615

namespace A061995

/-- `ogf((16x^3-2x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P11514106350399753615.Spec : Prop :=
  ∀ n, P11514106350399753615.a n = A061995 n

/-- Found by the tactic `generating_function`. -/
theorem P11514106350399753615.correct : P11514106350399753615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061995, Nat.add_sub_cancel, A061995.P11514106350399753615.a, A061995.P13266578000142429895.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A061995

/-! ## A061995.P13266578000142429895

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=16, a(4)=78, a(5)=228`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061995

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P13266578000142429895.Spec : Prop :=
  ∀ n, P13266578000142429895.a n = A061995 n

theorem P13266578000142429895.correct : P13266578000142429895.Spec := by
  intro n
  simp only [A061995]

end A061995

/-! ## A061995.P9987236710943879391

`∑[(C(Δ[n²], 2)-5)*floor(n-atan(n))]`
-/

namespace A061995.P9987236710943879391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2 : ℤ) - 5) * ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061995.P9987236710943879391

namespace A061995

/-- `∑[(C(Δ[n²], 2)-5)*floor(n-atan(n))]` -/
def P9987236710943879391.Spec : Prop :=
  ∀ n, P9987236710943879391.a n = A061995 n

end A061995

/-! ## A061995.P10141765558402801425

`(n-1)*(∑[n-char[2]]+n)*(n-2)`
-/

namespace A061995.P10141765558402801425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)) * ((n : ℤ) - 2))

end

end A061995.P10141765558402801425

namespace A061995

/-- `(n-1)*(∑[n-char[2]]+n)*(n-2)` -/
def P10141765558402801425.Spec : Prop :=
  ∀ n, P10141765558402801425.a n = A061995 n

end A061995

/-! ## A061995.P6743158439963980840

`A035286(floor(1/(n+1)+n))/2`
-/

namespace A061995.P6743158439963980840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035286 ⌊1 / (n + 1 : ℚ) + (n : ℚ)⌋.toNat : ℚ) / 2

end

end A061995.P6743158439963980840

namespace A061995

/-- `A035286(floor(1/(n+1)+n))/2` -/
def P6743158439963980840.Spec : Prop :=
  ∀ n, P6743158439963980840.a n = (A061995 n : ℚ)

end A061995

/-! ## A061995.P13900142401946168079

`C(n², 2)-(n-1)*A130824(n)`
-/

namespace A061995.P13900142401946168079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 : ℤ) - ((n : ℤ) - 1) * A130824 n

end

end A061995.P13900142401946168079

namespace A061995

/-- `C(n², 2)-(n-1)*A130824(n)` -/
def P13900142401946168079.Spec : Prop :=
  ∀ n, P13900142401946168079.a n = A061995 n

end A061995

/-! ## A061995.P11498753016244942670

`∑[A100040(n)*A289207(n)]`
-/

namespace A061995.P11498753016244942670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100040 n * A289207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061995.P11498753016244942670

namespace A061995

/-- `∑[A100040(n)*A289207(n)]` -/
def P11498753016244942670.Spec : Prop :=
  ∀ n, P11498753016244942670.a n = A061995 n

end A061995

/-! ## A061995.P9595916129452137328

`∑[A049615(A161680(n))*A100040(n)]`
-/

namespace A061995.P9595916129452137328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049615 (A161680 n).toNat * A100040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061995.P9595916129452137328

namespace A061995

/-- `∑[A049615(A161680(n))*A100040(n)]` -/
def P9595916129452137328.Spec : Prop :=
  ∀ n, P9595916129452137328.a n = A061995 n

end A061995

/-! ## A061995.P6092662531597901281

`∑[A049615(A000124(n))*A100040(n)]`
-/

namespace A061995.P6092662531597901281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049615 (A000124 n).toNat * A100040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061995.P6092662531597901281

namespace A061995

/-- `∑[A049615(A000124(n))*A100040(n)]` -/
def P6092662531597901281.Spec : Prop :=
  ∀ n, P6092662531597901281.a n = A061995 n

end A061995

/-!
# A061996: Number of ways to place 3 nonattacking kings on an n X n board.

The programs for A061996, the canonical program `A061996.P2309633110927935798` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061996 has offset 0).

The definition of A061996 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061996.P2309633110927935798

`ogf((8x^3+84x^4+152x^5-168x^6+44x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061996

/-- `ogf((8x^3+84x^4+152x^5-168x^6+44x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P2309633110927935798.Spec : Prop :=
  ∀ n, P2309633110927935798.a n = A061996 n

theorem P2309633110927935798.correct : P2309633110927935798.Spec := by
  intro n
  simp only [A061996]

end A061996

/-! ## A061996.P11006230883667503035

`A079693(A299263((1-n)²))`
-/

namespace A061996.P11006230883667503035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079693 (A299263 ((1 - (n : ℤ)) ^ 2).toNat).toNat

end

end A061996.P11006230883667503035

namespace A061996

/-- `A079693(A299263((1-n)²))` -/
def P11006230883667503035.Spec : Prop :=
  ∀ n, P11006230883667503035.a n = A061996 n

end A061996

/-!
# A061997: Number of ways to place 4 nonattacking kings on an n X n board.

The programs for A061997, there is no canonical definition to state claims against.
-/

/-! ## A061997.P9459363900732922202

`A304067(A019460(n)-ceil(n*(2-sqrt(2))))`
-/

namespace A061997.P9459363900732922202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304067 (A019460 n - ⌈(n : ℝ) * (2 - Real.sqrt (2 : ℝ))⌉).toNat

end

end A061997.P9459363900732922202

/-!
# A061999: a(n) = 2*a(n-1)^2 - 2*a(n-2)^2 with a(0) = 0, a(1) = 1.

The programs for A061999, the canonical program `A061999.P12022725604321145663` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061999 has offset 0).

The definition of A061999 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)²-2*a(n-2)²` (program `A061999.P12022725604321145663`, by `A061999.P12022725604321145663.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061999.P4203617752197049067

`2*(a(n-1)²-a(n-2)²)` with `a(0)=0, a(1)=1`
-/

namespace A061999.P4203617752197049067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * (a (n - 1) ^ 2 - a (n - 2) ^ 2)

end

end A061999.P4203617752197049067

namespace A061999

/-- `2*(a(n-1)²-a(n-2)²)` -/
def P4203617752197049067.Spec : Prop :=
  ∀ n, P4203617752197049067.a n = A061999 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4203617752197049067.correct : P4203617752197049067.Spec := by
  intro n
  simp only [A061999, Nat.add_sub_cancel, A061999.P4203617752197049067.a, A061999.P12022725604321145663.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A061999

/-! ## A061999.P12022725604321145663

`2*a(n-1)²-2*a(n-2)²` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061999

/-- `2*a(n-1)²-2*a(n-2)²` -/
def P12022725604321145663.Spec : Prop :=
  ∀ n, P12022725604321145663.a n = A061999 n

theorem P12022725604321145663.correct : P12022725604321145663.Spec := by
  intro n
  simp only [A061999]

end A061999

/-! ## A061999.P3583076272695103876

`A062000(n)/2`
-/

namespace A061999.P3583076272695103876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062000 n : ℚ) / 2

end

end A061999.P3583076272695103876

namespace A061999

/-- `A062000(n)/2` -/
def P3583076272695103876.Spec : Prop :=
  ∀ n, P3583076272695103876.a n = (A061999 n : ℚ)

end A061999

/-! ## A061999.P12327261551753821011

`2*(a(n-1)+a(n-2))*(a(n-1)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A061999.P12327261551753821011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * ((a (n - 1) + a (n - 2)) * (a (n - 1) - a (n - 2)))

end

end A061999.P12327261551753821011

namespace A061999

/-- `2*(a(n-1)+a(n-2))*(a(n-1)-a(n-2))` -/
def P12327261551753821011.Spec : Prop :=
  ∀ n, P12327261551753821011.a n = A061999 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12327261551753821011.correct : P12327261551753821011.Spec := by
  intro n
  simp only [A061999, Nat.add_sub_cancel, A061999.P12327261551753821011.a, A061999.P12022725604321145663.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A061999

/-! ## A061999.P13643246076533556755

`2*(a(n-1)*a(n-1)-a(n-2)*a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A061999.P13643246076533556755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * (a (n - 1) * a (n - 1) - a (n - 2) * a (n - 2))

end

end A061999.P13643246076533556755

namespace A061999

/-- `2*(a(n-1)*a(n-1)-a(n-2)*a(n-2))` -/
def P13643246076533556755.Spec : Prop :=
  ∀ n, P13643246076533556755.a n = A061999 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13643246076533556755.correct : P13643246076533556755.Spec := by
  intro n
  simp only [A061999, Nat.add_sub_cancel, A061999.P13643246076533556755.a, A061999.P12022725604321145663.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A061999

