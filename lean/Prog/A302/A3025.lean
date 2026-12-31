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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Seq.Opaque.C024
import Tactics.Generated.bitwise_constants
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A302500: Lexicographically first sequence of distinct terms such that any set of five successive digits can be reordered as {d, d+1, d+2, d+3, d+4}, d being the smallest of the five digits.

The programs for A302500, there is no canonical definition to state claims against.
-/

/-! ## A302500.P9541271277714003976

`lt[n-6, A123317(n+5)+1]`
-/

namespace A302500.P9541271277714003976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123317 (n + 5) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302500.P9541271277714003976

/-! ## A302500.P16485936809141512896

`eq[A060268(n+2), A119999(n)]`
-/

namespace A302500.P16485936809141512896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060268 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119999 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302500.P16485936809141512896

/-! ## A302500.P18435178351626343336

`∩[A343403(n+1), A061729(n)]`
-/

namespace A302500.P18435178351626343336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061729 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302500.P18435178351626343336

/-! ## A302500.P2011581800715521984

`eq[A133569(n+1), A133569(A179052(n))]`
-/

namespace A302500.P2011581800715521984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133569 (A179052 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302500.P2011581800715521984

/-! ## A302500.P165132329753056203

`lt[A070565(n), A052126(A034448(n+1)+1)]`
-/

namespace A302500.P165132329753056203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070565 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A034448 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302500.P165132329753056203

/-!
# A302501: Lexicographically first sequence of distinct terms such that any set of six successive digits can be reordered as {d, d+1, d+2, d+3, d+4, d+5}, d being the smallest of the six digits.

The programs for A302501, there is no canonical definition to state claims against.
-/

/-! ## A302501.P7422459759864276081

`eq[A273882(n+1), A338830(n)]`
-/

namespace A302501.P7422459759864276081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338830 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302501.P7422459759864276081

/-! ## A302501.P4713315157172207203

`record[A014212(A000607(n+2))*n]`
-/

namespace A302501.P4713315157172207203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014212 (A000607 (n + 2)).toNat * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302501.P4713315157172207203

/-! ## A302501.P6792858001883077516

`eq[A070565(n), A133048(A070565(n))]`
-/

namespace A302501.P6792858001883077516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070565 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133048 (A070565 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302501.P6792858001883077516

/-! ## A302501.P16218686598507049575

`eq[A238958(n), A238958(A007953(n))]`
-/

namespace A302501.P16218686598507049575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238958 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238958 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302501.P16218686598507049575

/-! ## A302501.P6700179055208507348

`lt[A065648(n), A063725(A264732(n+1))]`
-/

namespace A302501.P6700179055208507348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065648 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (A264732 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302501.P6700179055208507348

/-!
# A302502: Lexicographically first sequence of distinct terms such that any set of seven successive digits can be reordered as {d, d+1, d+2, d+3, d+4, d+5, d+6}, d being the smallest of the seven digits.

The programs for A302502, there is no canonical definition to state claims against.
-/

/-! ## A302502.P6892679365675876403

`filter[A302504(n+1), A267959(#)]`
-/

namespace A302502.P6892679365675876403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267959 (f1 j).toNat = 1) n)

end

end A302502.P6892679365675876403

/-! ## A302502.P12771905700080989896

`filter[A302504(n+1), A385395(#)]`
-/

namespace A302502.P12771905700080989896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A385395 (f1 j).toNat = 1) n)

end

end A302502.P12771905700080989896

/-! ## A302502.P11006662454682654047

`∩[A249443(n+1), A061729(n)]`
-/

namespace A302502.P11006662454682654047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061729 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302502.P11006662454682654047

/-! ## A302502.P12457591132262206833

`A331162(A173551(n+1))`
-/

namespace A302502.P12457591132262206833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331162 (A173551 (n + 1)).toNat

end

end A302502.P12457591132262206833

/-! ## A302502.P11076855876788751505

`eq[A257294(n), A402298(n)]`
-/

namespace A302502.P11076855876788751505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257294 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302502.P11076855876788751505

/-!
# A302503: Lexicographically first sequence of distinct terms such that any set of eight successive digits can be reordered as {d, d+1, d+2, d+3, d+4, d+5, d+6, d+7}, d being the smallest of the eight digits.

The programs for A302503, there is no canonical definition to state claims against.
-/

/-! ## A302503.P2781208329716188434

`eq[A345672(n), A358647(n)]`
-/

namespace A302503.P2781208329716188434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345672 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358647 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302503.P2781208329716188434

/-! ## A302503.P2127890919499795712

`∩[A267215(n+1), A095204(n)]`
-/

namespace A302503.P2127890919499795712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095204 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302503.P2127890919499795712

/-! ## A302503.P11848830120746122905

`lt[A120126(n)², A050813(n+1)]`
-/

namespace A302503.P11848830120746122905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120126 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050813 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302503.P11848830120746122905

/-! ## A302503.P7495011221738462888

`eq[A118765(A118764(n)), A348179(n)]`
-/

namespace A302503.P7495011221738462888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118765 (A118764 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348179 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302503.P7495011221738462888

/-! ## A302503.P18094943154607451869

`A095204(A106000(n))`
-/

namespace A302503.P18094943154607451869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095204 (A106000 n).toNat

end

end A302503.P18094943154607451869

/-!
# A302504: Lexicographically first sequence of distinct terms such that any set of nine successive digits can be reordered as {d, d+1, d+2, d+3, d+4, d+5, d+6, d+7, d+8}, d being the smallest of the nine digits.

The programs for A302504, there is no canonical definition to state claims against.
-/

/-! ## A302504.P9270169979881432993

`record[A309590(A007954(n))]`
-/

namespace A302504.P9270169979881432993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309590 (A007954 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302504.P9270169979881432993

/-! ## A302504.P9786512671347192764

`eq[A333921(n), A358647(n)]`
-/

namespace A302504.P9786512671347192764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333921 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358647 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302504.P9786512671347192764

/-! ## A302504.P13124299969579692787

`record[A309590(A030141(n+1))]`
-/

namespace A302504.P13124299969579692787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309590 (A030141 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302504.P13124299969579692787

/-! ## A302504.P3262122768773344347

`eq[A307651(n), A357912(n+1)]`
-/

namespace A302504.P3262122768773344347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307651 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357912 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A302504.P3262122768773344347

/-! ## A302504.P4773105561807848453

`∩[A009993(n+1), A061729(n)]`
-/

namespace A302504.P4773105561807848453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061729 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302504.P4773105561807848453

/-!
# A302505: Numbers whose prime indices are squarefree and have disjoint prime indices.

The programs for A302505, the canonical program `A302505.P9712776648172350976` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302505 has offset 1).

The definition of A302505 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302505.P9712776648172350976

`eq[0, A056674(A003963(n+1))]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A302505

/-- `eq[0, A056674(A003963(n+1))]+1` -/
def P9712776648172350976.Spec : Prop :=
  ∀ n, (P9712776648172350976.a n : ℤ) = A302505 (n + 1)

theorem P9712776648172350976.correct : P9712776648172350976.Spec := by
  intro n
  simp only [A302505, Nat.add_sub_cancel]

end A302505

/-! ## A302505.P6763205395087566376

`eq[1, A003557(A003963(1+n))]+1`
-/

namespace A302505.P6763205395087566376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A003963 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302505.P6763205395087566376

namespace A302505

/-- `eq[1, A003557(A003963(1+n))]+1` -/
def P6763205395087566376.Spec : Prop :=
  ∀ n, (P6763205395087566376.a n : ℤ) = A302505 (n + 1)

end A302505

/-! ## A302505.P2462739217150420920

`eq[A302242(n+1), A303975(n+1)]+1`
-/

namespace A302505.P2462739217150420920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303975 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302505.P2462739217150420920

namespace A302505

/-- `eq[A302242(n+1), A303975(n+1)]+1` -/
def P2462739217150420920.Spec : Prop :=
  ∀ n, (P2462739217150420920.a n : ℤ) = A302505 (n + 1)

end A302505

/-! ## A302505.P2325366946897639403

`record[A000027(n+1)-A105570(A003963(n+1))]`
-/

namespace A302505.P2325366946897639403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A105570 (A003963 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302505.P2325366946897639403

namespace A302505

/-- `record[A000027(n+1)-A105570(A003963(n+1))]` -/
def P2325366946897639403.Spec : Prop :=
  ∀ n, P2325366946897639403.a n = A302505 (n + 1)

end A302505

/-! ## A302505.P11363636119945981270

`eq[A001221(A003963(n+1)), A302242(n+1)]+1`
-/

namespace A302505.P11363636119945981270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A003963 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302505.P11363636119945981270

namespace A302505

/-- `eq[A001221(A003963(n+1)), A302242(n+1)]+1` -/
def P11363636119945981270.Spec : Prop :=
  ∀ n, (P11363636119945981270.a n : ℤ) = A302505 (n + 1)

end A302505

/-! ## A302505.P2149958584845703817

`eq[1, A000188(A003963(2*(n+1)))]+1`
-/

namespace A302505.P2149958584845703817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A003963 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302505.P2149958584845703817

namespace A302505

/-- `eq[1, A000188(A003963(2*(n+1)))]+1` -/
def P2149958584845703817.Spec : Prop :=
  ∀ n, (P2149958584845703817.a n : ℤ) = A302505 (n + 1)

end A302505

/-!
# A302506: Number of total dominating sets in the n-pan graph.

The programs for A302506, the canonical program `A302506.P6891621149059834059` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302506 has offset 1).

The definition of A302506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302506.P6891621149059834059

`ogf((2+x+4x^2+3x^3)/(1-x-x^3-x^4))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302506

/-- `ogf((2+x+4x^2+3x^3)/(1-x-x^3-x^4))` -/
def P6891621149059834059.Spec : Prop :=
  ∀ n, P6891621149059834059.a n = A302506 (n + 1)

theorem P6891621149059834059.correct : P6891621149059834059.Spec := by
  intro n
  simp only [A302506, Nat.add_sub_cancel]

end A302506

/-! ## A302506.P1418007294241201659

`a(n-1)-xor(2, n)+a(n-2)+n` with `a(0)=2, a(1)=3`
-/

namespace A302506.P1418007294241201659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - (Nat.xor 2 n : ℤ) + (a (n - 2) + (n : ℤ))

end

end A302506.P1418007294241201659

namespace A302506

/-- `a(n-1)-xor(2, n)+a(n-2)+n` -/
def P1418007294241201659.Spec : Prop :=
  ∀ n, P1418007294241201659.a n = A302506 (n + 1)

end A302506

/-! ## A302506.P6061866163140497751

`a(n-1)-(xor(2, n)-a(n-2)-n)` with `a(0)=2, a(1)=3`
-/

namespace A302506.P6061866163140497751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - ((Nat.xor 2 n : ℤ) - a (n - 2) - (n : ℤ))

end

end A302506.P6061866163140497751

namespace A302506

/-- `a(n-1)-(xor(2, n)-a(n-2)-n)` -/
def P6061866163140497751.Spec : Prop :=
  ∀ n, P6061866163140497751.a n = A302506 (n + 1)

end A302506

/-! ## A302506.P15588529964333933621

`2*(and(2, n)-1)+a(n-1)+a(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A302506.P15588529964333933621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  2 * ((Nat.land 2 n : ℤ) - 1) + (a (n - 1) + a (n - 2))

end

end A302506.P15588529964333933621

namespace A302506

/-- `2*(and(2, n)-1)+a(n-1)+a(n-2)` -/
def P15588529964333933621.Spec : Prop :=
  ∀ n, P15588529964333933621.a n = A302506 (n + 1)

end A302506

/-! ## A302506.P9349621127017308492

`a(n-1)-(2*(1-and(2, n))-a(n-2))` with `a(0)=2, a(1)=3`
-/

namespace A302506.P9349621127017308492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - (2 * (1 - (Nat.land 2 n : ℤ)) - a (n - 2))

end

end A302506.P9349621127017308492

namespace A302506

/-- `a(n-1)-(2*(1-and(2, n))-a(n-2))` -/
def P9349621127017308492.Spec : Prop :=
  ∀ n, P9349621127017308492.a n = A302506 (n + 1)

end A302506

/-! ## A302506.P12282117950622371912

`A111574(n)+A000285(n)`
-/

namespace A302506.P12282117950622371912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111574 n + A000285 n

end

end A302506.P12282117950622371912

namespace A302506

/-- `A111574(n)+A000285(n)` -/
def P12282117950622371912.Spec : Prop :=
  ∀ n, P12282117950622371912.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12282117950622371912.correct : P12282117950622371912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P12282117950622371912.a, A302506.P6891621149059834059.a] [A000285, A000285.P4375140302630972773.a, A111574, A111574.P2906463081187386783.a]

end A302506

/-! ## A302506.P7667358196521980156

`A295684(n+2)+A295674(n)`
-/

namespace A302506.P7667358196521980156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295684 (n + 2) + A295674 n

end

end A302506.P7667358196521980156

namespace A302506

/-- `A295684(n+2)+A295674(n)` -/
def P7667358196521980156.Spec : Prop :=
  ∀ n, P7667358196521980156.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7667358196521980156.correct : P7667358196521980156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P7667358196521980156.a, A302506.P6891621149059834059.a] [A295674, A295674.P17045650962625968213.a, A295684, A295684.P11596021738330589088.a]

end A302506

/-! ## A302506.P14059862027565664395

`A074677(n+3)+A074662(n+1)`
-/

namespace A302506.P14059862027565664395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074677 (n + 3) + A074662 (n + 1)

end

end A302506.P14059862027565664395

namespace A302506

/-- `A074677(n+3)+A074662(n+1)` -/
def P14059862027565664395.Spec : Prop :=
  ∀ n, P14059862027565664395.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14059862027565664395.correct : P14059862027565664395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P14059862027565664395.a, A302506.P6891621149059834059.a] [A074662, A074662.P2985262252299663908.a, A074677, A074677.P3973385360439744347.a]

end A302506

/-! ## A302506.P5345146798002713586

`A295681(n+1)+A362388(n)+A295681(n)`
-/

namespace A302506.P5345146798002713586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295681 (n + 1) + (A362388 n + A295681 n)

end

end A302506.P5345146798002713586

namespace A302506

/-- `A295681(n+1)+A362388(n)+A295681(n)` -/
def P5345146798002713586.Spec : Prop :=
  ∀ n, P5345146798002713586.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5345146798002713586.correct : P5345146798002713586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P5345146798002713586.a, A302506.P6891621149059834059.a] [A295681, A295681.P12058988207523952313.a, A362388, A362388.P1464284249956426775.a]

end A302506

/-! ## A302506.P14445949994246084770

`A000032(n)+A000285(n)-A111569(n+1)`
-/

namespace A302506.P14445949994246084770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A000285 n - A111569 (n + 1))

end

end A302506.P14445949994246084770

namespace A302506

/-- `A000032(n)+A000285(n)-A111569(n+1)` -/
def P14445949994246084770.Spec : Prop :=
  ∀ n, P14445949994246084770.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14445949994246084770.correct : P14445949994246084770.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P14445949994246084770.a, A302506.P6891621149059834059.a] [A000032, A000032.P8352177345629330861.a, A000285, A000285.P4375140302630972773.a, A111569, A111569.P10508374527766698501.a]

end A302506

/-! ## A302506.P10545374687185062952

`3*A000045(n+2)-a(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A302506.P10545374687185062952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  3 * A000045 (n + 2) - a (n - 2)

end

end A302506.P10545374687185062952

namespace A302506

/-- `3*A000045(n+2)-a(n-2)` -/
def P10545374687185062952.Spec : Prop :=
  ∀ n, P10545374687185062952.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10545374687185062952.correct : P10545374687185062952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P10545374687185062952.a, A302506.P6891621149059834059.a] [A000045, A000045.P1633355882836688186.a]

end A302506

/-! ## A302506.P13749388274774656980

`A000285(n+1)-2*A126116(n)`
-/

namespace A302506.P13749388274774656980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 (n + 1) - 2 * A126116 n

end

end A302506.P13749388274774656980

namespace A302506

/-- `A000285(n+1)-2*A126116(n)` -/
def P13749388274774656980.Spec : Prop :=
  ∀ n, P13749388274774656980.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13749388274774656980.correct : P13749388274774656980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P13749388274774656980.a, A302506.P6891621149059834059.a] [A000285, A000285.P4375140302630972773.a, A126116, A126116.P16397020324868769401.a]

end A302506

/-! ## A302506.P3223959427707583082

`A022095(n+1)-(A111569(n+1)+A000032(n))`
-/

namespace A302506.P3223959427707583082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (n + 1) - (A111569 (n + 1) + A000032 n)

end

end A302506.P3223959427707583082

namespace A302506

/-- `A022095(n+1)-(A111569(n+1)+A000032(n))` -/
def P3223959427707583082.Spec : Prop :=
  ∀ n, P3223959427707583082.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3223959427707583082.correct : P3223959427707583082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P3223959427707583082.a, A302506.P6891621149059834059.a] [A000032, A000032.P8352177345629330861.a, A022095, A022095.P17672997871501638119.a, A111569, A111569.P10508374527766698501.a]

end A302506

/-! ## A302506.P7056825289600966783

`Δ[A362388(n+2)]`
-/

namespace A302506.P7056825289600966783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362388 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A302506.P7056825289600966783

namespace A302506

/-- `Δ[A362388(n+2)]` -/
def P7056825289600966783.Spec : Prop :=
  ∀ n, P7056825289600966783.a n = A302506 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7056825289600966783.correct : P7056825289600966783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302506] [A302506.P7056825289600966783.f1, A302506.P7056825289600966783.a, A302506.P6891621149059834059.a] [A362388, A362388.P1464284249956426775.a]

end A302506

/-!
# A302507: a(n) = 4*(3^n-1).

The programs for A302507, the canonical program `A302507.P17660413285331424769` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302507 has offset 0).

The definition of A302507 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(3^n-1)` (program `A302507.P17660413285331424769`, by `A302507.P17660413285331424769.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A302507.P17660413285331424769

`4*(3^n-1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302507

/-- `4*(3^n-1)` -/
def P17660413285331424769.Spec : Prop :=
  ∀ n, P17660413285331424769.a n = A302507 n

theorem P17660413285331424769.correct : P17660413285331424769.Spec := by
  intro n
  simp only [A302507]

end A302507

/-! ## A302507.P13300941808487290426

`ogf(8x/(1-4x+3x^2))`
-/

namespace A302507.P13300941808487290426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8] [1, -4, 3] n

end

end A302507.P13300941808487290426

namespace A302507

/-- `ogf(8x/(1-4x+3x^2))` -/
def P13300941808487290426.Spec : Prop :=
  ∀ n, P13300941808487290426.a n = A302507 n

/-- Found by the tactic `generating_function`. -/
theorem P13300941808487290426.correct : P13300941808487290426.Spec := by
  sequence_tactic Tactics.generating_function [A302507] [A302507.P13300941808487290426.a, A302507.P17660413285331424769.a] [] {numerator := [0, 8], denominator := [1, -4, 3], expansion := "program", features := []}

end A302507

/-! ## A302507.P8365817457886375816

`4*a(n-1)-3*a(n-2)` with `a(0)=0, a(1)=8`
-/

namespace A302507.P8365817457886375816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 8] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2)

end

end A302507.P8365817457886375816

namespace A302507

/-- `4*a(n-1)-3*a(n-2)` -/
def P8365817457886375816.Spec : Prop :=
  ∀ n, P8365817457886375816.a n = A302507 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8365817457886375816.correct : P8365817457886375816.Spec := by
  sequence_tactic Tactics.recursion_induction [A302507] [A302507.P8365817457886375816.a, A302507.P17660413285331424769.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A302507

/-! ## A302507.P18198722942140153715

`lcm(4, 3^n)-4`
-/

namespace A302507.P18198722942140153715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 4 (3 ^ n) : ℤ) - 4

end

end A302507.P18198722942140153715

namespace A302507

/-- `lcm(4, 3^n)-4` -/
def P18198722942140153715.Spec : Prop :=
  ∀ n, P18198722942140153715.a n = A302507 n

end A302507

/-! ## A302507.P1643479278632686961

`xor(4, 4*3^n)`
-/

namespace A302507.P1643479278632686961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (4 * 3 ^ n)

end

end A302507.P1643479278632686961

namespace A302507

/-- `xor(4, 4*3^n)` -/
def P1643479278632686961.Spec : Prop :=
  ∀ n, (P1643479278632686961.a n : ℤ) = A302507 n

end A302507

/-! ## A302507.P227522771007855391

`and(4*3^n, -5)`
-/

namespace A302507.P227522771007855391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (4 * 3 ^ n : ℤ) (-5)

end

end A302507.P227522771007855391

namespace A302507

/-- `and(4*3^n, -5)` -/
def P227522771007855391.Spec : Prop :=
  ∀ n, P227522771007855391.a n = A302507 n

end A302507

/-! ## A302507.P14679014106052212387

`3*a(n-1)+8` with `a(0)=0`
-/

namespace A302507.P14679014106052212387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) + 8

end

end A302507.P14679014106052212387

namespace A302507

/-- `3*a(n-1)+8` -/
def P14679014106052212387.Spec : Prop :=
  ∀ n, (P14679014106052212387.a n : ℤ) = A302507 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14679014106052212387.correct : P14679014106052212387.Spec := by
  sequence_tactic Tactics.recursion_induction [A302507] [A302507.P14679014106052212387.a, A302507.P17660413285331424769.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A302507

/-! ## A302507.P11187656349156877593

`∑[3*a(n-1)]` with `a(0)=0, a(1)=8`
-/

namespace A302507.P11187656349156877593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302507.P11187656349156877593

namespace A302507

/-- `∑[3*a(n-1)]` -/
def P11187656349156877593.Spec : Prop :=
  ∀ n, (P11187656349156877593.a n : ℤ) = A302507 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11187656349156877593.correct : P11187656349156877593.Spec := by
  sequence_tactic Tactics.keepers_merged [A302507] [A302507.P11187656349156877593.f1, A302507.P11187656349156877593.a, A302507.P17660413285331424769.a] []

end A302507

/-! ## A302507.P1381592834887895092

`11-3*(1-a(n-1))` with `a(0)=0`
-/

namespace A302507.P1381592834887895092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  11 - 3 * (1 - a (n - 1))

end

end A302507.P1381592834887895092

namespace A302507

/-- `11-3*(1-a(n-1))` -/
def P1381592834887895092.Spec : Prop :=
  ∀ n, P1381592834887895092.a n = A302507 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1381592834887895092.correct : P1381592834887895092.Spec := by
  sequence_tactic Tactics.recursion_induction [A302507] [A302507.P1381592834887895092.a, A302507.P17660413285331424769.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A302507

/-! ## A302507.P4014839760195039972

`a(n-1)+a(n-1)+a(n-1)+8` with `a(0)=0`
-/

namespace A302507.P4014839760195039972
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 8))

end

end A302507.P4014839760195039972

namespace A302507

/-- `a(n-1)+a(n-1)+a(n-1)+8` -/
def P4014839760195039972.Spec : Prop :=
  ∀ n, (P4014839760195039972.a n : ℤ) = A302507 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4014839760195039972.correct : P4014839760195039972.Spec := by
  sequence_tactic Tactics.recursion_induction [A302507] [A302507.P4014839760195039972.a, A302507.P17660413285331424769.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A302507

/-! ## A302507.P14699112534242549900

`A036543(n)-1`
-/

namespace A302507.P14699112534242549900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036543 n - 1

end

end A302507.P14699112534242549900

namespace A302507

/-- `A036543(n)-1` -/
def P14699112534242549900.Spec : Prop :=
  ∀ n, P14699112534242549900.a n = A302507 n

/-- Found by the tactic `unfold_references`. -/
theorem P14699112534242549900.correct : P14699112534242549900.Spec := by
  sequence_tactic Tactics.unfold_references [A302507] [A302507.P14699112534242549900.a, A302507.P17660413285331424769.a] [A036543, A036543.P5163786072325499439.a] {features := []}

end A302507

/-! ## A302507.P9033601948919417807

`A171498(n)-3`
-/

namespace A302507.P9033601948919417807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171498 n - 3

end

end A302507.P9033601948919417807

namespace A302507

/-- `A171498(n)-3` -/
def P9033601948919417807.Spec : Prop :=
  ∀ n, P9033601948919417807.a n = A302507 n

/-- Found by the tactic `unfold_references`. -/
theorem P9033601948919417807.correct : P9033601948919417807.Spec := by
  sequence_tactic Tactics.unfold_references [A302507] [A302507.P9033601948919417807.a, A302507.P17660413285331424769.a] [A171498, A171498.P16617065330167147573.a] {features := []}

end A302507

/-! ## A302507.P2494373319102486035

`A199108(n)-5`
-/

namespace A302507.P2494373319102486035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199108 n - 5

end

end A302507.P2494373319102486035

namespace A302507

/-- `A199108(n)-5` -/
def P2494373319102486035.Spec : Prop :=
  ∀ n, P2494373319102486035.a n = A302507 n

/-- Found by the tactic `unfold_references`. -/
theorem P2494373319102486035.correct : P2494373319102486035.Spec := by
  sequence_tactic Tactics.unfold_references [A302507] [A302507.P2494373319102486035.a, A302507.P17660413285331424769.a] [A199108, A199108.P18019774811813591843.a] {features := []}

end A302507

/-! ## A302507.P12869322674424510432

`∑[A083583(n)]-1`
-/

namespace A302507.P12869322674424510432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A302507.P12869322674424510432

namespace A302507

/-- `∑[A083583(n)]-1` -/
def P12869322674424510432.Spec : Prop :=
  ∀ n, P12869322674424510432.a n = A302507 n

end A302507

/-! ## A302507.P6125766750490113000

`A003946(n+1)-4`
-/

namespace A302507.P6125766750490113000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 (n + 1) - 4

end

end A302507.P6125766750490113000

namespace A302507

/-- `A003946(n+1)-4` -/
def P6125766750490113000.Spec : Prop :=
  ∀ n, P6125766750490113000.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6125766750490113000.correct : P6125766750490113000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P6125766750490113000.a, A302507.P17660413285331424769.a] [A003946, A003946.P16906267465822723131.a]

end A302507

/-! ## A302507.P4706501511910461675

`A220944(2*n)-1`
-/

namespace A302507.P4706501511910461675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220944 (2 * n) - 1

end

end A302507.P4706501511910461675

namespace A302507

/-- `A220944(2*n)-1` -/
def P4706501511910461675.Spec : Prop :=
  ∀ n, P4706501511910461675.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4706501511910461675.correct : P4706501511910461675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P4706501511910461675.a, A302507.P17660413285331424769.a] [A220944, A220944.P9188669809391013596.a]

end A302507

/-! ## A302507.P13778193998320720167

`A052156(n+2)-4`
-/

namespace A302507.P13778193998320720167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 (n + 2) - 4

end

end A302507.P13778193998320720167

namespace A302507

/-- `A052156(n+2)-4` -/
def P13778193998320720167.Spec : Prop :=
  ∀ n, P13778193998320720167.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13778193998320720167.correct : P13778193998320720167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P13778193998320720167.a, A302507.P17660413285331424769.a] [A052156, A052156.P6548149786995819042.a]

end A302507

/-! ## A302507.P5822639698892631973

`A025579(n+3)-4`
-/

namespace A302507.P5822639698892631973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025579 (n + 3) - 4

end

end A302507.P5822639698892631973

namespace A302507

/-- `A025579(n+3)-4` -/
def P5822639698892631973.Spec : Prop :=
  ∀ n, P5822639698892631973.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5822639698892631973.correct : P5822639698892631973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P5822639698892631973.a, A302507.P17660413285331424769.a] [A025579, A025579.P2385008044274395620.a]

end A302507

/-! ## A302507.P10363242141210122218

`A326339(n+3)-4`
-/

namespace A302507.P10363242141210122218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326339 (n + 3) - 4

end

end A302507.P10363242141210122218

namespace A302507

/-- `A326339(n+3)-4` -/
def P10363242141210122218.Spec : Prop :=
  ∀ n, P10363242141210122218.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10363242141210122218.correct : P10363242141210122218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P10363242141210122218.a, A302507.P17660413285331424769.a] [A326339, A326339.P1185651992630632068.a]

end A302507

/-! ## A302507.P8504133600467282666

`A079003(n+2)-6`
-/

namespace A302507.P8504133600467282666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079003 (n + 2) - 6

end

end A302507.P8504133600467282666

namespace A302507

/-- `A079003(n+2)-6` -/
def P8504133600467282666.Spec : Prop :=
  ∀ n, P8504133600467282666.a n = A302507 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8504133600467282666.correct : P8504133600467282666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302507] [A302507.P8504133600467282666.a, A302507.P17660413285331424769.a] [A079003, A079003.P3973055864373135510.a]

end A302507

/-!
# A302508: Total domination number of the n X n X n grid graph.

The programs for A302508, there is no canonical definition to state claims against.
-/

/-! ## A302508.P9607647803348359064

`∑[∑[a(n-4)+n]]` with `a(0)=4, a(1)=0, a(2)=4, a(3)=5`
-/

namespace A302508.P9607647803348359064
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [4, 0, 4, 5] fun n f2 =>
  f2 (n - 4) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302508.P9607647803348359064

/-! ## A302508.P3670518888779096078

`∑[A311835(∑[∑{e}[n, #]]+1)]`
-/

namespace A302508.P3670518888779096078
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311835 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302508.P3670518888779096078

/-! ## A302508.P16635601160841704188

`record[A330914(n+1)+2]-n`
-/

namespace A302508.P16635601160841704188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330914 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A302508.P16635601160841704188

/-!
# A302509: Number of n X n 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302509, there is no canonical definition to state claims against.
-/

/-! ## A302509.P14407907966281920771

`A302515(∑[4*n]+1)`
-/

namespace A302509.P14407907966281920771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A302509.P14407907966281920771

/-! ## A302509.P14447565943718335590

`record[A003982(n)*A302515(n+1)]`
-/

namespace A302509.P14447565943718335590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A302515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302509.P14447565943718335590

/-! ## A302509.P14624190971604999622

`record[and(A185917(n+1), A302515(n+1))]`
-/

namespace A302509.P14624190971604999622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A185917 (n + 1)) (A302515 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302509.P14624190971604999622

/-!
# A302510: Number of n X 3 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302510, the canonical program `A302510.P17496917303344681663` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302510 has offset 1).

The definition of A302510 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 711 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302510.P17496917303344681663

`a(n-1)+a(n-4)` with `a(0)=3, a(1)=3, a(2)=11, a(3)=9, a(4)=14, a(5)=21, a(6)=28`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302510

/-- `a(n-1)+a(n-4)` -/
def P17496917303344681663.Spec : Prop :=
  ∀ n, (P17496917303344681663.a n : ℤ) = A302510 (n + 1)

theorem P17496917303344681663.correct : P17496917303344681663.Spec := by
  intro n
  simp only [A302510, Nat.add_sub_cancel]

end A302510

/-! ## A302510.P14400650734404455029

`A302515(∑[n+3]+1)`
-/

namespace A302510.P14400650734404455029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A302510.P14400650734404455029

namespace A302510

/-- `A302515(∑[n+3]+1)` -/
def P14400650734404455029.Spec : Prop :=
  ∀ n, P14400650734404455029.a n = A302510 (n + 1)

end A302510

/-!
# A302511: Number of nX4 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302511, there is no canonical definition to state claims against.
-/

/-! ## A302511.P4424569199184028857

`A302515(A141214(n+1))`
-/

namespace A302511.P4424569199184028857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A141214 (n + 1)).toNat

end

end A302511.P4424569199184028857

/-!
# A302512: Number of nX5 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302512, there is no canonical definition to state claims against.
-/

/-! ## A302512.P13331905119621013886

`A302515(A046691(n+3))`
-/

namespace A302512.P13331905119621013886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A046691 (n + 3)).toNat

end

end A302512.P13331905119621013886

/-!
# A302513: Number of nX6 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302513, there is no canonical definition to state claims against.
-/

/-! ## A302513.P5218344623671077040

`A302515(A052905(n+3))`
-/

namespace A302513.P5218344623671077040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A052905 (n + 3)).toNat

end

end A302513.P5218344623671077040

/-!
# A302514: Number of nX7 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302514, there is no canonical definition to state claims against.
-/

/-! ## A302514.P4769038954573783850

`A302515(A055999(n+4))`
-/

namespace A302514.P4769038954573783850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A055999 (n + 4)).toNat

end

end A302514.P4769038954573783850

/-!
# A302515: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302515, there is no canonical definition to state claims against.
-/

/-! ## A302515.P12772478195300182774

`A303314(n+1)-A186034(A022167(n))`
-/

namespace A302515.P12772478195300182774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303314 (n + 1) - A186034 (A022167 n).toNat

end

end A302515.P12772478195300182774

/-! ## A302515.P6840829914605556276

`A303314(n+1)-A037912(A174527(n))`
-/

namespace A302515.P6840829914605556276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303314 (n + 1) - A037912 (A174527 n).toNat

end

end A302515.P6840829914605556276

/-! ## A302515.P6885657568963001199

`A303314(n+1)-A037800(A296548(n))`
-/

namespace A302515.P6885657568963001199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303314 (n + 1) - A037800 (A296548 n).toNat

end

end A302515.P6885657568963001199

/-! ## A302515.P17593281080792761

`A303314(n+1)-A228360(A174116(n))`
-/

namespace A302515.P17593281080792761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303314 (n + 1) - A228360 (A174116 n).toNat

end

end A302515.P17593281080792761

/-!
# A302516: Number of 3 X n 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302516, the canonical program `A302516.P4164995207528696153` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302516 has offset 1).

The definition of A302516 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302516.P4164995207528696153

`a(n-1)+2*a(n-3)+4*a(n-4)` with `a(0)=4, a(1)=4, a(2)=11, a(3)=15, a(4)=21, a(5)=52, a(6)=118`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302516

/-- `a(n-1)+2*a(n-3)+4*a(n-4)` -/
def P4164995207528696153.Spec : Prop :=
  ∀ n, (P4164995207528696153.a n : ℤ) = A302516 (n + 1)

theorem P4164995207528696153.correct : P4164995207528696153.Spec := by
  intro n
  simp only [A302516, Nat.add_sub_cancel]

end A302516

/-! ## A302516.P16928577087424482367

`A302515(∑[n+2]+4)`
-/

namespace A302516.P16928577087424482367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A302516.P16928577087424482367

namespace A302516

/-- `A302515(∑[n+2]+4)` -/
def P16928577087424482367.Spec : Prop :=
  ∀ n, P16928577087424482367.a n = A302516 (n + 1)

end A302516

/-!
# A302517: Number of 4Xn 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302517, there is no canonical definition to state claims against.
-/

/-! ## A302517.P8538583320160571305

`A302515(A141214(n)+7)`
-/

namespace A302517.P8538583320160571305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A141214 n + 7).toNat

end

end A302517.P8538583320160571305

/-!
# A302518: Number of 5Xn 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302518, there is no canonical definition to state claims against.
-/

/-! ## A302518.P5280501441849781624

`A302515(A167499(n+3))`
-/

namespace A302518.P5280501441849781624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A167499 (n + 3)).toNat

end

end A302518.P5280501441849781624

/-!
# A302519: Number of 6Xn 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302519, there is no canonical definition to state claims against.
-/

/-! ## A302519.P282517113717799229

`A302515(A166136(n+4))`
-/

namespace A302519.P282517113717799229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A166136 (n + 4)).toNat

end

end A302519.P282517113717799229

/-!
# A302520: Number of 7Xn 0..1 arrays with every element equal to 0, 1, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302520, there is no canonical definition to state claims against.
-/

/-! ## A302520.P15386555846503498754

`A302515(A167487(n+5))`
-/

namespace A302520.P15386555846503498754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302515 (A167487 (n + 5)).toNat

end

end A302520.P15386555846503498754

/-!
# A302521: Odd numbers whose prime indices are squarefree and have disjoint prime indices. Numbers n such that the n-th multiset multisystem is a set partition.

The programs for A302521, the canonical program `A302521.P15164173255991496698` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302521 has offset 1).

The definition of A302521 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6571 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302521.P17957636337334671848

`∩[2*n+1, A302534(n+1)]`
-/

namespace A302521.P17957636337334671848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P17957636337334671848

namespace A302521

/-- `∩[2*n+1, A302534(n+1)]` -/
def P17957636337334671848.Spec : Prop :=
  ∀ n, (P17957636337334671848.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P15164173255991496698

`filter[A302534(n+1), A035263(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A302521

/-- `filter[A302534(n+1), A035263(#)]` -/
def P15164173255991496698.Spec : Prop :=
  ∀ n, P15164173255991496698.a n = A302521 (n + 1)

theorem P15164173255991496698.correct : P15164173255991496698.Spec := by
  intro n
  simp only [A302521, Nat.add_sub_cancel]

end A302521

/-! ## A302521.P17842281310522881784

`filter[A302534(n+1), A105234(#)]`
-/

namespace A302521.P17842281310522881784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A302521.P17842281310522881784

namespace A302521

/-- `filter[A302534(n+1), A105234(#)]` -/
def P17842281310522881784.Spec : Prop :=
  ∀ n, P17842281310522881784.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P8622050638987275400

`filter[A302534(n+1), A152822(#)]`
-/

namespace A302521.P8622050638987275400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A302521.P8622050638987275400

namespace A302521

/-- `filter[A302534(n+1), A152822(#)]` -/
def P8622050638987275400.Spec : Prop :=
  ∀ n, P8622050638987275400.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P16058464617667359453

`filter[A302534(n+1), A322980(#)]`
-/

namespace A302521.P16058464617667359453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A302521.P16058464617667359453

namespace A302521

/-- `filter[A302534(n+1), A322980(#)]` -/
def P16058464617667359453.Spec : Prop :=
  ∀ n, P16058464617667359453.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P2348448154071868073

`filter[A302534(n+1), A323239(#)]`
-/

namespace A302521.P2348448154071868073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A302521.P2348448154071868073

namespace A302521

/-- `filter[A302534(n+1), A323239(#)]` -/
def P2348448154071868073.Spec : Prop :=
  ∀ n, P2348448154071868073.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P2366881899490884248

`filter[A302534(n+1), A359590(#)]`
-/

namespace A302521.P2366881899490884248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A302521.P2366881899490884248

namespace A302521

/-- `filter[A302534(n+1), A359590(#)]` -/
def P2366881899490884248.Spec : Prop :=
  ∀ n, P2366881899490884248.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P2553770481398458774

`filter[A302534(n+1), A359592(#)]`
-/

namespace A302521.P2553770481398458774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359592 (f1 j).toNat = 1) n)

end

end A302521.P2553770481398458774

namespace A302521

/-- `filter[A302534(n+1), A359592(#)]` -/
def P2553770481398458774.Spec : Prop :=
  ∀ n, P2553770481398458774.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P17222511274957807999

`filter[A302534(n+1), A373157(#)]`
-/

namespace A302521.P17222511274957807999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373157 (f1 j).toNat = 1) n)

end

end A302521.P17222511274957807999

namespace A302521

/-- `filter[A302534(n+1), A373157(#)]` -/
def P17222511274957807999.Spec : Prop :=
  ∀ n, P17222511274957807999.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P15990525485324854511

`filter[A302534(n+1), A379952(#)]`
-/

namespace A302521.P15990525485324854511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A302521.P15990525485324854511

namespace A302521

/-- `filter[A302534(n+1), A379952(#)]` -/
def P15990525485324854511.Spec : Prop :=
  ∀ n, P15990525485324854511.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P4214194502423768380

`record[lcm(2, A302505(n+1))/2]`
-/

namespace A302521.P4214194502423768380
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A302505 (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302521.P4214194502423768380

namespace A302521

/-- `record[lcm(2, A302505(n+1))/2]` -/
def P4214194502423768380.Spec : Prop :=
  ∀ n, P4214194502423768380.a n = (A302521 (n + 1) : ℚ)

end A302521

/-! ## A302521.P2416824770987203085

`filter[A302505(n+1), A323239(#)]`
-/

namespace A302521.P2416824770987203085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A302521.P2416824770987203085

namespace A302521

/-- `filter[A302505(n+1), A323239(#)]` -/
def P2416824770987203085.Spec : Prop :=
  ∀ n, P2416824770987203085.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P2287997686649274216

`∩[A056911(n+1), A302505(n+1)]`
-/

namespace A302521.P2287997686649274216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P2287997686649274216

namespace A302521

/-- `∩[A056911(n+1), A302505(n+1)]` -/
def P2287997686649274216.Spec : Prop :=
  ∀ n, (P2287997686649274216.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P2751059944585516128

`∩[A182318(n+1), A302505(n+1)]`
-/

namespace A302521.P2751059944585516128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P2751059944585516128

namespace A302521

/-- `∩[A182318(n+1), A302505(n+1)]` -/
def P2751059944585516128.Spec : Prop :=
  ∀ n, (P2751059944585516128.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P10463721892219004054

`∩[A162699(n+1), A302505(n+1)]`
-/

namespace A302521.P10463721892219004054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P10463721892219004054

namespace A302521

/-- `∩[A162699(n+1), A302505(n+1)]` -/
def P10463721892219004054.Spec : Prop :=
  ∀ n, (P10463721892219004054.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P125581129837095242

`∩[A004273(n), A302505(n+1)]`
-/

namespace A302521.P125581129837095242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P125581129837095242

namespace A302521

/-- `∩[A004273(n), A302505(n+1)]` -/
def P125581129837095242.Spec : Prop :=
  ∀ n, (P125581129837095242.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P16282331160596574243

`∩[A060747(n), A302505(n+1)]`
-/

namespace A302521.P16282331160596574243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302521.P16282331160596574243

namespace A302521

/-- `∩[A060747(n), A302505(n+1)]` -/
def P16282331160596574243.Spec : Prop :=
  ∀ n, (P16282331160596574243.a n : ℤ) = A302521 (n + 1)

end A302521

/-! ## A302521.P1338223816711848453

`record[A026741(A302505(n+1))]`
-/

namespace A302521.P1338223816711848453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A302505 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302521.P1338223816711848453

namespace A302521

/-- `record[A026741(A302505(n+1))]` -/
def P1338223816711848453.Spec : Prop :=
  ∀ n, P1338223816711848453.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P226749849152950744

`filter[A302505(1+n), A000035(#)]`
-/

namespace A302521.P226749849152950744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A302521.P226749849152950744

namespace A302521

/-- `filter[A302505(1+n), A000035(#)]` -/
def P226749849152950744.Spec : Prop :=
  ∀ n, P226749849152950744.a n = A302521 (n + 1)

end A302521

/-! ## A302521.P14629747366049726961

`filter[A302534(n+1), A000035(#)]`
-/

namespace A302521.P14629747366049726961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A302521.P14629747366049726961

namespace A302521

/-- `filter[A302534(n+1), A000035(#)]` -/
def P14629747366049726961.Spec : Prop :=
  ∀ n, P14629747366049726961.a n = A302521 (n + 1)

end A302521

/-!
# A302522: Number of n X n 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302522, there is no canonical definition to state claims against.
-/

/-! ## A302522.P12631472471403196007

`A302528(∑[4*n]+1)`
-/

namespace A302522.P12631472471403196007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A302522.P12631472471403196007

/-! ## A302522.P7049518029928176980

`record[A302528(A330613(n+1))]`
-/

namespace A302522.P7049518029928176980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302522.P7049518029928176980

/-! ## A302522.P4711491540271600373

`record[A003982(n)*A302528(n+1)]`
-/

namespace A302522.P4711491540271600373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A302528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302522.P4711491540271600373

/-!
# A302523: Number of nX3 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302523, there is no canonical definition to state claims against.
-/

/-! ## A302523.P17747138057892554211

`A302528(∑[n+3]+1)`
-/

namespace A302523.P17747138057892554211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A302523.P17747138057892554211

/-! ## A302523.P10428490150795449433

`record[A302528(A347633(n+2))]`
-/

namespace A302523.P10428490150795449433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A347633 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302523.P10428490150795449433

/-!
# A302524: Number of nX4 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302524, there is no canonical definition to state claims against.
-/

/-! ## A302524.P11966640943683431476

`A302528(∑[n+4]+3)`
-/

namespace A302524.P11966640943683431476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A302524.P11966640943683431476

/-! ## A302524.P818144702828878010

`A303410(∑[n+4]+3)`
-/

namespace A302524.P818144702828878010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303410 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A302524.P818144702828878010

/-! ## A302524.P14808487336770729242

`record[A302528(A027379(abs(1-n)+1))]`
-/

namespace A302524.P14808487336770729242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A027379 (|1 - (n : ℤ)| + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302524.P14808487336770729242

/-!
# A302525: Number of nX5 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302525, there is no canonical definition to state claims against.
-/

/-! ## A302525.P14534630953736516443

`A302528(Δ[A264443(n)])`
-/

namespace A302525.P14534630953736516443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (f1 (n + 1) - f1 n).toNat

end

end A302525.P14534630953736516443

/-!
# A302526: Number of nX6 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302526, there is no canonical definition to state claims against.
-/

/-! ## A302526.P8236958079989262147

`A302528(A052905(n+3))`
-/

namespace A302526.P8236958079989262147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A052905 (n + 3)).toNat

end

end A302526.P8236958079989262147

/-!
# A302527: Number of nX7 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302527, there is no canonical definition to state claims against.
-/

/-! ## A302527.P17350230104873753656

`A302528(A055999(n+4))`
-/

namespace A302527.P17350230104873753656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A055999 (n + 4)).toNat

end

end A302527.P17350230104873753656

/-!
# A302528: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302528, there is no canonical definition to state claims against.
-/

/-! ## A302528.P4614138614992588547

`A303410(n+1)-A046092(A185284(2*n+1))`
-/

namespace A302528.P4614138614992588547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303410 (n + 1) - A046092 (A185284 (2 * n + 1)).toNat

end

end A302528.P4614138614992588547

/-! ## A302528.P3488480261156597779

`A072088(A303410(n+1))`
-/

namespace A302528.P3488480261156597779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A303410 (n + 1)).toNat

end

end A302528.P3488480261156597779

/-! ## A302528.P3521828161450570677

`A303410(A043320(n+1))`
-/

namespace A302528.P3521828161450570677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303410 (A043320 (n + 1)).toNat

end

end A302528.P3521828161450570677

/-! ## A302528.P14660622677158655620

`A303410(A077168(n))`
-/

namespace A302528.P14660622677158655620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303410 (A077168 n).toNat

end

end A302528.P14660622677158655620

/-!
# A302529: Number of 3 X n 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302529, there is no canonical definition to state claims against.
-/

/-! ## A302529.P15959334213133567056

`A302528(∑[n+2]+4)`
-/

namespace A302529.P15959334213133567056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A302529.P15959334213133567056

/-! ## A302529.P16249454907514148039

`A303410(∑[n+2]+4)`
-/

namespace A302529.P16249454907514148039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303410 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A302529.P16249454907514148039

/-!
# A302530: Number of 4Xn 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302530, there is no canonical definition to state claims against.
-/

/-! ## A302530.P271202933450221553

`A302528(∑[n+3]+7)`
-/

namespace A302530.P271202933450221553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A302530.P271202933450221553

/-!
# A302531: Number of 5Xn 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302531, there is no canonical definition to state claims against.
-/

/-! ## A302531.P7681319133349196220

`A302528(C(n+6, 2)-n)`
-/

namespace A302531.P7681319133349196220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (Nat.choose (n + 6) 2 - n)

end

end A302531.P7681319133349196220

/-!
# A302532: Number of 6Xn 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302532, there is no canonical definition to state claims against.
-/

/-! ## A302532.P5222950892238170994

`A302528(A166136(n+4))`
-/

namespace A302532.P5222950892238170994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A166136 (n + 4)).toNat

end

end A302532.P5222950892238170994

/-!
# A302533: Number of 7 X n 0..1 arrays with every element equal to 1, 2, 4 or 5 horizontally, diagonally or antidiagonally adjacent elements, with upper left element zero.

The programs for A302533, there is no canonical definition to state claims against.
-/

/-! ## A302533.P7008900402055131489

`A302528(A167487(n+5))`
-/

namespace A302533.P7008900402055131489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A167487 (n + 5)).toNat

end

end A302533.P7008900402055131489

/-!
# A302534: Squarefree numbers whose prime indices are also squarefree and have disjoint prime indices.

The programs for A302534, the canonical program `A302534.P2444950891869327574` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302534 has offset 1).

The definition of A302534 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7247 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302534.P2444950891869327574

`record[A007913(A302505(1+n))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A302534

/-- `record[A007913(A302505(1+n))]` -/
def P2444950891869327574.Spec : Prop :=
  ∀ n, P2444950891869327574.a n = A302534 (n + 1)

theorem P2444950891869327574.correct : P2444950891869327574.Spec := by
  intro n
  simp only [A302534, Nat.add_sub_cancel]

end A302534

/-! ## A302534.P18028994983340482481

`filter[A302505(1+n), A008966(#)]`
-/

namespace A302534.P18028994983340482481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A302534.P18028994983340482481

namespace A302534

/-- `filter[A302505(1+n), A008966(#)]` -/
def P18028994983340482481.Spec : Prop :=
  ∀ n, P18028994983340482481.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P11582866297899844827

`filter[A302505(n+1), A166486(#)]`
-/

namespace A302534.P11582866297899844827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A302534.P11582866297899844827

namespace A302534

/-- `filter[A302505(n+1), A166486(#)]` -/
def P11582866297899844827.Spec : Prop :=
  ∀ n, P11582866297899844827.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P15806072545933373463

`filter[A302505(n+1), A327936(#)]`
-/

namespace A302534.P15806072545933373463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327936 (f1 j).toNat = 1) n)

end

end A302534.P15806072545933373463

namespace A302534

/-- `filter[A302505(n+1), A327936(#)]` -/
def P15806072545933373463.Spec : Prop :=
  ∀ n, P15806072545933373463.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P14161683091750311896

`filter[A302505(n+1), A353559(#)]`
-/

namespace A302534.P14161683091750311896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A302534.P14161683091750311896

namespace A302534

/-- `filter[A302505(n+1), A353559(#)]` -/
def P14161683091750311896.Spec : Prop :=
  ∀ n, P14161683091750311896.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P11256187459692137550

`filter[A302505(n+1), A359550(#)]`
-/

namespace A302534.P11256187459692137550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359550 (f1 j).toNat = 1) n)

end

end A302534.P11256187459692137550

namespace A302534

/-- `filter[A302505(n+1), A359550(#)]` -/
def P11256187459692137550.Spec : Prop :=
  ∀ n, P11256187459692137550.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P11300711772397582846

`filter[A302505(n+1), A371087(#)]`
-/

namespace A302534.P11300711772397582846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A302534.P11300711772397582846

namespace A302534

/-- `filter[A302505(n+1), A371087(#)]` -/
def P11300711772397582846.Spec : Prop :=
  ∀ n, P11300711772397582846.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P17884090068187656152

`∩[A005117(n+1), A302505(n+1)]`
-/

namespace A302534.P17884090068187656152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P17884090068187656152

namespace A302534

/-- `∩[A005117(n+1), A302505(n+1)]` -/
def P17884090068187656152.Spec : Prop :=
  ∀ n, (P17884090068187656152.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P7842633103247228796

`∩[A302505(n+1), A348506(n+1)]`
-/

namespace A302534.P7842633103247228796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P7842633103247228796

namespace A302534

/-- `∩[A302505(n+1), A348506(n+1)]` -/
def P7842633103247228796.Spec : Prop :=
  ∀ n, (P7842633103247228796.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P18405798028674239655

`∩[A302505(n+1), A348499(n+1)]`
-/

namespace A302534.P18405798028674239655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P18405798028674239655

namespace A302534

/-- `∩[A302505(n+1), A348499(n+1)]` -/
def P18405798028674239655.Spec : Prop :=
  ∀ n, (P18405798028674239655.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P1182578748844835573

`∩[A302505(n+1), A302798(n+1)]`
-/

namespace A302534.P1182578748844835573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P1182578748844835573

namespace A302534

/-- `∩[A302505(n+1), A302798(n+1)]` -/
def P1182578748844835573.Spec : Prop :=
  ∀ n, (P1182578748844835573.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P6771550574650285977

`filter[A302505(n+1), A057521(#)]`
-/

namespace A302534.P6771550574650285977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057521 (f1 j).toNat = 1) n)

end

end A302534.P6771550574650285977

namespace A302534

/-- `filter[A302505(n+1), A057521(#)]` -/
def P6771550574650285977.Spec : Prop :=
  ∀ n, P6771550574650285977.a n = A302534 (n + 1)

end A302534

/-! ## A302534.P7049791346988558792

`∩[A302505(n+1), A348961(n+1)]`
-/

namespace A302534.P7049791346988558792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P7049791346988558792

namespace A302534

/-- `∩[A302505(n+1), A348961(n+1)]` -/
def P7049791346988558792.Spec : Prop :=
  ∀ n, (P7049791346988558792.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P10539247424410840432

`∩[A193304(n+1), A302505(n+1)]`
-/

namespace A302534.P10539247424410840432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P10539247424410840432

namespace A302534

/-- `∩[A193304(n+1), A302505(n+1)]` -/
def P10539247424410840432.Spec : Prop :=
  ∀ n, (P10539247424410840432.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P12925393861010027538

`∩[A302505(n+1), A336223(n+1)]`
-/

namespace A302534.P12925393861010027538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P12925393861010027538

namespace A302534

/-- `∩[A302505(n+1), A336223(n+1)]` -/
def P12925393861010027538.Spec : Prop :=
  ∀ n, (P12925393861010027538.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P11869845130280024634

`∩[A240370(n+1), A302505(n+1)]`
-/

namespace A302534.P11869845130280024634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P11869845130280024634

namespace A302534

/-- `∩[A240370(n+1), A302505(n+1)]` -/
def P11869845130280024634.Spec : Prop :=
  ∀ n, (P11869845130280024634.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P5742240399003737978

`∩[A302505(n+1), A333634(n+1)]`
-/

namespace A302534.P5742240399003737978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P5742240399003737978

namespace A302534

/-- `∩[A302505(n+1), A333634(n+1)]` -/
def P5742240399003737978.Spec : Prop :=
  ∀ n, (P5742240399003737978.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P3490108925687799973

`∩[A193303(n+1), A302505(n+1)]`
-/

namespace A302534.P3490108925687799973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P3490108925687799973

namespace A302534

/-- `∩[A193303(n+1), A302505(n+1)]` -/
def P3490108925687799973.Spec : Prop :=
  ∀ n, (P3490108925687799973.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P6428208676335269918

`∩[A276078(n+1), A302505(n+1)]`
-/

namespace A302534.P6428208676335269918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P6428208676335269918

namespace A302534

/-- `∩[A276078(n+1), A302505(n+1)]` -/
def P6428208676335269918.Spec : Prop :=
  ∀ n, (P6428208676335269918.a n : ℤ) = A302534 (n + 1)

end A302534

/-! ## A302534.P10721826210318655195

`∩[A048103(n+1), A302505(n+1)]`
-/

namespace A302534.P10721826210318655195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302534.P10721826210318655195

namespace A302534

/-- `∩[A048103(n+1), A302505(n+1)]` -/
def P10721826210318655195.Spec : Prop :=
  ∀ n, (P10721826210318655195.a n : ℤ) = A302534 (n + 1)

end A302534

/-!
# A302535: G.f. A(x) satisfies: A(x) = Sum_{n>=0} x^n * A(x)^n * Product_{k=0..n-1} (4*k + 1).

The programs for A302535, there is no canonical definition to state claims against.
-/

/-! ## A302535.P11366243626447416359

`A188042(A006902(n))`
-/

namespace A302535.P11366243626447416359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188042 (A006902 n).toNat

end

end A302535.P11366243626447416359

/-!
# A302537: a(n) = (n^2 + 13*n + 2)/2.

The programs for A302537, the canonical program `A302537.P18275586766582321166` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302537 has offset 0).

The definition of A302537 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+13*n+2)/2` (program `A302537.P11623576217356100560`, by `A302537.P11623576217356100560.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A302537.P18275586766582321166

`C(n, 2)+7*n+1`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302537

/-- `C(n, 2)+7*n+1` -/
def P18275586766582321166.Spec : Prop :=
  ∀ n, (P18275586766582321166.a n : ℤ) = A302537 n

theorem P18275586766582321166.correct : P18275586766582321166.Spec := by
  intro n
  simp only [A302537]

end A302537

/-! ## A302537.P14269578758309234281

`a(n-1)+n+6` with `a(0)=1`
-/

namespace A302537.P14269578758309234281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + n + 6

end

end A302537.P14269578758309234281

namespace A302537

/-- `a(n-1)+n+6` -/
def P14269578758309234281.Spec : Prop :=
  ∀ n, (P14269578758309234281.a n : ℤ) = A302537 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14269578758309234281.correct : P14269578758309234281.Spec := by
  sequence_tactic Tactics.keepers_merged [A302537] [A302537.P14269578758309234281.a, A302537.P18275586766582321166.a] []

end A302537

/-! ## A302537.P2562369772217276404

`ogf((1+5x-5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A302537.P2562369772217276404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -5] [1, -3, 3, -1] n

end

end A302537.P2562369772217276404

namespace A302537

/-- `ogf((1+5x-5x^2)/(1-3x+3x^2-x^3))` -/
def P2562369772217276404.Spec : Prop :=
  ∀ n, P2562369772217276404.a n = A302537 n

/-- Found by the tactic `generating_function`. -/
theorem P2562369772217276404.correct : P2562369772217276404.Spec := by
  sequence_tactic Tactics.generating_function [A302537] [A302537.P2562369772217276404.a, A302537.P18275586766582321166.a] [] {numerator := [1, 5, -5], denominator := [1, -3, 3, -1], expansion := "program", features := ["choose"]}

end A302537

/-! ## A302537.P11623576217356100560

`(n²+13*n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A302537.P11623576217356100560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 13 * n + 2 : ℚ) / 2

end

end A302537.P11623576217356100560

namespace A302537

/-- `(n²+13*n+2)/2` -/
def P11623576217356100560.Spec : Prop :=
  ∀ n, P11623576217356100560.a n = (A302537 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11623576217356100560.correct : P11623576217356100560.Spec := by
  sequence_tactic Tactics.unfold_references [A302537] [A302537.P11623576217356100560.a, A302537.P18275586766582321166.a] [] {features := ["choose"]}

end A302537

/-! ## A302537.P2678198375041767234

`A056119(n)+1`
-/

namespace A302537.P2678198375041767234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056119 n + 1

end

end A302537.P2678198375041767234

namespace A302537

/-- `A056119(n)+1` -/
def P2678198375041767234.Spec : Prop :=
  ∀ n, P2678198375041767234.a n = A302537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2678198375041767234.correct : P2678198375041767234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302537] [A302537.P2678198375041767234.a, A302537.P18275586766582321166.a] [A056119, A056119.P5102318218274202597.a]

end A302537

/-! ## A302537.P16849624898434398363

`A152947(n+1)+A008589(n)`
-/

namespace A302537.P16849624898434398363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (n + 1) + A008589 n

end

end A302537.P16849624898434398363

namespace A302537

/-- `A152947(n+1)+A008589(n)` -/
def P16849624898434398363.Spec : Prop :=
  ∀ n, P16849624898434398363.a n = A302537 n

/-- Found by the tactic `unfold_references`. -/
theorem P16849624898434398363.correct : P16849624898434398363.Spec := by
  sequence_tactic Tactics.unfold_references [A302537] [A302537.P16849624898434398363.a, A302537.P18275586766582321166.a] [A008589, A008589.P8963889148823201939.a, A152947, A152947.P16367813442806996368.a] {features := ["choose"]}

end A302537

/-! ## A302537.P18053588012470231118

`A060544(n+1)-A002939(n)`
-/

namespace A302537.P18053588012470231118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060544 (n + 1) - A002939 n

end

end A302537.P18053588012470231118

namespace A302537

/-- `A060544(n+1)-A002939(n)` -/
def P18053588012470231118.Spec : Prop :=
  ∀ n, P18053588012470231118.a n = A302537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18053588012470231118.correct : P18053588012470231118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302537] [A302537.P18053588012470231118.a, A302537.P18275586766582321166.a] [A002939, A002939.P11095602872349887610.a, A060544, A060544.P10494938980490359141.a]

end A302537

/-! ## A302537.P15016028802573900874

`∑[gcd(6, floor(acot(n)))+n]`
-/

namespace A302537.P15016028802573900874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 ⌊SequenceMachineLib.acot (n : ℝ)⌋ + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P15016028802573900874

namespace A302537

/-- `∑[gcd(6, floor(acot(n)))+n]` -/
def P15016028802573900874.Spec : Prop :=
  ∀ n, (P15016028802573900874.a n : ℤ) = A302537 n

end A302537

/-! ## A302537.P3431374204567267501

`∑[a(n-1)+1]` with `a(0)=1, a(1)=7`
-/

namespace A302537.P3431374204567267501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P3431374204567267501

namespace A302537

/-- `∑[a(n-1)+1]` -/
def P3431374204567267501.Spec : Prop :=
  ∀ n, (P3431374204567267501.a n : ℤ) = A302537 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3431374204567267501.correct : P3431374204567267501.Spec := by
  sequence_tactic Tactics.keepers_merged [A302537] [A302537.P3431374204567267501.f1, A302537.P3431374204567267501.a, A302537.P18275586766582321166.a] []

end A302537

/-! ## A302537.P11991973418701902338

`∑[ogf((1+5x-5x^2)/(1-2x+x^2))]`
-/

namespace A302537.P11991973418701902338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P11991973418701902338

namespace A302537

/-- `∑[ogf((1+5x-5x^2)/(1-2x+x^2))]` -/
def P11991973418701902338.Spec : Prop :=
  ∀ n, P11991973418701902338.a n = A302537 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11991973418701902338.correct : P11991973418701902338.Spec := by
  sequence_tactic Tactics.keepers_merged [A302537] [A302537.P11991973418701902338.f1, A302537.P11991973418701902338.a, A302537.P18275586766582321166.a] []

end A302537

/-! ## A302537.P12608270255598279899

`record[a(n-1)-(7-n)]` with `a(0)=1`
-/

namespace A302537.P12608270255598279899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - (7 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302537.P12608270255598279899

namespace A302537

/-- `record[a(n-1)-(7-n)]` -/
def P12608270255598279899.Spec : Prop :=
  ∀ n, P12608270255598279899.a n = A302537 n

end A302537

/-! ## A302537.P8156513150318946001

`∑[(3%(n+1)²)!+n]`
-/

namespace A302537.P8156513150318946001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (3 % (n + 1) ^ 2) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P8156513150318946001

namespace A302537

/-- `∑[(3%(n+1)²)!+n]` -/
def P8156513150318946001.Spec : Prop :=
  ∀ n, (P8156513150318946001.a n : ℤ) = A302537 n

end A302537

/-! ## A302537.P17132721632058338991

`record[(2-n)²-C(n+3, 2)]`
-/

namespace A302537.P17132721632058338991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (n : ℤ)) ^ 2 - (Nat.choose (n + 3) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302537.P17132721632058338991

namespace A302537

/-- `record[(2-n)²-C(n+3, 2)]` -/
def P17132721632058338991.Spec : Prop :=
  ∀ n, P17132721632058338991.a n = A302537 n

end A302537

/-! ## A302537.P8713893861155525186

`(n+2)²-lcm(n-2, n-3)/2`
-/

namespace A302537.P8713893861155525186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℚ) - (Int.lcm ((n : ℤ) - 2) ((n : ℤ) - 3) : ℚ) / 2

end

end A302537.P8713893861155525186

namespace A302537

/-- `(n+2)²-lcm(n-2, n-3)/2` -/
def P8713893861155525186.Spec : Prop :=
  ∀ n, P8713893861155525186.a n = (A302537 n : ℚ)

end A302537

/-! ## A302537.P13313257665639569734

`∑[2*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=7, a(2)=8`
-/

namespace A302537.P13313257665639569734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 8] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P13313257665639569734

namespace A302537

/-- `∑[2*a(n-1)-a(n-2)]` -/
def P13313257665639569734.Spec : Prop :=
  ∀ n, P13313257665639569734.a n = A302537 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13313257665639569734.correct : P13313257665639569734.Spec := by
  sequence_tactic Tactics.keepers_merged [A302537] [A302537.P13313257665639569734.f1, A302537.P13313257665639569734.a, A302537.P18275586766582321166.a] []

end A302537

/-! ## A302537.P7899682761072695328

`∑[floor(a(n-1)²/a(n-2))]` with `a(0)=1, a(1)=7, a(2)=8`
-/

namespace A302537.P7899682761072695328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 8] fun n f1 =>
  ⌊(f1 (n - 1) ^ 2 : ℚ) / (f1 (n - 2) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302537.P7899682761072695328

namespace A302537

/-- `∑[floor(a(n-1)²/a(n-2))]` -/
def P7899682761072695328.Spec : Prop :=
  ∀ n, P7899682761072695328.a n = A302537 n

end A302537

/-! ## A302537.P10778368163446442516

`A132759(n)/2+1`
-/

namespace A302537.P10778368163446442516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132759 n : ℚ) / 2 + 1

end

end A302537.P10778368163446442516

namespace A302537

/-- `A132759(n)/2+1` -/
def P10778368163446442516.Spec : Prop :=
  ∀ n, P10778368163446442516.a n = (A302537 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10778368163446442516.correct : P10778368163446442516.Spec := by
  sequence_tactic Tactics.unfold_references [A302537] [A302537.P10778368163446442516.a, A302537.P18275586766582321166.a] [A132759, A132759.P11337813535892278005.a] {features := ["choose"]}

end A302537

/-! ## A302537.P17019295248733877148

`A056115(n)+1+n`
-/

namespace A302537.P17019295248733877148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056115 n + 1 + (n : ℤ)

end

end A302537.P17019295248733877148

namespace A302537

/-- `A056115(n)+1+n` -/
def P17019295248733877148.Spec : Prop :=
  ∀ n, P17019295248733877148.a n = A302537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17019295248733877148.correct : P17019295248733877148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302537] [A302537.P17019295248733877148.a, A302537.P18275586766582321166.a] [A056115, A056115.P5397656818703738625.a]

end A302537

/-! ## A302537.P3538841723407655066

`A056121(n)+1-n`
-/

namespace A302537.P3538841723407655066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056121 n + (1 - (n : ℤ))

end

end A302537.P3538841723407655066

namespace A302537

/-- `A056121(n)+1-n` -/
def P3538841723407655066.Spec : Prop :=
  ∀ n, P3538841723407655066.a n = A302537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3538841723407655066.correct : P3538841723407655066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302537] [A302537.P3538841723407655066.a, A302537.P18275586766582321166.a] [A056121, A056121.P17969616283392132768.a]

end A302537

/-! ## A302537.P4575161594169653224

`A052905(n)+3*n`
-/

namespace A302537.P4575161594169653224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052905 n + (3 * n : ℤ)

end

end A302537.P4575161594169653224

namespace A302537

/-- `A052905(n)+3*n` -/
def P4575161594169653224.Spec : Prop :=
  ∀ n, P4575161594169653224.a n = A302537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4575161594169653224.correct : P4575161594169653224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302537] [A302537.P4575161594169653224.a, A302537.P18275586766582321166.a] [A052905, A052905.P4963333039952962522.a]

end A302537

/-!
# A302539: Squarefree numbers whose prime indices other than 1 are prime numbers.

The programs for A302539, the canonical program `A302539.P6307735220059589155` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302539 has offset 1).

The definition of A302539 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5409 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302539.P6307735220059589155

`filter[A291686(1+n), A008966(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A302539

/-- `filter[A291686(1+n), A008966(#)]` -/
def P6307735220059589155.Spec : Prop :=
  ∀ n, P6307735220059589155.a n = A302539 (n + 1)

theorem P6307735220059589155.correct : P6307735220059589155.Spec := by
  intro n
  simp only [A302539, Nat.add_sub_cancel]

end A302539

/-! ## A302539.P5645310723739383777

`filter[A291686(n+1), A359550(#)]`
-/

namespace A302539.P5645310723739383777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359550 (f1 j).toNat = 1) n)

end

end A302539.P5645310723739383777

namespace A302539

/-- `filter[A291686(n+1), A359550(#)]` -/
def P5645310723739383777.Spec : Prop :=
  ∀ n, P5645310723739383777.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P2250281052899043115

`filter[A291686(n+1), A371087(#)]`
-/

namespace A302539.P2250281052899043115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A302539.P2250281052899043115

namespace A302539

/-- `filter[A291686(n+1), A371087(#)]` -/
def P2250281052899043115.Spec : Prop :=
  ∀ n, P2250281052899043115.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P12963912820523550155

`filter[A302540(n+1), A008966(#)]`
-/

namespace A302539.P12963912820523550155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A302539.P12963912820523550155

namespace A302539

/-- `filter[A302540(n+1), A008966(#)]` -/
def P12963912820523550155.Spec : Prop :=
  ∀ n, P12963912820523550155.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P7494186021375065090

`∩[A005117(n+1), A291686(n+1)]`
-/

namespace A302539.P7494186021375065090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P7494186021375065090

namespace A302539

/-- `∩[A005117(n+1), A291686(n+1)]` -/
def P7494186021375065090.Spec : Prop :=
  ∀ n, (P7494186021375065090.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P4589066583840954226

`∩[A005117(n+1), A302540(n+1)]`
-/

namespace A302539.P4589066583840954226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P4589066583840954226

namespace A302539

/-- `∩[A005117(n+1), A302540(n+1)]` -/
def P4589066583840954226.Spec : Prop :=
  ∀ n, (P4589066583840954226.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P2650376173633045368

`filter[A291686(1+n), A166486(#)]`
-/

namespace A302539.P2650376173633045368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A302539.P2650376173633045368

namespace A302539

/-- `filter[A291686(1+n), A166486(#)]` -/
def P2650376173633045368.Spec : Prop :=
  ∀ n, P2650376173633045368.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P15363340695359854910

`filter[A291686(n+1), A353559(#)]`
-/

namespace A302539.P15363340695359854910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A302539.P15363340695359854910

namespace A302539

/-- `filter[A291686(n+1), A353559(#)]` -/
def P15363340695359854910.Spec : Prop :=
  ∀ n, P15363340695359854910.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P11659849656074541679

`∩[A291686(n+1), A302534(n+1)]`
-/

namespace A302539.P11659849656074541679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P11659849656074541679

namespace A302539

/-- `∩[A291686(n+1), A302534(n+1)]` -/
def P11659849656074541679.Spec : Prop :=
  ∀ n, (P11659849656074541679.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P4966781583505871889

`∩[A302534(n+1), A302540(n+1)]`
-/

namespace A302539.P4966781583505871889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P4966781583505871889

namespace A302539

/-- `∩[A302534(n+1), A302540(n+1)]` -/
def P4966781583505871889.Spec : Prop :=
  ∀ n, (P4966781583505871889.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P1104235240423536770

`∩[A291686(n+1), A348506(n+1)]`
-/

namespace A302539.P1104235240423536770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P1104235240423536770

namespace A302539

/-- `∩[A291686(n+1), A348506(n+1)]` -/
def P1104235240423536770.Spec : Prop :=
  ∀ n, (P1104235240423536770.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P1235070875606446508

`∩[A291686(n+1), A348499(n+1)]`
-/

namespace A302539.P1235070875606446508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P1235070875606446508

namespace A302539

/-- `∩[A291686(n+1), A348499(n+1)]` -/
def P1235070875606446508.Spec : Prop :=
  ∀ n, (P1235070875606446508.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P666278443784849535

`∩[A291686(n+1), A322846(n+1)]`
-/

namespace A302539.P666278443784849535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P666278443784849535

namespace A302539

/-- `∩[A291686(n+1), A322846(n+1)]` -/
def P666278443784849535.Spec : Prop :=
  ∀ n, (P666278443784849535.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P7147575717567093019

`∩[A302505(n+1), A322846(n+1)]`
-/

namespace A302539.P7147575717567093019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P7147575717567093019

namespace A302539

/-- `∩[A302505(n+1), A322846(n+1)]` -/
def P7147575717567093019.Spec : Prop :=
  ∀ n, (P7147575717567093019.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P13864920599334995434

`∩[A302534(n+1), A322846(n+1)]`
-/

namespace A302539.P13864920599334995434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P13864920599334995434

namespace A302539

/-- `∩[A302534(n+1), A322846(n+1)]` -/
def P13864920599334995434.Spec : Prop :=
  ∀ n, (P13864920599334995434.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P17116274448858607905

`∩[A291686(n+1), A302798(n+1)]`
-/

namespace A302539.P17116274448858607905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P17116274448858607905

namespace A302539

/-- `∩[A291686(n+1), A302798(n+1)]` -/
def P17116274448858607905.Spec : Prop :=
  ∀ n, (P17116274448858607905.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P8269644491229133139

`∩[A302540(n+1), A302798(n+1)]`
-/

namespace A302539.P8269644491229133139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P8269644491229133139

namespace A302539

/-- `∩[A302540(n+1), A302798(n+1)]` -/
def P8269644491229133139.Spec : Prop :=
  ∀ n, (P8269644491229133139.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P4387109538477022178

`record[A055231(A291686(1+n))]`
-/

namespace A302539.P4387109538477022178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (A291686 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302539.P4387109538477022178

namespace A302539

/-- `record[A055231(A291686(1+n))]` -/
def P4387109538477022178.Spec : Prop :=
  ∀ n, P4387109538477022178.a n = A302539 (n + 1)

end A302539

/-! ## A302539.P7183780761533835627

`∩[A291686(n+1), A326537(n+1)]`
-/

namespace A302539.P7183780761533835627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P7183780761533835627

namespace A302539

/-- `∩[A291686(n+1), A326537(n+1)]` -/
def P7183780761533835627.Spec : Prop :=
  ∀ n, (P7183780761533835627.a n : ℤ) = A302539 (n + 1)

end A302539

/-! ## A302539.P2946055980562524529

`∩[A291686(n+1), A326535(n+1)]`
-/

namespace A302539.P2946055980562524529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302539.P2946055980562524529

namespace A302539

/-- `∩[A291686(n+1), A326535(n+1)]` -/
def P2946055980562524529.Spec : Prop :=
  ∀ n, (P2946055980562524529.a n : ℤ) = A302539 (n + 1)

end A302539

/-!
# A302540: Numbers whose prime indices other than 1 are prime numbers.

The programs for A302540, the canonical program `A302540.P6853657110483952384` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302540 has offset 1).

The definition of A302540 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6353 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302540.P6853657110483952384

`eq[A087436(n+1), A302242(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A302540

/-- `eq[A087436(n+1), A302242(n+1)]+1` -/
def P6853657110483952384.Spec : Prop :=
  ∀ n, (P6853657110483952384.a n : ℤ) = A302540 (n + 1)

theorem P6853657110483952384.correct : P6853657110483952384.Spec := by
  intro n
  simp only [A302540, Nat.add_sub_cancel]

end A302540

/-! ## A302540.P5739601962538678474

`eq[A257994(n+1), A302242(n+1)]+1`
-/

namespace A302540.P5739601962538678474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302540.P5739601962538678474

namespace A302540

/-- `eq[A257994(n+1), A302242(n+1)]+1` -/
def P5739601962538678474.Spec : Prop :=
  ∀ n, (P5739601962538678474.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P9483327749316512241

`eq[0, A379300(1+n)]+1`
-/

namespace A302540.P9483327749316512241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379300 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302540.P9483327749316512241

namespace A302540

/-- `eq[0, A379300(1+n)]+1` -/
def P9483327749316512241.Spec : Prop :=
  ∀ n, (P9483327749316512241.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P10994188417272053106

`record[gcd(n+1, A379300(n+1))]`
-/

namespace A302540.P10994188417272053106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A379300 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302540.P10994188417272053106

namespace A302540

/-- `record[gcd(n+1, A379300(n+1))]` -/
def P10994188417272053106.Spec : Prop :=
  ∀ n, (P10994188417272053106.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P15144100129003498863

`lt[A330944(n+1), val(n+1, 2)+1]+1`
-/

namespace A302540.P15144100129003498863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330944 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A302540.P15144100129003498863

namespace A302540

/-- `lt[A330944(n+1), val(n+1, 2)+1]+1` -/
def P15144100129003498863.Spec : Prop :=
  ∀ n, (P15144100129003498863.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P5264930265722895649

`eq[0, A330944(A000265(1+n))]+1`
-/

namespace A302540.P5264930265722895649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330944 (A000265 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302540.P5264930265722895649

namespace A302540

/-- `eq[0, A330944(A000265(1+n))]+1` -/
def P5264930265722895649.Spec : Prop :=
  ∀ n, (P5264930265722895649.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P9943749287312100747

`eq[A003963(n+1), A295665(n+1)]+1`
-/

namespace A302540.P9943749287312100747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302540.P9943749287312100747

namespace A302540

/-- `eq[A003963(n+1), A295665(n+1)]+1` -/
def P9943749287312100747.Spec : Prop :=
  ∀ n, (P9943749287312100747.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P18144407650453251547

`eq[A196052(n+1)-A001222(n+1), A257994(n+1)]+1`
-/

namespace A302540.P18144407650453251547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196052 (n + 1) - A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257994 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302540.P18144407650453251547

namespace A302540

/-- `eq[A196052(n+1)-A001222(n+1), A257994(n+1)]+1` -/
def P18144407650453251547.Spec : Prop :=
  ∀ n, (P18144407650453251547.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P11102710528236927152

`record[(n+1)/(A379300(2*(n+1))+1)]`
-/

namespace A302540.P11102710528236927152
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A379300 (2 * (n + 1)) + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302540.P11102710528236927152

namespace A302540

/-- `record[(n+1)/(A379300(2*(n+1))+1)]` -/
def P11102710528236927152.Spec : Prop :=
  ∀ n, P11102710528236927152.a n = (A302540 (n + 1) : ℚ)

end A302540

/-! ## A302540.P12828864859324152448

`∩[A302492(n+1), A356939(n+1)]`
-/

namespace A302540.P12828864859324152448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356939 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302540.P12828864859324152448

namespace A302540

/-- `∩[A302492(n+1), A356939(n+1)]` -/
def P12828864859324152448.Spec : Prop :=
  ∀ n, (P12828864859324152448.a n : ℤ) = A302540 (n + 1)

end A302540

/-! ## A302540.P167553099859366749

`∩[A302478(n+1), A302492(n+1)]`
-/

namespace A302540.P167553099859366749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302492 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302540.P167553099859366749

namespace A302540

/-- `∩[A302478(n+1), A302492(n+1)]` -/
def P167553099859366749.Spec : Prop :=
  ∀ n, (P167553099859366749.a n : ℤ) = A302540 (n + 1)

end A302540

/-!
# A302542: Expansion of e.g.f. arctan(x)/cos(x) (odd powers only).

The programs for A302542, there is no canonical definition to state claims against.
-/

/-! ## A302542.P3970394644526680225

`A009435(2*n+1)*A033999(n)`
-/

namespace A302542.P3970394644526680225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009435 (2 * n + 1) * A033999 n

end

end A302542.P3970394644526680225

/-! ## A302542.P15209552421631448503

`(1-2*n%2)*A009435(A000027(2*n+1))`
-/

namespace A302542.P15209552421631448503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((2 * (n % 2) : ℕ) : ℤ)) * A009435 (A000027 (2 * n + 1)).toNat

end

end A302542.P15209552421631448503

/-! ## A302542.P15842905851676986845

`A009435(A005408(n))/A033999(n)`
-/

namespace A302542.P15842905851676986845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009435 (A005408 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A302542.P15842905851676986845

/-! ## A302542.P2365823925854699198

`A009384(2*n+1)*A009435(2*n+1)`
-/

namespace A302542.P2365823925854699198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009384 (2 * n + 1) * A009435 (2 * n + 1)

end

end A302542.P2365823925854699198

/-!
# A302543: Expansion of e.g.f. arctanh(x)/cos(x) (odd powers only).

The programs for A302543, there is no canonical definition to state claims against.
-/

/-! ## A302543.P8192886945931135501

`A009429(Δ[n²])`
-/

namespace A302543.P8192886945931135501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009429 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A302543.P8192886945931135501

/-! ## A302543.P3957238721873636385

`record[A009429(n+1)]`
-/

namespace A302543.P3957238721873636385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302543.P3957238721873636385

/-! ## A302543.P8687437227109647387

`record[or(1, A009429(n))]`
-/

namespace A302543.P8687437227109647387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A009429 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302543.P8687437227109647387

/-!
# A302544: Lexicographically earliest sequence of distinct nonnegative numbers such that for any n >= 0, A065359(a(n)) = - A065359(n).

The programs for A302544, there is no canonical definition to state claims against.
-/

/-! ## A302544.P13824668804304623463

`A222251(A057300(n))+A000007(A124441(n+1))`
-/

namespace A302544.P13824668804304623463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (A057300 n).toNat + A000007 (A124441 (n + 1)).toNat

end

end A302544.P13824668804304623463

/-! ## A302544.P1140421065788513434

`A222251(A057300(n))%A006530(A005262(n))`
-/

namespace A302544.P1140421065788513434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222251 (A057300 n).toNat) (A006530 (A005262 n).toNat)

end

end A302544.P1140421065788513434

/-! ## A302544.P15460444943979812239

`and(A152388(2*n+1), A222251(A057300(n)))`
-/

namespace A302544.P15460444943979812239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152388 (2 * n + 1)) (A222251 (A057300 n).toNat)

end

end A302544.P15460444943979812239

/-! ## A302544.P16724574690007224437

`A222251(A057300(n)%A210969(n+1))`
-/

namespace A302544.P16724574690007224437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (Int.tmod (A057300 n) (A210969 (n + 1))).toNat

end

end A302544.P16724574690007224437

/-! ## A302544.P10655889063591172262

`A001221(A083685(n+1))*A222251(A057300(n))`
-/

namespace A302544.P10655889063591172262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A083685 (n + 1)).toNat * A222251 (A057300 n).toNat

end

end A302544.P10655889063591172262

/-!
# A302545: Number of non-isomorphic multiset partitions of weight n with no singletons.

The programs for A302545, there is no canonical definition to state claims against.
-/

/-! ## A302545.P4129867673307380132

`A007716(n)-A330058(n)`
-/

namespace A302545.P4129867673307380132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007716 n - A330058 n

end

end A302545.P4129867673307380132

/-! ## A302545.P9128819259736707599

`∑{d}[C(2, n+2)+n, A303546(#)]-A330058(n)`
-/

namespace A302545.P9128819259736707599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A303546 d - A330058 n

end

end A302545.P9128819259736707599

/-! ## A302545.P3255179187861734651

`∑{d}[A028310(n), A303546(#)]-A330058(n)`
-/

namespace A302545.P3255179187861734651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A303546 d - A330058 n

end

end A302545.P3255179187861734651

/-! ## A302545.P10965228214119834394

`2*A318395(n)-A316983(n)-A330058(n)`
-/

namespace A302545.P10965228214119834394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A318395 n - A316983 n - A330058 n

end

end A302545.P10965228214119834394

/-! ## A302545.P6036805756076424952

`A321283(n)+A320810(A028310(n))-A330058(n)`
-/

namespace A302545.P6036805756076424952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321283 n + A320810 (A028310 n).toNat - A330058 n

end

end A302545.P6036805756076424952

/-!
# A302546: a(n) = Sum_{k = 1...n} 2^binomial(n, k).

The programs for A302546, the canonical program `A302546.P15544968070153401747` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302546 has offset 0).

The definition of A302546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302546.P3051458528125654412

`∑{#}[n-1, 2^C(n, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A302546.P3051458528125654412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ Nat.choose n k

end

end A302546.P3051458528125654412

namespace A302546

/-- `∑{#}[n-1, 2^C(n, #)]` -/
def P3051458528125654412.Spec : Prop :=
  ∀ n, (P3051458528125654412.a n : ℤ) = A302546 n

end A302546

/-! ## A302546.P10050418431974462137

`∑{#}[n-1, 2^C(n, #+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A302546.P10050418431974462137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ Nat.choose n (k + 1)

end

end A302546.P10050418431974462137

namespace A302546

/-- `∑{#}[n-1, 2^C(n, #+1)]` -/
def P10050418431974462137.Spec : Prop :=
  ∀ n, (P10050418431974462137.a n : ℤ) = A302546 n

end A302546

/-! ## A302546.P15544968070153401747

`A001315(n)-2`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A302546

/-- `A001315(n)-2` -/
def P15544968070153401747.Spec : Prop :=
  ∀ n, P15544968070153401747.a n = A302546 n

theorem P15544968070153401747.correct : P15544968070153401747.Spec := by
  intro n
  simp only [A302546]

end A302546

/-! ## A302546.P4375695706219233143

`A306020(n)-1+n`
-/

namespace A302546.P4375695706219233143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306020 n - 1 + (n : ℤ)

end

end A302546.P4375695706219233143

namespace A302546

/-- `A306020(n)-1+n` -/
def P4375695706219233143.Spec : Prop :=
  ∀ n, P4375695706219233143.a n = A302546 n

end A302546

/-! ## A302546.P12794968662970656729

`A169974(n)-2+n`
-/

namespace A302546.P12794968662970656729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169974 n - 2 + (n : ℤ)

end

end A302546.P12794968662970656729

namespace A302546

/-- `A169974(n)-2+n` -/
def P12794968662970656729.Spec : Prop :=
  ∀ n, P12794968662970656729.a n = A302546 n

end A302546

/-!
# A302547: Expansion of e.g.f. -log(1 - log(1 + x))/(1 - log(1 + x)).

The programs for A302547, there is no canonical definition to state claims against.
-/

/-! ## A302547.P7546013803567863324

`A071538(abs(A287695(n+1)-A340356(n))+1)`
-/

namespace A302547.P7546013803567863324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (|A287695 (n + 1) - A340356 n| + 1).toNat

end

end A302547.P7546013803567863324

/-! ## A302547.P3681528474474463692

`A238881(A322211(n))`
-/

namespace A302547.P3681528474474463692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238881 (A322211 n).toNat

end

end A302547.P3681528474474463692

/-! ## A302547.P4433425975057496352

`A236362(A149473(n+1))`
-/

namespace A302547.P4433425975057496352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236362 (A149473 (n + 1)).toNat

end

end A302547.P4433425975057496352

/-!
# A302548: Expansion of e.g.f. -log(1 + log(1 - x))/(1 + log(1 - x)).

The programs for A302548, there is no canonical definition to state claims against.
-/

/-! ## A302548.P11670263669795205696

`∑[A057361(∑[A300736(n+1)])]`
-/

namespace A302548.P11670263669795205696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300736 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057361 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302548.P11670263669795205696

/-! ## A302548.P12020164032456761647

`A120613(A120590(n)+floor(n*sqrt(3)))`
-/

namespace A302548.P12020164032456761647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120613 (A120590 n + ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋).toNat

end

end A302548.P12020164032456761647

/-!
# A302549: Expansion of Sum_{k>=1} (-1 + Product_{j>=1} 1/(1 - x^(k*j))^j).

The programs for A302549, there is no canonical definition to state claims against.
-/

/-! ## A302549.P725648182691746860

`∑{d}[n+1, A000219(#)]`
-/

namespace A302549.P725648182691746860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000219 d

end

end A302549.P725648182691746860

/-! ## A302549.P7999108419381260539

`∑{d}[n+1, A000005(#)*A300275((n+1)/#)]`
-/

namespace A302549.P7999108419381260539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A300275 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A302549.P7999108419381260539

/-! ## A302549.P5445737244753292747

`∑{d}[1+n, A242642(A000217(#))]`
-/

namespace A302549.P5445737244753292747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A242642 (A000217 d).toNat

end

end A302549.P5445737244753292747

/-! ## A302549.P16614925021103008134

`∑{d}[n+1, A257673(A000124(#))]`
-/

namespace A302549.P16614925021103008134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A257673 (A000124 d).toNat

end

end A302549.P16614925021103008134

/-! ## A302549.P9263320092810304857

`∑{d}[n+1, A255961(A055998(#)+1)]`
-/

namespace A302549.P9263320092810304857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A255961 (A055998 d + 1).toNat

end

end A302549.P9263320092810304857

/-!
# A302550: Expansion of Sum_{k>=1} (-1 + Product_{j>=1} (1 + x^(k*j))^j).

The programs for A302550, there is no canonical definition to state claims against.
-/

/-! ## A302550.P17600575876639460924

`∑{d}[n+1, A026007(#)]`
-/

namespace A302550.P17600575876639460924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A026007 d

end

end A302550.P17600575876639460924

/-! ## A302550.P11590769986559814993

`∑{d}[n+1, A000005(#)*A300276((n+1)/#)]`
-/

namespace A302550.P11590769986559814993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A300276 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A302550.P11590769986559814993

/-!
# A302551: a(n) = a(a(n-1)) + a(n-a(n-2)) with a(1) = a(2) = a(5) = 1, a(3) = a(6) = 2, a(4) = 6.

The programs for A302551, the canonical program `A302551.P14962035159577689282` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302551 has offset 1).

The definition of A302551 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(n-1)-1)+a(n-a(n-2))` (program `A302551.P14962035159577689282`, by `A302551.P14962035159577689282.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A302551.P14962035159577689282

`a(a(n-1)-1)+a(n-a(n-2))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6, a(4)=1, a(5)=2`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302551

/-- `a(a(n-1)-1)+a(n-a(n-2))` -/
def P14962035159577689282.Spec : Prop :=
  ∀ n, (P14962035159577689282.a n : ℤ) = A302551 (n + 1)

theorem P14962035159577689282.correct : P14962035159577689282.Spec := by
  intro n
  simp only [A302551, Nat.add_sub_cancel]

end A302551

/-!
# A302552: Number of segments needed to display the n-th prime number on a 7-segment LCD display.

The programs for A302552, the canonical program `A302552.P16959114683246957770` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302552 has offset 1).

The definition of A302552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302552.P16959114683246957770

`A006942(A000040(n+1))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A302552

/-- `A006942(A000040(n+1))` -/
def P16959114683246957770.Spec : Prop :=
  ∀ n, P16959114683246957770.a n = A302552 (n + 1)

theorem P16959114683246957770.correct : P16959114683246957770.Spec := by
  intro n
  simp only [A302552, Nat.add_sub_cancel]

end A302552

/-! ## A302552.P11851408471950071088

`A006942(p?[xor(1, n)])`
-/

namespace A302552.P11851408471950071088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006942 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A302552.P11851408471950071088

namespace A302552

/-- `A006942(p?[xor(1, n)])` -/
def P11851408471950071088.Spec : Prop :=
  ∀ n, P11851408471950071088.a n = A302552 (n + 1)

end A302552

/-!
# A302553: Hyper-4 powers that are not hyper-5 powers.

The programs for A302553, there is no canonical definition to state claims against.
-/

/-! ## A302553.P10655714322964408028

`(abs(1-n)+3)^(2+n)`
-/

namespace A302553.P10655714322964408028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|1 - (n : ℤ)| + 3) ^ (2 + n)

end

end A302553.P10655714322964408028

/-! ## A302553.P3723750762899477008

`lcm(gcd(4, n)², (n+2)^(n+2))`
-/

namespace A302553.P3723750762899477008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.gcd 4 n ^ 2) ((n + 2) ^ (n + 2))

end

end A302553.P3723750762899477008

/-! ## A302553.P17993197574596219486

`record[(n-2)*(n-2)^abs(3-n)]`
-/

namespace A302553.P17993197574596219486
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) * ((n : ℤ) - 2 : ℚ) ^ (|3 - (n : ℤ)| : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302553.P17993197574596219486

/-! ## A302553.P6039797827513959588

`A271936(n+3)`
-/

namespace A302553.P6039797827513959588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271936 (n + 3)

end

end A302553.P6039797827513959588

/-! ## A302553.P9738499145665304785

`((n+2)^((n+2)/A040000(n)))²`
-/

namespace A302553.P9738499145665304785
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℝ) ^ ((n + 2 : ℚ) / (A040000 n : ℚ) : ℝ)) ^ 2

end

end A302553.P9738499145665304785

/-!
# A302554: Powers that are not hyper-4 powers.

The programs for A302554, there is no canonical definition to state claims against.
-/

/-! ## A302554.P3590344184069330641

`A001597(lt[A103922(2*n+1), n-1])`
-/

namespace A302554.P3590344184069330641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103922 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A302554.P3590344184069330641

/-! ## A302554.P3038513847508013492

`lt[A253641(A003415(n)), A253641(n)]`
-/

namespace A302554.P3038513847508013492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253641 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302554.P3038513847508013492

/-! ## A302554.P11758181921523951993

`lt[A253641(n*A253641(n)), A253641(n)]`
-/

namespace A302554.P11758181921523951993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253641 ((n : ℤ) * A253641 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302554.P11758181921523951993

/-! ## A302554.P15172553477438049295

`A001694(lt[A000041(n), A126198(3*n+1)])`
-/

namespace A302554.P15172553477438049295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126198 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A302554.P15172553477438049295

/-! ## A302554.P14418026383261336627

`eq[3, A302555(n)]`
-/

namespace A302554.P14418026383261336627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302555 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A302554.P14418026383261336627

/-!
# A302555: Maximal degree x for hyperoperated representation of n = a[x]b.

The programs for A302555, there is no canonical definition to state claims against.
-/

/-! ## A302555.P12587975078400254811

`A171157(or(A007088(n), A010271(n)))`
-/

namespace A302555.P12587975078400254811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171157 (Int.lor (A007088 n) (A010271 n)).toNat

end

end A302555.P12587975078400254811

/-! ## A302555.P16420629489172676279

`A037801(A000726(n)*A117521(n+1))`
-/

namespace A302555.P16420629489172676279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037801 (A000726 n * A117521 (n + 1)).toNat

end

end A302555.P16420629489172676279

/-! ## A302555.P17496953861475990285

`abs(A335877(A356040(n+1)+A328078(n)))`
-/

namespace A302555.P17496953861475990285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A335877 (A356040 (n + 1) + A328078 n).toNat|

end

end A302555.P17496953861475990285

/-! ## A302555.P14714605046521598483

`A104368(A214023(n+2)+4)-1`
-/

namespace A302555.P14714605046521598483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104368 (A214023 (n + 2) + 4).toNat - 1

end

end A302555.P14714605046521598483

/-! ## A302555.P3765262928857059747

`A276004(xor(A073294(n), A157845(n)))`
-/

namespace A302555.P3765262928857059747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 (Int.xor (A073294 n) (A157845 n)).toNat

end

end A302555.P3765262928857059747

/-!
# A302556: Expansion of x*(1 + 2*x*(5 - 4*x)*(1 + x^2)*(1 + x^4))/((1 - x)*(1 - 10*x^9)).

The programs for A302556, the canonical program `A302556.P15990071580168026084` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302556 has offset 0).

The definition of A302556 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+10x^2-8x^3+10x^4-8x^5+10x^6-8x^7+10x^8-8x^9)/(1-x-10x^9+10x^10))` (program `A302556.P15990071580168026084`, by `A302556.P15990071580168026084.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A302556.P1728675899170851961

`a(n-1)+10*a(n-9)-10*a(n-10)` with `a(0)=0, a(1)=1, a(2)=11, a(3)=3, a(4)=13, a(5)=5, a(6)=15, a(7)=7, a(8)=17, a(9)=9`
-/

namespace A302556.P1728675899170851961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 11, 3, 13, 5, 15, 7, 17, 9] fun n a =>
  a (n - 1) + 10 * a (n - 9) - 10 * a (n - 10)

end

end A302556.P1728675899170851961

namespace A302556

/-- `a(n-1)+10*a(n-9)-10*a(n-10)` -/
def P1728675899170851961.Spec : Prop :=
  ∀ n, P1728675899170851961.a n = A302556 n

/-- Found by the tactic `generating_function`. -/
theorem P1728675899170851961.correct : P1728675899170851961.Spec := by
  sequence_tactic Tactics.generating_function [A302556] [A302556.P1728675899170851961.a, A302556.P15990071580168026084.a] [] {numerator := [0, 1, 10, -8, 10, -8, 10, -8, 10, -8], denominator := [1, -1, 0, 0, 0, 0, 0, 0, 0, -10, 10], expansion := "canonical", seeds := 10, shifts := [1, 9, 10], features := []}

end A302556

/-! ## A302556.P15990071580168026084

`ogf((x+10x^2-8x^3+10x^4-8x^5+10x^6-8x^7+10x^8-8x^9)/(1-x-10x^9+10x^10))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302556

/-- `ogf((x+10x^2-8x^3+10x^4-8x^5+10x^6-8x^7+10x^8-8x^9)/(1-x-10x^9+10x^10))` -/
def P15990071580168026084.Spec : Prop :=
  ∀ n, P15990071580168026084.a n = A302556 n

theorem P15990071580168026084.correct : P15990071580168026084.Spec := by
  intro n
  simp only [A302556]

end A302556

/-!
# A302557: Expansion of 1/(2 - Sum_{k>=0} k!*x^k/(1 + x)^(k+1)).

The programs for A302557, there is no canonical definition to state claims against.
-/

/-! ## A302557.P13693772740737129989

`A008616(A052578(n)-n)`
-/

namespace A302557.P13693772740737129989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A052578 n - (n : ℤ)).toNat

end

end A302557.P13693772740737129989

/-! ## A302557.P10281786464588517729

`A134119(A098558(n))^round(n/(n+1))`
-/

namespace A302557.P10281786464588517729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134119 (A098558 n).toNat : ℚ) ^ (SequenceMachineLib.roundAway ((n : ℚ) / (n + 1 : ℚ)) : ℤ)

end

end A302557.P10281786464588517729

/-!
# A302559: Partial sums of A092183.

The programs for A302559, the canonical program `A302559.P11972069783471713030` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302559 has offset 1).

The definition of A302559 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302559.P11972069783471713030

`∑[A092183(1+n)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A302559

/-- `∑[A092183(1+n)]` -/
def P11972069783471713030.Spec : Prop :=
  ∀ n, P11972069783471713030.a n = A302559 (n + 1)

theorem P11972069783471713030.correct : P11972069783471713030.Spec := by
  intro n
  simp only [A302559, Nat.add_sub_cancel]

end A302559

/-! ## A302559.P17539274739347152247

`A092183(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A302559.P17539274739347152247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A092183 (n + 1) + a (n - 1)

end

end A302559.P17539274739347152247

namespace A302559

/-- `A092183(n+1)+a(n-1)` -/
def P17539274739347152247.Spec : Prop :=
  ∀ n, P17539274739347152247.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P5266471657739242791

`∑[record[A092183(A286378(n))]]`
-/

namespace A302559.P5266471657739242791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A286378 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P5266471657739242791

namespace A302559

/-- `∑[record[A092183(A286378(n))]]` -/
def P5266471657739242791.Spec : Prop :=
  ∀ n, P5266471657739242791.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P2063755338220311411

`∑[record[A092183(A291769(n))]]`
-/

namespace A302559.P2063755338220311411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P2063755338220311411

namespace A302559

/-- `∑[record[A092183(A291769(n))]]` -/
def P2063755338220311411.Spec : Prop :=
  ∀ n, P2063755338220311411.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P4692998314323866165

`∑[A401313(2*n+1)]`
-/

namespace A302559.P4692998314323866165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401313 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P4692998314323866165

namespace A302559

/-- `∑[A401313(2*n+1)]` -/
def P4692998314323866165.Spec : Prop :=
  ∀ n, P4692998314323866165.a n = A302559 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4692998314323866165.correct : P4692998314323866165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302559] [A302559.P4692998314323866165.f1, A302559.P4692998314323866165.a, A302559.P11972069783471713030.f1, A302559.P11972069783471713030.a] [A092183, A092183.P16580815685519882933.a, A401313, A401313.P1403220812913925520.a, A001057, A001057.P5698194758103254717.a]

end A302559

/-! ## A302559.P7539424833864742304

`∑[record[A092183(A152271(n))]]`
-/

namespace A302559.P7539424833864742304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P7539424833864742304

namespace A302559

/-- `∑[record[A092183(A152271(n))]]` -/
def P7539424833864742304.Spec : Prop :=
  ∀ n, P7539424833864742304.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P7665188408331614762

`∑[record[A092183(A158416(n))]]`
-/

namespace A302559.P7665188408331614762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P7665188408331614762

namespace A302559

/-- `∑[record[A092183(A158416(n))]]` -/
def P7665188408331614762.Spec : Prop :=
  ∀ n, P7665188408331614762.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P14600007402775572539

`∑[record[A092183(A028920(n))]]`
-/

namespace A302559.P14600007402775572539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P14600007402775572539

namespace A302559

/-- `∑[record[A092183(A028920(n))]]` -/
def P14600007402775572539.Spec : Prop :=
  ∀ n, P14600007402775572539.a n = A302559 (n + 1)

end A302559

/-! ## A302559.P6469984065928322886

`∑[record[A092183(A193592(n))]]`
-/

namespace A302559.P6469984065928322886
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092183 (A193592 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302559.P6469984065928322886

namespace A302559

/-- `∑[record[A092183(A193592(n))]]` -/
def P6469984065928322886.Spec : Prop :=
  ∀ n, P6469984065928322886.a n = A302559 (n + 1)

end A302559

/-!
# A302560: Partial sums of icosahedral numbers (A006564).

The programs for A302560, the canonical program `A302560.P10239202043613080348` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302560 has offset 1).

The definition of A302560 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302560.P9813170124480129875

`ogf((1+8x+6x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A302560.P9813170124480129875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 6] [1, -5, 10, -10, 5, -1] n

end

end A302560.P9813170124480129875

namespace A302560

/-- `ogf((1+8x+6x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P9813170124480129875.Spec : Prop :=
  ∀ n, P9813170124480129875.a n = A302560 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9813170124480129875.correct : P9813170124480129875.Spec := by
  sequence_tactic Tactics.generating_function [A302560] [A302560.P9813170124480129875.a, A302560.P10239202043613080348.a] [] {numerator := [1, 8, 6], denominator := [1, -5, 10, -10, 5, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A302560

/-! ## A302560.P3209565722198832454

`(n+1)*(2-3*(n+1)+10*(n+1)²+15*(n+1)^3)/24`
-/

namespace A302560.P3209565722198832454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (2 - (3 * (n + 1) : ℤ) + (10 * (n + 1) ^ 2 : ℤ) + (15 * (n + 1) ^ 3 : ℤ)) : ℚ) / 24

end

end A302560.P3209565722198832454

namespace A302560

/-- `(n+1)*(2-3*(n+1)+10*(n+1)²+15*(n+1)^3)/24` -/
def P3209565722198832454.Spec : Prop :=
  ∀ n, P3209565722198832454.a n = (A302560 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3209565722198832454.correct : P3209565722198832454.Spec := by
  sequence_tactic Tactics.recursion_induction [A302560] [A302560.P3209565722198832454.a, A302560.P10239202043613080348.a] [] {seeds := 5, shifts := [1, 2, 3, 4, 5], recursive := "canonical"}

end A302560

/-! ## A302560.P10239202043613080348

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=13, a(2)=61, a(3)=185, a(4)=440`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302560

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P10239202043613080348.Spec : Prop :=
  ∀ n, P10239202043613080348.a n = A302560 (n + 1)

theorem P10239202043613080348.correct : P10239202043613080348.Spec := by
  intro n
  simp only [A302560, Nat.add_sub_cancel]

end A302560

/-! ## A302560.P7443091622937905050

`∑[∑[∑[a(n-1)+15]]]` with `a(0)=1, a(1)=10`
-/

namespace A302560.P7443091622937905050
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n f3 =>
  f3 (n - 1) + 15

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302560.P7443091622937905050

namespace A302560

/-- `∑[∑[∑[a(n-1)+15]]]` -/
def P7443091622937905050.Spec : Prop :=
  ∀ n, (P7443091622937905050.a n : ℤ) = A302560 (n + 1)

end A302560

/-! ## A302560.P331920674619428269

`Δ[n*∑[C(n+1, 2)*n]]`
-/

namespace A302560.P331920674619428269
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A302560.P331920674619428269

namespace A302560

/-- `Δ[n*∑[C(n+1, 2)*n]]` -/
def P331920674619428269.Spec : Prop :=
  ∀ n, P331920674619428269.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P3157112196448524379

`∑[(n+1)*(∑[n+1]+C(2*n+1, 2))]`
-/

namespace A302560.P3157112196448524379
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j + Nat.choose (2 * n + 1) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302560.P3157112196448524379

namespace A302560

/-- `∑[(n+1)*(∑[n+1]+C(2*n+1, 2))]` -/
def P3157112196448524379.Spec : Prop :=
  ∀ n, (P3157112196448524379.a n : ℤ) = A302560 (n + 1)

end A302560

/-! ## A302560.P9593718186993750958

`∑[A006564(n+1)]`
-/

namespace A302560.P9593718186993750958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006564 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302560.P9593718186993750958

namespace A302560

/-- `∑[A006564(n+1)]` -/
def P9593718186993750958.Spec : Prop :=
  ∀ n, P9593718186993750958.a n = A302560 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9593718186993750958.correct : P9593718186993750958.Spec := by
  sequence_tactic Tactics.window7_closers_references [A302560] [A302560.P9593718186993750958.f1, A302560.P9593718186993750958.a, A302560.P10239202043613080348.a] [A006564, A006564.P15430177408506957222.a]

end A302560

/-! ## A302560.P18425907575472161343

`∑[(n+1)*A005891(n)]`
-/

namespace A302560.P18425907575472161343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302560.P18425907575472161343

namespace A302560

/-- `∑[(n+1)*A005891(n)]` -/
def P18425907575472161343.Spec : Prop :=
  ∀ n, P18425907575472161343.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18425907575472161343.correct : P18425907575472161343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P18425907575472161343.f1, A302560.P18425907575472161343.a, A302560.P10239202043613080348.a] [A005891, A005891.P7384459603047225477.a]

end A302560

/-! ## A302560.P6268822797280479647

`A101166(n)+A005898(n)`
-/

namespace A302560.P6268822797280479647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101166 n + A005898 n

end

end A302560.P6268822797280479647

namespace A302560

/-- `A101166(n)+A005898(n)` -/
def P6268822797280479647.Spec : Prop :=
  ∀ n, P6268822797280479647.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6268822797280479647.correct : P6268822797280479647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P6268822797280479647.a, A302560.P10239202043613080348.a] [A005898, A005898.P8127451400230703254.a, A101166, A101166.P2197240350239130181.a]

end A302560

/-! ## A302560.P14980956437481705298

`A163943(n)+A058310(n)`
-/

namespace A302560.P14980956437481705298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163943 n + A058310 n

end

end A302560.P14980956437481705298

namespace A302560

/-- `A163943(n)+A058310(n)` -/
def P14980956437481705298.Spec : Prop :=
  ∀ n, P14980956437481705298.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14980956437481705298.correct : P14980956437481705298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P14980956437481705298.a, A302560.P10239202043613080348.a] [A058310, A058310.P8222447703168785734.a, A163943, A163943.P5944201467939367758.a]

end A302560

/-! ## A302560.P7838695533596607436

`A212981(n)+A093198(n)`
-/

namespace A302560.P7838695533596607436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212981 n + A093198 n

end

end A302560.P7838695533596607436

namespace A302560

/-- `A212981(n)+A093198(n)` -/
def P7838695533596607436.Spec : Prop :=
  ∀ n, P7838695533596607436.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7838695533596607436.correct : P7838695533596607436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P7838695533596607436.a, A302560.P10239202043613080348.a] [A093198, A093198.P17431021486565167535.a, A212981, A212981.P9324900164348882484.a]

end A302560

/-! ## A302560.P7361434559786310692

`A053134(n)-A005582(n)`
-/

namespace A302560.P7361434559786310692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053134 n - A005582 n

end

end A302560.P7361434559786310692

namespace A302560

/-- `A053134(n)-A005582(n)` -/
def P7361434559786310692.Spec : Prop :=
  ∀ n, P7361434559786310692.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P4682752601071264508

`A289643(n)+A006323(n+1)`
-/

namespace A302560.P4682752601071264508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289643 n + A006323 (n + 1)

end

end A302560.P4682752601071264508

namespace A302560

/-- `A289643(n)+A006323(n+1)` -/
def P4682752601071264508.Spec : Prop :=
  ∀ n, P4682752601071264508.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P7802517646524706190

`A338996(n)+A066804(n+1)`
-/

namespace A302560.P7802517646524706190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338996 n + A066804 (n + 1)

end

end A302560.P7802517646524706190

namespace A302560

/-- `A338996(n)+A066804(n+1)` -/
def P7802517646524706190.Spec : Prop :=
  ∀ n, P7802517646524706190.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P13345595962587323854

`A213830(n+1)-A133252(n)`
-/

namespace A302560.P13345595962587323854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213830 (n + 1) - A133252 n

end

end A302560.P13345595962587323854

namespace A302560

/-- `A213830(n+1)-A133252(n)` -/
def P13345595962587323854.Spec : Prop :=
  ∀ n, P13345595962587323854.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13345595962587323854.correct : P13345595962587323854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P13345595962587323854.a, A302560.P10239202043613080348.a] [A133252, A133252.P362983706771302904.a, A213830, A213830.P4444991448867391941.a]

end A302560

/-! ## A302560.P13705385441633125187

`A108650(n)-n*A001296(n)`
-/

namespace A302560.P13705385441633125187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108650 n - (n : ℤ) * A001296 n

end

end A302560.P13705385441633125187

namespace A302560

/-- `A108650(n)-n*A001296(n)` -/
def P13705385441633125187.Spec : Prop :=
  ∀ n, P13705385441633125187.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P15309346533487472273

`A098077(n+1)-A022815(n+1)`
-/

namespace A302560.P15309346533487472273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098077 (n + 1) - A022815 (n + 1)

end

end A302560.P15309346533487472273

namespace A302560

/-- `A098077(n+1)-A022815(n+1)` -/
def P15309346533487472273.Spec : Prop :=
  ∀ n, P15309346533487472273.a n = A302560 (n + 1)

end A302560

/-! ## A302560.P5687173804828602608

`A133252(n)+2*A052149(n+1)`
-/

namespace A302560.P5687173804828602608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133252 n + 2 * A052149 (n + 1)

end

end A302560.P5687173804828602608

namespace A302560

/-- `A133252(n)+2*A052149(n+1)` -/
def P5687173804828602608.Spec : Prop :=
  ∀ n, P5687173804828602608.a n = A302560 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5687173804828602608.correct : P5687173804828602608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302560] [A302560.P5687173804828602608.a, A302560.P10239202043613080348.a] [A052149, A052149.P2587543419330662188.a, A133252, A133252.P362983706771302904.a]

end A302560

/-! ## A302560.P5584747901830350654

`A001296(n)+A179824(n+2)/2`
-/

namespace A302560.P5584747901830350654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001296 n : ℚ) + (A179824 (n + 2) : ℚ) / 2

end

end A302560.P5584747901830350654

namespace A302560

/-- `A001296(n)+A179824(n+2)/2` -/
def P5584747901830350654.Spec : Prop :=
  ∀ n, P5584747901830350654.a n = (A302560 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5584747901830350654.correct : P5584747901830350654.Spec := by
  sequence_tactic Tactics.window7_closers_references [A302560] [A302560.P5584747901830350654.a, A302560.P10239202043613080348.a] [A001296, A001296.P17888477620408583946.a, A179824, A179824.P9800426675404932041.a]

end A302560

/-!
# A302561: Partial sums of A092182.

The programs for A302561, the canonical program `A302561.P5125654289199992888` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302561 has offset 1).

The definition of A302561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302561.P5125654289199992888

`ogf((1+115x+357x^2+107x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302561

/-- `ogf((1+115x+357x^2+107x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P5125654289199992888.Spec : Prop :=
  ∀ n, P5125654289199992888.a n = A302561 (n + 1)

theorem P5125654289199992888.correct : P5125654289199992888.Spec := by
  intro n
  simp only [A302561, Nat.add_sub_cancel]

end A302561

/-! ## A302561.P12095729962771892957

`(n+1)*(12+n+1-64*(n+1)²+5*(n+1)^3+58*(n+1)^4)/12`
-/

namespace A302561.P12095729962771892957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((12 + (n + 1) : ℤ) - (64 * (n + 1) ^ 2 : ℤ) + (5 * (n + 1) ^ 3 : ℤ) + (58 * (n + 1) ^ 4 : ℤ)) : ℚ) / 12

end

end A302561.P12095729962771892957

namespace A302561

/-- `(n+1)*(12+n+1-64*(n+1)²+5*(n+1)^3+58*(n+1)^4)/12` -/
def P12095729962771892957.Spec : Prop :=
  ∀ n, P12095729962771892957.a n = (A302561 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12095729962771892957.correct : P12095729962771892957.Spec := by
  sequence_tactic Tactics.generating_function [A302561] [A302561.P12095729962771892957.a, A302561.P5125654289199992888.a] [] {numerator := [1, 115, 357, 107], denominator := [1, -6, 15, -20, 15, -6, 1], expansion := "canonical", features := []}

end A302561

/-! ## A302561.P31999328353094119

`∑[C(n², 2)/3+(n+1)*(2*n+1)*(3*n+1)*(4*n+1)]`
-/

namespace A302561.P31999328353094119
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 : ℚ) / 3 + ((n + 1) * ((2 * n + 1) * ((3 * n + 1) * (4 * n + 1))) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P31999328353094119

namespace A302561

/-- `∑[C(n², 2)/3+(n+1)*(2*n+1)*(3*n+1)*(4*n+1)]` -/
def P31999328353094119.Spec : Prop :=
  ∀ n, P31999328353094119.a n = (A302561 (n + 1) : ℚ)

end A302561

/-! ## A302561.P8347166441381929307

`∑[A092182(n+1)]`
-/

namespace A302561.P8347166441381929307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P8347166441381929307

namespace A302561

/-- `∑[A092182(n+1)]` -/
def P8347166441381929307.Spec : Prop :=
  ∀ n, P8347166441381929307.a n = A302561 (n + 1)

end A302561

/-! ## A302561.P17610542435264083255

`∑[A008911(n)+(n+1)*(2*n+1)*(3*n+1)*(4*n+1)]`
-/

namespace A302561.P17610542435264083255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 n + ((n + 1) * (2 * n + 1) * (3 * n + 1) * (4 * n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P17610542435264083255

namespace A302561

/-- `∑[A008911(n)+(n+1)*(2*n+1)*(3*n+1)*(4*n+1)]` -/
def P17610542435264083255.Spec : Prop :=
  ∀ n, P17610542435264083255.a n = A302561 (n + 1)

end A302561

/-! ## A302561.P7601099584019123266

`∑[record[A092182(A286378(n))]]`
-/

namespace A302561.P7601099584019123266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092182 (A286378 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P7601099584019123266

namespace A302561

/-- `∑[record[A092182(A286378(n))]]` -/
def P7601099584019123266.Spec : Prop :=
  ∀ n, P7601099584019123266.a n = A302561 (n + 1)

end A302561

/-! ## A302561.P5578737686053509971

`∑[A011245(n)+A008911(n)]`
-/

namespace A302561.P5578737686053509971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011245 n + A008911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P5578737686053509971

namespace A302561

/-- `∑[A011245(n)+A008911(n)]` -/
def P5578737686053509971.Spec : Prop :=
  ∀ n, P5578737686053509971.a n = A302561 (n + 1)

end A302561

/-! ## A302561.P8326661860554404410

`∑[A062786(n+1)²-n*A004068(n)]`
-/

namespace A302561.P8326661860554404410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062786 (n + 1) ^ 2 - (n : ℤ) * A004068 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P8326661860554404410

namespace A302561

/-- `∑[A062786(n+1)²-n*A004068(n)]` -/
def P8326661860554404410.Spec : Prop :=
  ∀ n, P8326661860554404410.a n = A302561 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8326661860554404410.correct : P8326661860554404410.Spec := by
  sequence_tactic Tactics.window7_closers_references [A302561] [A302561.P8326661860554404410.f1, A302561.P8326661860554404410.a, A302561.P5125654289199992888.a] [A004068, A004068.P10357954129654491446.a, A062786, A062786.P7119948337593956357.a]

end A302561

/-! ## A302561.P18307491954851532026

`∑[record[A092182(A028920(n))]]`
-/

namespace A302561.P18307491954851532026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092182 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302561.P18307491954851532026

namespace A302561

/-- `∑[record[A092182(A028920(n))]]` -/
def P18307491954851532026.Spec : Prop :=
  ∀ n, P18307491954851532026.a n = A302561 (n + 1)

end A302561

/-!
# A302562: Partial sums of A092181.

The programs for A302562, the canonical program `A302562.P4307234390366258557` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302562 has offset 1).

The definition of A302562 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302562.P4307234390366258557

`ogf((1+19x+43x^2+9x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302562

/-- `ogf((1+19x+43x^2+9x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P4307234390366258557.Spec : Prop :=
  ∀ n, P4307234390366258557.a n = A302562 (n + 1)

theorem P4307234390366258557.correct : P4307234390366258557.Spec := by
  intro n
  simp only [A302562, Nat.add_sub_cancel]

end A302562

/-! ## A302562.P14396521915493446233

`(n+1)*(7-10*(n+1)²+15*(n+1)^3+18*(n+1)^4)/30`
-/

namespace A302562.P14396521915493446233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (7 - (10 * (n + 1) ^ 2 : ℤ) + (15 * (n + 1) ^ 3 : ℤ) + (18 * (n + 1) ^ 4 : ℤ)) : ℚ) / 30

end

end A302562.P14396521915493446233

namespace A302562

/-- `(n+1)*(7-10*(n+1)²+15*(n+1)^3+18*(n+1)^4)/30` -/
def P14396521915493446233.Spec : Prop :=
  ∀ n, P14396521915493446233.a n = (A302562 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14396521915493446233.correct : P14396521915493446233.Spec := by
  sequence_tactic Tactics.generating_function [A302562] [A302562.P14396521915493446233.a, A302562.P4307234390366258557.a] [] {numerator := [1, 19, 43, 9], denominator := [1, -6, 15, -20, 15, -6, 1], expansion := "canonical", features := []}

end A302562

/-! ## A302562.P10149016441245500200

`∑[(1+n)²*A056109(n)]`
-/

namespace A302562.P10149016441245500200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) * A056109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302562.P10149016441245500200

namespace A302562

/-- `∑[(1+n)²*A056109(n)]` -/
def P10149016441245500200.Spec : Prop :=
  ∀ n, P10149016441245500200.a n = A302562 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10149016441245500200.correct : P10149016441245500200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302562] [A302562.P10149016441245500200.f1, A302562.P10149016441245500200.a, A302562.P4307234390366258557.a] [A056109, A056109.P1021656474208167212.a]

end A302562

/-! ## A302562.P9716286659028096820

`∑[(n+1)²²]+∑[A254371(n)]`
-/

namespace A302562.P9716286659028096820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254371 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A302562.P9716286659028096820

namespace A302562

/-- `∑[(n+1)²²]+∑[A254371(n)]` -/
def P9716286659028096820.Spec : Prop :=
  ∀ n, P9716286659028096820.a n = A302562 (n + 1)

end A302562

/-! ## A302562.P15708742845359133480

`∑[A007204(n)]-∑[A000583(n)]`
-/

namespace A302562.P15708742845359133480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007204 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A302562.P15708742845359133480

namespace A302562

/-- `∑[A007204(n)]-∑[A000583(n)]` -/
def P15708742845359133480.Spec : Prop :=
  ∀ n, P15708742845359133480.a n = A302562 (n + 1)

end A302562

/-! ## A302562.P8742055100165033460

`∑[A092181(n+1)]`
-/

namespace A302562.P8742055100165033460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302562.P8742055100165033460

namespace A302562

/-- `∑[A092181(n+1)]` -/
def P8742055100165033460.Spec : Prop :=
  ∀ n, P8742055100165033460.a n = A302562 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8742055100165033460.correct : P8742055100165033460.Spec := by
  sequence_tactic Tactics.common_recurrence [A302562] [A302562.P8742055100165033460.f1, A302562.P8742055100165033460.a, A302562.P4307234390366258557.a] [A092181, A092181.P6544429591107631927.a] {expansion := "canonical", numerator := [1, 19, 43, 9], denominator := [1, -6, 15, -20, 15, -6, 1], common := [1, -6, 15, -20, 15, -6, 1], part := [1, -5, 10, -10, 5, -1], cofactor := [1], base := 6, partial_sum := 1, terms := []}

end A302562

/-! ## A302562.P11458908210035850302

`∑[A402225(2*n+1)]`
-/

namespace A302562.P11458908210035850302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402225 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302562.P11458908210035850302

namespace A302562

/-- `∑[A402225(2*n+1)]` -/
def P11458908210035850302.Spec : Prop :=
  ∀ n, P11458908210035850302.a n = A302562 (n + 1)

end A302562

/-! ## A302562.P11773290350814677680

`A002597(6*n)`
-/

namespace A302562.P11773290350814677680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002597 (6 * n)

end

end A302562.P11773290350814677680

namespace A302562

/-- `A002597(6*n)` -/
def P11773290350814677680.Spec : Prop :=
  ∀ n, P11773290350814677680.a n = A302562 (n + 1)

end A302562

/-!
# A302563: Numbers whose digital root is equal to their number of digits.

The programs for A302563, the canonical program `A302563.P7419892273224668792` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302563 has offset 1).

The definition of A302563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302563.P7419892273224668792

`9*n+A004216(9*n+1)+1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A302563

/-- `9*n+A004216(9*n+1)+1` -/
def P7419892273224668792.Spec : Prop :=
  ∀ n, P7419892273224668792.a n = A302563 (n + 1)

theorem P7419892273224668792.correct : P7419892273224668792.Spec := by
  intro n
  simp only [A302563, Nat.add_sub_cancel]

end A302563

/-!
# A302564: a(n) is the greatest prime p such that (2*n+1-p)/2 is prime.

The programs for A302564, there is no canonical definition to state claims against.
-/

/-! ## A302564.P15957653866405188643

`A005408(n+3-A195352(n+3))`
-/

namespace A302564.P15957653866405188643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 ((n + 3 : ℤ) - A195352 (n + 3)).toNat

end

end A302564.P15957653866405188643

/-! ## A302564.P1508103216957362026

`A004273(n+4-A195352(n+3))`
-/

namespace A302564.P1508103216957362026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 ((n + 4 : ℤ) - A195352 (n + 3)).toNat

end

end A302564.P1508103216957362026

/-! ## A302564.P3776508939121147882

`A020742(n)-2*A195352(n+3)`
-/

namespace A302564.P3776508939121147882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 n - 2 * A195352 (n + 3)

end

end A302564.P3776508939121147882

/-! ## A302564.P3854847919007175619

`2*(A020705(n)-A195352(n+3))-1`
-/

namespace A302564.P3854847919007175619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A020705 n - A195352 (n + 3)) - 1

end

end A302564.P3854847919007175619

/-! ## A302564.P9281097693019336038

`A020742(n)-A005843(A195352(n+3))`
-/

namespace A302564.P9281097693019336038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 n - A005843 (A195352 (n + 3)).toNat

end

end A302564.P9281097693019336038

/-! ## A302564.P10879236686249049351

`A317439(A020705(n)-A195352(n+3))`
-/

namespace A302564.P10879236686249049351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (A020705 n - A195352 (n + 3)).toNat

end

end A302564.P10879236686249049351

/-! ## A302564.P15792386687988126559

`A005843(A020705(n)-A195352(n+3))-1`
-/

namespace A302564.P15792386687988126559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A020705 n - A195352 (n + 3)).toNat - 1

end

end A302564.P15792386687988126559

/-! ## A302564.P17283975781097039989

`A014681(2*(A020705(n)-A195352(n+3)))`
-/

namespace A302564.P17283975781097039989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (2 * (A020705 n - A195352 (n + 3))).toNat

end

end A302564.P17283975781097039989

/-!
# A302565: G.f. A(x) satisfies: A(x) = Sum_{n>=0} x^n * A(x)^n * Product_{k=0..n-1} (5*k + 1).

The programs for A302565, there is no canonical definition to state claims against.
-/

/-! ## A302565.P3059376223515558324

`A312451(lcm(n, a(n-1)))-1` with `a(0)=1, a(1)=1`
-/

namespace A302565.P3059376223515558324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A312451 (Int.lcm (n : ℤ) (a (n - 1))) - 1

end

end A302565.P3059376223515558324

/-!
# A302567: a(n) is the number of primes less than the n-th prime that divide the sum of primes up to the n-th prime.

The programs for A302567, there is no canonical definition to state claims against.
-/

/-! ## A302567.P3326980742247801338

`A105783(n+1)-A007814(A328264(n+1))`
-/

namespace A302567.P3326980742247801338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105783 (n + 1) - A007814 (A328264 (n + 1)).toNat

end

end A302567.P3326980742247801338

/-! ## A302567.P10235139283222987239

`A001222(gcd(A002110(n), A007504(n+1)))`
-/

namespace A302567.P10235139283222987239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (A002110 n) (A007504 (n + 1)))

end

end A302567.P10235139283222987239

/-! ## A302567.P10591511159872847067

`A105783(n+1)-A010054(A018149(n))`
-/

namespace A302567.P10591511159872847067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105783 (n + 1) - A010054 (A018149 n).toNat

end

end A302567.P10591511159872847067

/-! ## A302567.P2107693351641490952

`A105783(n+1)-A010054(A089001(n+1)²)`
-/

namespace A302567.P2107693351641490952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105783 (n + 1) - A010054 (A089001 (n + 1) ^ 2).toNat

end

end A302567.P2107693351641490952

/-! ## A302567.P17672236738141358243

`A001222(A132995(n+1))-A010054(A018149(n))`
-/

namespace A302567.P17672236738141358243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A132995 (n + 1)).toNat - A010054 (A018149 n).toNat

end

end A302567.P17672236738141358243

/-!
# A302568: Odd numbers that are either prime or whose prime indices are pairwise coprime.

The programs for A302568, the canonical program `A302568.P3911174277247160827` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302568 has offset 1).

The definition of A302568 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4808 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302568.P1749153209225834745

`filter[A338316(n+2), A008966(#)]`
-/

namespace A302568.P1749153209225834745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338316 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A302568.P1749153209225834745

namespace A302568

/-- `filter[A338316(n+2), A008966(#)]` -/
def P1749153209225834745.Spec : Prop :=
  ∀ n, P1749153209225834745.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P1340814810349301128

`∩[2*n+1, A302798(n+2)]`
-/

namespace A302568.P1340814810349301128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302568.P1340814810349301128

namespace A302568

/-- `∩[2*n+1, A302798(n+2)]` -/
def P1340814810349301128.Spec : Prop :=
  ∀ n, (P1340814810349301128.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P11458237134292285932

`filter[A302798(n+1), A323158(#)]`
-/

namespace A302568.P11458237134292285932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323158 (f1 j).toNat = 1) n)

end

end A302568.P11458237134292285932

namespace A302568

/-- `filter[A302798(n+1), A323158(#)]` -/
def P11458237134292285932.Spec : Prop :=
  ∀ n, P11458237134292285932.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P3886657268567962070

`filter[A302798(n+1), A324908(#)]`
-/

namespace A302568.P3886657268567962070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A302568.P3886657268567962070

namespace A302568

/-- `filter[A302798(n+1), A324908(#)]` -/
def P3886657268567962070.Spec : Prop :=
  ∀ n, P3886657268567962070.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P10126020547456167770

`filter[A302798(n+1), A353638(#)]`
-/

namespace A302568.P10126020547456167770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat = 1) n)

end

end A302568.P10126020547456167770

namespace A302568

/-- `filter[A302798(n+1), A353638(#)]` -/
def P10126020547456167770.Spec : Prop :=
  ∀ n, P10126020547456167770.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P12156438313373103540

`filter[A302798(n+2), A035263(#)]`
-/

namespace A302568.P12156438313373103540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A302568.P12156438313373103540

namespace A302568

/-- `filter[A302798(n+2), A035263(#)]` -/
def P12156438313373103540.Spec : Prop :=
  ∀ n, P12156438313373103540.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P10928344038692988257

`filter[A302798(n+2), A105234(#)]`
-/

namespace A302568.P10928344038692988257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A302568.P10928344038692988257

namespace A302568

/-- `filter[A302798(n+2), A105234(#)]` -/
def P10928344038692988257.Spec : Prop :=
  ∀ n, P10928344038692988257.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P4066957071047778439

`∩[1+2*n, A302569(n+1)]`
-/

namespace A302568.P4066957071047778439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302568.P4066957071047778439

namespace A302568

/-- `∩[1+2*n, A302569(n+1)]` -/
def P4066957071047778439.Spec : Prop :=
  ∀ n, (P4066957071047778439.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P3911174277247160827

`record[A000265(A302569(n+2))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A302568

/-- `record[A000265(A302569(n+2))]` -/
def P3911174277247160827.Spec : Prop :=
  ∀ n, P3911174277247160827.a n = A302568 (n + 1)

theorem P3911174277247160827.correct : P3911174277247160827.Spec := by
  intro n
  simp only [A302568, Nat.add_sub_cancel]

end A302568

/-! ## A302568.P2678327435442705371

`filter[A302569(n+1), A323239(#)]`
-/

namespace A302568.P2678327435442705371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A302568.P2678327435442705371

namespace A302568

/-- `filter[A302569(n+1), A323239(#)]` -/
def P2678327435442705371.Spec : Prop :=
  ∀ n, P2678327435442705371.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P3829993741071130313

`filter[A302569(n+1), A324908(#)]`
-/

namespace A302568.P3829993741071130313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A302568.P3829993741071130313

namespace A302568

/-- `filter[A302569(n+1), A324908(#)]` -/
def P3829993741071130313.Spec : Prop :=
  ∀ n, P3829993741071130313.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P3706069403907605770

`filter[A302569(n+1), A353638(#)]`
-/

namespace A302568.P3706069403907605770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat = 1) n)

end

end A302568.P3706069403907605770

namespace A302568

/-- `filter[A302569(n+1), A353638(#)]` -/
def P3706069403907605770.Spec : Prop :=
  ∀ n, P3706069403907605770.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P6353141852581738977

`∩[A144338(n+1), A338316(n+1)]`
-/

namespace A302568.P6353141852581738977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302568.P6353141852581738977

namespace A302568

/-- `∩[A144338(n+1), A338316(n+1)]` -/
def P6353141852581738977.Spec : Prop :=
  ∀ n, (P6353141852581738977.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P13382296007789681814

`filter[2*n+1, A327407(#)]`
-/

namespace A302568.P13382296007789681814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327407 (f1 j) = 1) n)

end

end A302568.P13382296007789681814

namespace A302568

/-- `filter[2*n+1, A327407(#)]` -/
def P13382296007789681814.Spec : Prop :=
  ∀ n, (P13382296007789681814.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P15950943024534543492

`record[A327512(4*n+6)/2]`
-/

namespace A302568.P15950943024534543492
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327512 (4 * n + 6) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302568.P15950943024534543492

namespace A302568

/-- `record[A327512(4*n+6)/2]` -/
def P15950943024534543492.Spec : Prop :=
  ∀ n, P15950943024534543492.a n = (A302568 (n + 1) : ℚ)

end A302568

/-! ## A302568.P3142020345909858009

`eq[n%2, A290104(n+2)]+2`
-/

namespace A302568.P3142020345909858009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290104 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A302568.P3142020345909858009

namespace A302568

/-- `eq[n%2, A290104(n+2)]+2` -/
def P3142020345909858009.Spec : Prop :=
  ∀ n, (P3142020345909858009.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P12646154134275066985

`eq[-a(n-1), A290104(n+1)]+1` with `a(0)=2, a(1)=0, a(2)=1`
-/

namespace A302568.P12646154134275066985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 1] fun n f1 =>
  -f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A302568.P12646154134275066985

namespace A302568

/-- `eq[-a(n-1), A290104(n+1)]+1` -/
def P12646154134275066985.Spec : Prop :=
  ∀ n, (P12646154134275066985.a n : ℤ) = A302568 (n + 1)

end A302568

/-! ## A302568.P17900054582515927403

`filter[A302569(n+1), A000035(#)]`
-/

namespace A302568.P17900054582515927403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A302568.P17900054582515927403

namespace A302568

/-- `filter[A302569(n+1), A000035(#)]` -/
def P17900054582515927403.Spec : Prop :=
  ∀ n, P17900054582515927403.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P7904029251425225709

`filter[A302569(n+1), A266070(#)]`
-/

namespace A302568.P7904029251425225709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A302568.P7904029251425225709

namespace A302568

/-- `filter[A302569(n+1), A266070(#)]` -/
def P7904029251425225709.Spec : Prop :=
  ∀ n, P7904029251425225709.a n = A302568 (n + 1)

end A302568

/-! ## A302568.P8295813689375700157

`filter[A302798(n+1), A266070(#)]`
-/

namespace A302568.P8295813689375700157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302798 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A302568.P8295813689375700157

namespace A302568

/-- `filter[A302798(n+1), A266070(#)]` -/
def P8295813689375700157.Spec : Prop :=
  ∀ n, P8295813689375700157.a n = A302568 (n + 1)

end A302568

/-!
# A302569: Numbers that are either prime or whose prime indices are pairwise coprime. Heinz numbers of integer partitions with pairwise coprime parts.

The programs for A302569, the canonical program `A302569.P14356734301592771107` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302569 has offset 1).

The definition of A302569 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5370 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302569.P16974999725326669465

`∪[A000040(n+1), A302696(n+2)]`
-/

namespace A302569.P16974999725326669465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302696 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302569.P16974999725326669465

namespace A302569

/-- `∪[A000040(n+1), A302696(n+2)]` -/
def P16974999725326669465.Spec : Prop :=
  ∀ n, (P16974999725326669465.a n : ℤ) = A302569 (n + 1)

end A302569

/-! ## A302569.P2896662315831695566

`filter[A338331(n+2), A353627(#)]`
-/

namespace A302569.P2896662315831695566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338331 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A302569.P2896662315831695566

namespace A302569

/-- `filter[A338331(n+2), A353627(#)]` -/
def P2896662315831695566.Spec : Prop :=
  ∀ n, P2896662315831695566.a n = A302569 (n + 1)

end A302569

/-! ## A302569.P3127022706625243298

`∩[2*n, A302696(n+3)]/2`
-/

namespace A302569.P3127022706625243298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302696 (n + 3)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A302569.P3127022706625243298

namespace A302569

/-- `∩[2*n, A302696(n+3)]/2` -/
def P3127022706625243298.Spec : Prop :=
  ∀ n, P3127022706625243298.a n = (A302569 (n + 1) : ℚ)

end A302569

/-! ## A302569.P8389462712193054735

`record[A327389(n+2)]`
-/

namespace A302569.P8389462712193054735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P8389462712193054735

namespace A302569

/-- `record[A327389(n+2)]` -/
def P8389462712193054735.Spec : Prop :=
  ∀ n, P8389462712193054735.a n = A302569 (n + 1)

end A302569

/-! ## A302569.P14356734301592771107

`eq[1, A290104(2+n)]+2`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A302569

/-- `eq[1, A290104(2+n)]+2` -/
def P14356734301592771107.Spec : Prop :=
  ∀ n, (P14356734301592771107.a n : ℤ) = A302569 (n + 1)

theorem P14356734301592771107.correct : P14356734301592771107.Spec := by
  intro n
  simp only [A302569, Nat.add_sub_cancel]

end A302569

/-! ## A302569.P16543711098461050363

`record[n/a(A290104(n))]` with `a(0)=2, a(1)=1`
-/

namespace A302569.P16543711098461050363
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  (n : ℚ) / f1 (A290104 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P16543711098461050363

namespace A302569

/-- `record[n/a(A290104(n))]` -/
def P16543711098461050363.Spec : Prop :=
  ∀ n, P16543711098461050363.a n = (A302569 (n + 1) : ℚ)

end A302569

/-! ## A302569.P9924534672054871588

`record[A327512(2*(n+2))-(n+2)]`
-/

namespace A302569.P9924534672054871588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327512 (2 * (n + 2)) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P9924534672054871588

namespace A302569

/-- `record[A327512(2*(n+2))-(n+2)]` -/
def P9924534672054871588.Spec : Prop :=
  ∀ n, P9924534672054871588.a n = A302569 (n + 1)

end A302569

/-! ## A302569.P14271812722931251369

`lt[n+2, A327512(2*(n+1))]+1`
-/

namespace A302569.P14271812722931251369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327512 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A302569.P14271812722931251369

namespace A302569

/-- `lt[n+2, A327512(2*(n+1))]+1` -/
def P14271812722931251369.Spec : Prop :=
  ∀ n, (P14271812722931251369.a n : ℤ) = A302569 (n + 1)

end A302569

/-! ## A302569.P14053066406462725236

`record[A327512(A103517(n+1))/2]`
-/

namespace A302569.P14053066406462725236
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327512 (A103517 (n + 1)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P14053066406462725236

namespace A302569

/-- `record[A327512(A103517(n+1))/2]` -/
def P14053066406462725236.Spec : Prop :=
  ∀ n, P14053066406462725236.a n = (A302569 (n + 1) : ℚ)

end A302569

/-! ## A302569.P11245059995963161425

`eq[A003963(n+2), A290103(n+2)]+2`
-/

namespace A302569.P11245059995963161425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A302569.P11245059995963161425

namespace A302569

/-- `eq[A003963(n+2), A290103(n+2)]+2` -/
def P11245059995963161425.Spec : Prop :=
  ∀ n, (P11245059995963161425.a n : ℤ) = A302569 (n + 1)

end A302569

/-! ## A302569.P16066752701371501079

`record[A014682(A327512(A103517(n)))]`
-/

namespace A302569.P16066752701371501079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A327512 (A103517 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P16066752701371501079

namespace A302569

/-- `record[A014682(A327512(A103517(n)))]` -/
def P16066752701371501079.Spec : Prop :=
  ∀ n, P16066752701371501079.a n = A302569 (n + 1)

end A302569

/-! ## A302569.P16144014037357945063

`record[A254667(A078898(A302696(n+1)))]`
-/

namespace A302569.P16144014037357945063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (A078898 (A302696 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P16144014037357945063

namespace A302569

/-- `record[A254667(A078898(A302696(n+1)))]` -/
def P16144014037357945063.Spec : Prop :=
  ∀ n, P16144014037357945063.a n = A302569 (n + 1)

end A302569

/-! ## A302569.P8186905285254608761

`record[A104103(n+1)/A290104(A104103(n+1))]`
-/

namespace A302569.P8186905285254608761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104103 (n + 1) : ℚ) / (A290104 (A104103 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302569.P8186905285254608761

namespace A302569

/-- `record[A104103(n+1)/A290104(A104103(n+1))]` -/
def P8186905285254608761.Spec : Prop :=
  ∀ n, P8186905285254608761.a n = (A302569 (n + 1) : ℚ)

end A302569

/-!
# A302570: Unitary barely abundant numbers: unitary abundant numbers k such that usigma(k)/k < usigma(m)/m for all unitary abundant numbers m < k, where usigma(k) is the sum of the unitary divisors of k (A034448).

The programs for A302570, there is no canonical definition to state claims against.
-/

/-! ## A302570.P5832823009430401920

`A087248(∑[A027751(n+1)^A114725(n)])`
-/

namespace A302570.P5832823009430401920
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027751 (n + 1) : ℚ) ^ (A114725 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087248 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A302570.P5832823009430401920

/-! ## A302570.P12630057856773213272

`A034683(∑[A181144(n)^A378038(n+1)])`
-/

namespace A302570.P12630057856773213272
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181144 n : ℚ) ^ (A378038 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034683 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A302570.P12630057856773213272

/-!
# A302571: Bi-unitary barely abundant numbers: bi-unitary abundant numbers k such that bsigma(k)/k < bsigma(m)/m for all bi-unitary abundant numbers m < k, where bsigma(k) is the sum of the bi-unitary divisors of k (A188999).

The programs for A302571, there is no canonical definition to state claims against.
-/

/-! ## A302571.P6542422723696550964

`A335054(n+1)-A192323(A138526(3*n+1))`
-/

namespace A302571.P6542422723696550964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335054 (n + 1) - A192323 (A138526 (3 * n + 1)).toNat

end

end A302571.P6542422723696550964

/-!
# A302572: Unitary barely deficient numbers: unitary deficient numbers k such that usigma(k)/k > usigma(m)/m for all unitary deficient numbers m < k, where usigma(k) is the sum of the unitary divisors of k (A034448).

The programs for A302572, there is no canonical definition to state claims against.
-/

/-! ## A302572.P17468738754528455379

`lcm(∏{e}[n+1, #+1], A109646(∑[2*n²]))`
-/

namespace A302572.P17468738754528455379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A109646 (∑ j ∈ Finset.range (n + 1), f2 j))

end

end A302572.P17468738754528455379

/-!
# A302574: Primitive unitary abundant numbers (definition 2): unitary abundant numbers (A034683) having no unitary abundant proper unitary divisor.

The programs for A302574, there is no canonical definition to state claims against.
-/

/-! ## A302574.P6843221178081023892

`and(A328328(n+1), A359085(n+1))`
-/

namespace A302574.P6843221178081023892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A328328 (n + 1)) (A359085 (n + 1))

end

end A302574.P6843221178081023892

/-! ## A302574.P10388630069830868814

`A328328(n+1)%A089316(n)`
-/

namespace A302574.P10388630069830868814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328328 (n + 1)) (A089316 n)

end

end A302574.P10388630069830868814

/-! ## A302574.P3308416479473442772

`A175542(A328328(n+1))`
-/

namespace A302574.P3308416479473442772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (A328328 (n + 1)).toNat

end

end A302574.P3308416479473442772

/-! ## A302574.P8874364313504468998

`A328328(A187829(n+1))`
-/

namespace A302574.P8874364313504468998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328328 (A187829 (n + 1)).toNat

end

end A302574.P8874364313504468998

/-! ## A302574.P17932981144867478729

`A328328(A077168(n))`
-/

namespace A302574.P17932981144867478729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328328 (A077168 n).toNat

end

end A302574.P17932981144867478729

/-!
# A302575: Numbers x which are the concatenation of y and the product of the digits of y.

The programs for A302575, there is no canonical definition to state claims against.
-/

/-! ## A302575.P7701089867454096905

`A302801(lt[n*∏{digits}[n, #], 10*n])`
-/

namespace A302575.P7701089867454096905
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302801 (SequenceMachineLib.nth (fun j => f1 j < f3 j) n)

end

end A302575.P7701089867454096905

/-! ## A302575.P6999918125015189064

`record[A302801(n+1)%(48*(n+1))]`
-/

namespace A302575.P6999918125015189064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A302801 (n + 1)) (48 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302575.P6999918125015189064

/-! ## A302575.P7534073782608081760

`A075617(A302801(n+1))`
-/

namespace A302575.P7534073782608081760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075617 (A302801 (n + 1)).toNat

end

end A302575.P7534073782608081760

/-!
# A302576: Numbers k such that k/10 + 1 is a square.

The programs for A302576, the canonical program `A302576.P14598838994082414962` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302576 has offset 1).

The definition of A302576 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302576.P15339165295892906050

`ogf((-10+30x)/(1-3x+3x^2-x^3))`
-/

namespace A302576.P15339165295892906050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-10, 30] [1, -3, 3, -1] n

end

end A302576.P15339165295892906050

namespace A302576

/-- `ogf((-10+30x)/(1-3x+3x^2-x^3))` -/
def P15339165295892906050.Spec : Prop :=
  ∀ n, P15339165295892906050.a n = A302576 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15339165295892906050.correct : P15339165295892906050.Spec := by
  sequence_tactic Tactics.generating_function [A302576] [A302576.P15339165295892906050.a, A302576.P14598838994082414962.a] [] {numerator := [-10, 30], denominator := [1, -3, 3, -1], expansion := "program", features := []}

end A302576

/-! ## A302576.P14598838994082414962

`10*(n+1)*(n-1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302576

/-- `10*(n+1)*(n-1)` -/
def P14598838994082414962.Spec : Prop :=
  ∀ n, P14598838994082414962.a n = A302576 (n + 1)

theorem P14598838994082414962.correct : P14598838994082414962.Spec := by
  intro n
  simp only [A302576, Nat.add_sub_cancel]

end A302576

/-! ## A302576.P12352077009341058196

`A033583(n)-10`
-/

namespace A302576.P12352077009341058196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n - 10

end

end A302576.P12352077009341058196

namespace A302576

/-- `A033583(n)-10` -/
def P12352077009341058196.Spec : Prop :=
  ∀ n, P12352077009341058196.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12352077009341058196.correct : P12352077009341058196.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P12352077009341058196.a, A302576.P14598838994082414962.a] [A033583, A033583.P12285480609414282410.a] {features := []}

end A302576

/-! ## A302576.P2487643734402395730

`10*xor(-n², -1)`
-/

namespace A302576.P2487643734402395730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * Int.xor (-(n ^ 2 : ℤ)) (-1)

end

end A302576.P2487643734402395730

namespace A302576

/-- `10*xor(-n², -1)` -/
def P2487643734402395730.Spec : Prop :=
  ∀ n, P2487643734402395730.a n = A302576 (n + 1)

/-- Found by the tactic `bitwise_constants`. -/
theorem P2487643734402395730.correct : P2487643734402395730.Spec := by
  sequence_tactic Tactics.bitwise_constants [A302576] [A302576.P2487643734402395730.a, A302576.P14598838994082414962.a] []

end A302576

/-! ## A302576.P7063910386095630502

`∑[a(n-1)+20]` with `a(0)=-10`
-/

namespace A302576.P7063910386095630502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-10] fun n f1 =>
  f1 (n - 1) + 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302576.P7063910386095630502

namespace A302576

/-- `∑[a(n-1)+20]` -/
def P7063910386095630502.Spec : Prop :=
  ∀ n, P7063910386095630502.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7063910386095630502.correct : P7063910386095630502.Spec := by
  sequence_tactic Tactics.keepers_merged [A302576] [A302576.P7063910386095630502.f1, A302576.P7063910386095630502.a, A302576.P14598838994082414962.a] []

end A302576

/-! ## A302576.P6406082432218674368

`∑{#}[4, (n²-1)*#]`
-/

namespace A302576.P6406082432218674368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n ^ 2 : ℤ) - 1) * (k : ℤ)

end

end A302576.P6406082432218674368

namespace A302576

/-- `∑{#}[4, (n²-1)*#]` -/
def P6406082432218674368.Spec : Prop :=
  ∀ n, P6406082432218674368.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6406082432218674368.correct : P6406082432218674368.Spec := by
  sequence_tactic Tactics.keepers_merged [A302576] [A302576.P6406082432218674368.f1, A302576.P6406082432218674368.a, A302576.P14598838994082414962.a] []

end A302576

/-! ## A302576.P4237612077974252521

`∑[5*or(2, 4*(n-1))]`
-/

namespace A302576.P4237612077974252521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * Int.lor 2 (4 * ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302576.P4237612077974252521

namespace A302576

/-- `∑[5*or(2, 4*(n-1))]` -/
def P4237612077974252521.Spec : Prop :=
  ∀ n, P4237612077974252521.a n = A302576 (n + 1)

end A302576

/-! ## A302576.P10836397113916722152

`∑[5*xor(2, 4*(n-1))]`
-/

namespace A302576.P10836397113916722152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * Int.xor 2 (4 * ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302576.P10836397113916722152

namespace A302576

/-- `∑[5*xor(2, 4*(n-1))]` -/
def P10836397113916722152.Spec : Prop :=
  ∀ n, P10836397113916722152.a n = A302576 (n + 1)

end A302576

/-! ## A302576.P7927622896564285776

`-(5*∑[a(n-1)-4])` with `a(0)=2`
-/

namespace A302576.P7927622896564285776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(5 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A302576.P7927622896564285776

namespace A302576

/-- `-(5*∑[a(n-1)-4])` -/
def P7927622896564285776.Spec : Prop :=
  ∀ n, P7927622896564285776.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7927622896564285776.correct : P7927622896564285776.Spec := by
  sequence_tactic Tactics.keepers_merged [A302576] [A302576.P7927622896564285776.f1, A302576.P7927622896564285776.a, A302576.P14598838994082414962.a] []

end A302576

/-! ## A302576.P2897964517318354771

`5*(∑[n]-∑[a(n-1)-3])` with `a(0)=2`
-/

namespace A302576.P2897964517318354771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j)

end

end A302576.P2897964517318354771

namespace A302576

/-- `5*(∑[n]-∑[a(n-1)-3])` -/
def P2897964517318354771.Spec : Prop :=
  ∀ n, P2897964517318354771.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2897964517318354771.correct : P2897964517318354771.Spec := by
  sequence_tactic Tactics.keepers_merged [A302576] [A302576.P2897964517318354771.f1, A302576.P2897964517318354771.f2, A302576.P2897964517318354771.a, A302576.P14598838994082414962.a] []

end A302576

/-! ## A302576.P9652157756253958084

`A158187(n)-11`
-/

namespace A302576.P9652157756253958084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158187 n - 11

end

end A302576.P9652157756253958084

namespace A302576

/-- `A158187(n)-11` -/
def P9652157756253958084.Spec : Prop :=
  ∀ n, P9652157756253958084.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9652157756253958084.correct : P9652157756253958084.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P9652157756253958084.a, A302576.P14598838994082414962.a] [A158187, A158187.P2080251887677523797.a] {features := []}

end A302576

/-! ## A302576.P13380817772295394486

`A061722(n)-17`
-/

namespace A302576.P13380817772295394486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061722 n - 17

end

end A302576.P13380817772295394486

namespace A302576

/-- `A061722(n)-17` -/
def P13380817772295394486.Spec : Prop :=
  ∀ n, P13380817772295394486.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13380817772295394486.correct : P13380817772295394486.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P13380817772295394486.a, A302576.P14598838994082414962.a] [A061722, A061722.P13309740242087995941.a] {features := []}

end A302576

/-! ## A302576.P7745077410435429606

`∑[10*(Δ[A000290(n)]-2)]`
-/

namespace A302576.P7745077410435429606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (f2 (n + 1) - f2 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302576.P7745077410435429606

namespace A302576

/-- `∑[10*(Δ[A000290(n)]-2)]` -/
def P7745077410435429606.Spec : Prop :=
  ∀ n, P7745077410435429606.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7745077410435429606.correct : P7745077410435429606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302576] [A302576.P7745077410435429606.f2, A302576.P7745077410435429606.f1, A302576.P7745077410435429606.a, A302576.P14598838994082414962.a] [A000290, A000290.P12206242496348924484.a]

end A302576

/-! ## A302576.P16910693991573743746

`A033584(n)-A114948(n)`
-/

namespace A302576.P16910693991573743746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n - A114948 n

end

end A302576.P16910693991573743746

namespace A302576

/-- `A033584(n)-A114948(n)` -/
def P16910693991573743746.Spec : Prop :=
  ∀ n, P16910693991573743746.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16910693991573743746.correct : P16910693991573743746.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P16910693991573743746.a, A302576.P14598838994082414962.a] [A033584, A033584.P5749212620470657919.a, A114948, A114948.P8057033753902309042.a] {features := []}

end A302576

/-! ## A302576.P5364031819070036314

`A135453(n)-A255845(n)`
-/

namespace A302576.P5364031819070036314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135453 n - A255845 n

end

end A302576.P5364031819070036314

namespace A302576

/-- `A135453(n)-A255845(n)` -/
def P5364031819070036314.Spec : Prop :=
  ∀ n, P5364031819070036314.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5364031819070036314.correct : P5364031819070036314.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P5364031819070036314.a, A302576.P14598838994082414962.a] [A135453, A135453.P11012822800042862878.a, A255845, A255845.P11291727531540105328.a] {features := []}

end A302576

/-! ## A302576.P8088801536464726308

`A123296(n)-A269457(n)`
-/

namespace A302576.P8088801536464726308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123296 n - A269457 n

end

end A302576.P8088801536464726308

namespace A302576

/-- `A123296(n)-A269457(n)` -/
def P8088801536464726308.Spec : Prop :=
  ∀ n, P8088801536464726308.a n = A302576 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8088801536464726308.correct : P8088801536464726308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302576] [A302576.P8088801536464726308.a, A302576.P14598838994082414962.a] [A123296, A123296.P3183563357623769502.a, A269457, A269457.P16808935252261852584.a]

end A302576

/-! ## A302576.P15050538397548014081

`A158463(n)-A339048(n)`
-/

namespace A302576.P15050538397548014081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158463 n - A339048 n

end

end A302576.P15050538397548014081

namespace A302576

/-- `A158463(n)-A339048(n)` -/
def P15050538397548014081.Spec : Prop :=
  ∀ n, P15050538397548014081.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15050538397548014081.correct : P15050538397548014081.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P15050538397548014081.a, A302576.P14598838994082414962.a] [A158463, A158463.P7007655217700314725.a, A339048, A339048.P5604124551697449156.a] {features := []}

end A302576

/-! ## A302576.P8509076552375740885

`A167585(n+1)-A153037(n)`
-/

namespace A302576.P8509076552375740885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167585 (n + 1) - A153037 n

end

end A302576.P8509076552375740885

namespace A302576

/-- `A167585(n+1)-A153037(n)` -/
def P8509076552375740885.Spec : Prop :=
  ∀ n, P8509076552375740885.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8509076552375740885.correct : P8509076552375740885.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P8509076552375740885.a, A302576.P14598838994082414962.a] [A153037, A153037.P14905897567203439016.a, A167585, A167585.P8051939130285331233.a] {features := []}

end A302576

/-! ## A302576.P10028182387521823535

`A173309(n)-A154517(n+1)`
-/

namespace A302576.P10028182387521823535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173309 n - A154517 (n + 1)

end

end A302576.P10028182387521823535

namespace A302576

/-- `A173309(n)-A154517(n+1)` -/
def P10028182387521823535.Spec : Prop :=
  ∀ n, P10028182387521823535.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10028182387521823535.correct : P10028182387521823535.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P10028182387521823535.a, A302576.P14598838994082414962.a] [A154517, A154517.P15464551116636173993.a, A173309, A173309.P14730977432803289593.a] {features := []}

end A302576

/-! ## A302576.P1641896641730125361

`A195318(n+1)-A154106(n)`
-/

namespace A302576.P1641896641730125361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195318 (n + 1) - A154106 n

end

end A302576.P1641896641730125361

namespace A302576

/-- `A195318(n+1)-A154106(n)` -/
def P1641896641730125361.Spec : Prop :=
  ∀ n, P1641896641730125361.a n = A302576 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1641896641730125361.correct : P1641896641730125361.Spec := by
  sequence_tactic Tactics.unfold_references [A302576] [A302576.P1641896641730125361.a, A302576.P14598838994082414962.a] [A154106, A154106.P16112730020414109564.a, A195318, A195318.P17226037302329081485.a] {features := []}

end A302576

/-!
# A302578: Numbers N such that N modulo N's digitsum is a substring of N.

The programs for A302578, there is no canonical definition to state claims against.
-/

/-! ## A302578.P10184305614784671598

`A175266(A175275(n+1))+A131391(n+1)`
-/

namespace A302578.P10184305614784671598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175266 (A175275 (n + 1)).toNat + A131391 (n + 1)

end

end A302578.P10184305614784671598

/-!
# A302580: Numbers k such that the coefficient of x^k in the expansion of Ramanujan's function R(x) = Sum_{i>=0} x^(i*(i+1)/2)/Product_{j=1..i} (1 + x^j) is zero.

The programs for A302580, there is no canonical definition to state claims against.
-/

/-! ## A302580.P3988253618045201221

`eq[0, A003406(n)]`
-/

namespace A302580.P3988253618045201221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003406 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A302580.P3988253618045201221

/-! ## A302580.P3783717017469214188

`lt[abs(A003406(and(n, n))), 1]`
-/

namespace A302580.P3783717017469214188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A003406 (Nat.land n n)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P3783717017469214188

/-! ## A302580.P10881827722499601276

`lt[abs(A003406(n+1)), 1]+1`
-/

namespace A302580.P10881827722499601276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A003406 (n + 1)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A302580.P10881827722499601276

/-! ## A302580.P11375048249435564188

`lt[abs(A003406(2*n-n)), 1]`
-/

namespace A302580.P11375048249435564188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A003406 (2 * n - n)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P11375048249435564188

/-! ## A302580.P7200698061847045383

`lt[0, A033886(abs(A003406(n)))]`
-/

namespace A302580.P7200698061847045383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033886 |A003406 n|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A302580.P7200698061847045383

/-! ## A302580.P9675944010266163627

`lt[A000225(abs(A003406(n))), 1]`
-/

namespace A302580.P9675944010266163627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 |A003406 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P9675944010266163627

/-! ## A302580.P4250432613026052373

`lt[A057427(abs(A003406(n))), 1]`
-/

namespace A302580.P4250432613026052373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 |A003406 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P4250432613026052373

/-! ## A302580.P13473576131324618400

`lt[A067659(abs(A003406(n))), 1]`
-/

namespace A302580.P13473576131324618400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 |A003406 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P13473576131324618400

/-! ## A302580.P877138451704828476

`lt[A036469(abs(A003406(n))), 2]`
-/

namespace A302580.P877138451704828476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036469 |A003406 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302580.P877138451704828476

/-!
# A302581: a(n) = n! * [x^n] -exp(-n*x)*log(1 - x).

The programs for A302581, there is no canonical definition to state claims against.
-/

/-! ## A302581.P5950611614074351260

`A000003(A104087(n))-A151374(n)`
-/

namespace A302581.P5950611614074351260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000003 (A104087 n).toNat - A151374 n

end

end A302581.P5950611614074351260

/-!
# A302582: a(n) = n! * [x^n] log(1 + x)/(1 - x)^n.

The programs for A302582, there is no canonical definition to state claims against.
-/

/-! ## A302582.P9591148190325833748

`A051712(∑[A114531(n)])`
-/

namespace A302582.P9591148190325833748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051712 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A302582.P9591148190325833748

/-!
# A302583: a(n) = ((n + 1)^n - (n - 1)^n)/2.

The programs for A302583, the canonical program `A302583.P1962846669706883234` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302583 has offset 0).

The definition of A302583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A302583.P1962846669706883234

`((n+1)^n-(n-1)^n)/2`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302583

/-- `((n+1)^n-(n-1)^n)/2` -/
def P1962846669706883234.Spec : Prop :=
  ∀ n, P1962846669706883234.a n = (A302583 n : ℚ)

end A302583

/-! ## A302583.P5208317940668387581

`(1+n)^n-A062024(n)`
-/

namespace A302583.P5208317940668387581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ n : ℤ) - A062024 n

end

end A302583.P5208317940668387581

namespace A302583

/-- `(1+n)^n-A062024(n)` -/
def P5208317940668387581.Spec : Prop :=
  ∀ n, P5208317940668387581.a n = A302583 n

end A302583

/-! ## A302583.P17593941827929696286

`A062024(n)-A065440(n)`
-/

namespace A302583.P17593941827929696286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062024 n - A065440 n

end

end A302583.P17593941827929696286

namespace A302583

/-- `A062024(n)-A065440(n)` -/
def P17593941827929696286.Spec : Prop :=
  ∀ n, P17593941827929696286.a n = A302583 n

end A302583

/-! ## A302583.P1039732181265179667

`A102728(∑[4*n])`
-/

namespace A302583.P1039732181265179667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102728 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A302583.P1039732181265179667

namespace A302583

/-- `A102728(∑[4*n])` -/
def P1039732181265179667.Spec : Prop :=
  ∀ n, P1039732181265179667.a n = A302583 n

end A302583

/-!
# A302584: a(n) = n! * [x^n] exp(n*x)/cos(x).

The programs for A302584, there is no canonical definition to state claims against.
-/

/-! ## A302584.P8722135796747856345

`A292976(n)-A302586(n)`
-/

namespace A302584.P8722135796747856345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292976 n - A302586 n

end

end A302584.P8722135796747856345

/-! ## A302584.P369981879054939357

`A292975(∑[4*n])-A302586(n)`
-/

namespace A302584.P369981879054939357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292975 (∑ j ∈ Finset.range (n + 1), f1 j) - A302586 n

end

end A302584.P369981879054939357

/-! ## A302584.P11493715912260712174

`A292976(n)+A057428(n)*A302586(n)`
-/

namespace A302584.P11493715912260712174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292976 n + A057428 n * A302586 n

end

end A302584.P11493715912260712174

/-! ## A302584.P3245334634572039134

`record[A003982(n)*A292975(n)]-A302586(n)`
-/

namespace A302584.P3245334634572039134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A292975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A302586 n

end

end A302584.P3245334634572039134

/-!
# A302585: a(n) = n! * [x^n] exp(n*x)/cosh(x).

The programs for A302585, there is no canonical definition to state claims against.
-/

/-! ## A302585.P7588460134811081173

`A247498(∑[4*n])`
-/

namespace A302585.P7588460134811081173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247498 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A302585.P7588460134811081173

/-! ## A302585.P2561043792870145961

`∑[A300763((n+1)^n)]-n`
-/

namespace A302585.P2561043792870145961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300763 ((n + 1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A302585.P2561043792870145961

/-!
# A302586: a(n) = n! * [x^n] exp(n*x)*tan(x).

The programs for A302586, there is no canonical definition to state claims against.
-/

/-! ## A302586.P1729977085966133926

`A292976(n)-A302584(n)`
-/

namespace A302586.P1729977085966133926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292976 n - A302584 n

end

end A302586.P1729977085966133926

/-! ## A302586.P7265057054277843294

`A292975(∑[4*n])-A302584(n)`
-/

namespace A302586.P7265057054277843294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292975 (∑ j ∈ Finset.range (n + 1), f1 j) - A302584 n

end

end A302586.P7265057054277843294

/-! ## A302586.P11689325125920330671

`record[A003982(n)*A292975(n)]-A302584(n)`
-/

namespace A302586.P11689325125920330671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A292975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A302584 n

end

end A302586.P11689325125920330671

/-!
# A302587: a(n) = n! * [x^n] exp(n*x)*tanh(x).

The programs for A302587, there is no canonical definition to state claims against.
-/

/-! ## A302587.P17175186987710295731

`A042948(A277463(n))`
-/

namespace A302587.P17175186987710295731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 (A277463 n).toNat

end

end A302587.P17175186987710295731

/-! ## A302587.P14426567011119575276

`A102728(n)+A004273(A277463(n))`
-/

namespace A302587.P14426567011119575276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102728 n + A004273 (A277463 n).toNat

end

end A302587.P14426567011119575276

/-!
# A302588: a(n) = a(n-3) + 7*(n-2), a(0)=1, a(1)=2, a(2)=4.

The programs for A302588, the canonical program `A302588.P13087716869761217453` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302588 has offset 0).

The definition of A302588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-3)+7*(n-2)` (program `A302588.P13087716869761217453`, by `A302588.P13087716869761217453.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A302588.P13087716869761217453

`a(n-3)+7*(n-2)` with `a(0)=1, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A302588

/-- `a(n-3)+7*(n-2)` -/
def P13087716869761217453.Spec : Prop :=
  ∀ n, P13087716869761217453.a n = A302588 n

theorem P13087716869761217453.correct : P13087716869761217453.Spec := by
  intro n
  simp only [A302588]

end A302588

/-! ## A302588.P17851617222189571950

`A069705(n)+7*A130518(n)`
-/

namespace A302588.P17851617222189571950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069705 n + 7 * A130518 n

end

end A302588.P17851617222189571950

namespace A302588

/-- `A069705(n)+7*A130518(n)` -/
def P17851617222189571950.Spec : Prop :=
  ∀ n, P17851617222189571950.a n = A302588 n

end A302588

/-! ## A302588.P6712057442364499689

`∑[ceil(∑[2^((n-2)%3)])]`
-/

namespace A302588.P6712057442364499689
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (Int.tmod ((n : ℤ) - 2) 3 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f2 j⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P6712057442364499689

namespace A302588

/-- `∑[ceil(∑[2^((n-2)%3)])]` -/
def P6712057442364499689.Spec : Prop :=
  ∀ n, P6712057442364499689.a n = A302588 n

end A302588

/-! ## A302588.P6505623637676004681

`∑[7+a(n-3)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A302588.P6505623637676004681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4] fun n f1 =>
  7 + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P6505623637676004681

namespace A302588

/-- `∑[7+a(n-3)]` -/
def P6505623637676004681.Spec : Prop :=
  ∀ n, (P6505623637676004681.a n : ℤ) = A302588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6505623637676004681.correct : P6505623637676004681.Spec := by
  sequence_tactic Tactics.keepers_merged [A302588] [A302588.P6505623637676004681.f1, A302588.P6505623637676004681.a, A302588.P13087716869761217453.a] []

end A302588

/-! ## A302588.P10083274440035274639

`∑[∑[gcd(4, a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A302588.P10083274440035274639
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f2 =>
  Nat.gcd 4 (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P10083274440035274639

namespace A302588

/-- `∑[∑[gcd(4, a(n-3))]]` -/
def P10083274440035274639.Spec : Prop :=
  ∀ n, (P10083274440035274639.a n : ℤ) = A302588 n

end A302588

/-! ## A302588.P3950232176628341619

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A302588.P3950232176628341619
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2, 4] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P3950232176628341619

namespace A302588

/-- `∑[∑[floor(a(n-3))]]` -/
def P3950232176628341619.Spec : Prop :=
  ∀ n, (P3950232176628341619.a n : ℤ) = A302588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3950232176628341619.correct : P3950232176628341619.Spec := by
  sequence_tactic Tactics.keepers_merged [A302588] [A302588.P3950232176628341619.f2, A302588.P3950232176628341619.f1, A302588.P3950232176628341619.a, A302588.P13087716869761217453.a] []

end A302588

/-! ## A302588.P16238263376251702574

`∑[∑[2^(a(n-1)%4)]]` with `a(0)=1, a(1)=0`
-/

namespace A302588.P16238263376251702574
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  2 ^ (f2 (n - 1) % 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P16238263376251702574

namespace A302588

/-- `∑[∑[2^(a(n-1)%4)]]` -/
def P16238263376251702574.Spec : Prop :=
  ∀ n, (P16238263376251702574.a n : ℤ) = A302588 n

end A302588

/-! ## A302588.P13433027146372299148

`∑[ogf((1+x^2+x^3+4x^4)/(1-x-x^3+x^4))]`
-/

namespace A302588.P13433027146372299148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 1, 4] [1, -1, 0, -1, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A302588.P13433027146372299148

namespace A302588

/-- `∑[ogf((1+x^2+x^3+4x^4)/(1-x-x^3+x^4))]` -/
def P13433027146372299148.Spec : Prop :=
  ∀ n, P13433027146372299148.a n = A302588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13433027146372299148.correct : P13433027146372299148.Spec := by
  sequence_tactic Tactics.keepers_merged [A302588] [A302588.P13433027146372299148.f1, A302588.P13433027146372299148.a, A302588.P13087716869761217453.a] []

end A302588

/-! ## A302588.P10293404418725023267

`A047350(n)+a(n-1)` with `a(0)=1`
-/

namespace A302588.P10293404418725023267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A047350 n + a (n - 1)

end

end A302588.P10293404418725023267

namespace A302588

/-- `A047350(n)+a(n-1)` -/
def P10293404418725023267.Spec : Prop :=
  ∀ n, P10293404418725023267.a n = A302588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10293404418725023267.correct : P10293404418725023267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302588] [A302588.P10293404418725023267.a, A302588.P13087716869761217453.a] [A047350, A047350.P10128043703620444739.a]

end A302588

/-! ## A302588.P15132250925110055459

`∑[A047321(n+1)]-4*n`
-/

namespace A302588.P15132250925110055459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047321 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (4 * n : ℤ)

end

end A302588.P15132250925110055459

namespace A302588

/-- `∑[A047321(n+1)]-4*n` -/
def P15132250925110055459.Spec : Prop :=
  ∀ n, P15132250925110055459.a n = A302588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15132250925110055459.correct : P15132250925110055459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302588] [A302588.P15132250925110055459.f1, A302588.P15132250925110055459.a, A302588.P13087716869761217453.a] [A047321, A047321.P4063445747886517755.a]

end A302588

/-! ## A302588.P12881754837692703197

`A397980(n)+A168053(n)`
-/

namespace A302588.P12881754837692703197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397980 n + A168053 n

end

end A302588.P12881754837692703197

namespace A302588

/-- `A397980(n)+A168053(n)` -/
def P12881754837692703197.Spec : Prop :=
  ∀ n, P12881754837692703197.a n = A302588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12881754837692703197.correct : P12881754837692703197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302588] [A302588.P12881754837692703197.a, A302588.P13087716869761217453.a] [A168053, A168053.P1091759261954838925.a, A397980, A397980.P11192333638417042657.a]

end A302588

/-! ## A302588.P3578401367835349071

`A211004(n+1)+A109340(n)`
-/

namespace A302588.P3578401367835349071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211004 (n + 1) + A109340 n

end

end A302588.P3578401367835349071

namespace A302588

/-- `A211004(n+1)+A109340(n)` -/
def P3578401367835349071.Spec : Prop :=
  ∀ n, P3578401367835349071.a n = A302588 n

end A302588

/-! ## A302588.P13240181463973971397

`∑[A047350(n+1)]-A047357(n+1)`
-/

namespace A302588.P13240181463973971397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A047357 (n + 1)

end

end A302588.P13240181463973971397

namespace A302588

/-- `∑[A047350(n+1)]-A047357(n+1)` -/
def P13240181463973971397.Spec : Prop :=
  ∀ n, P13240181463973971397.a n = A302588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13240181463973971397.correct : P13240181463973971397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302588] [A302588.P13240181463973971397.f1, A302588.P13240181463973971397.a, A302588.P13087716869761217453.a] [A047350, A047350.P10128043703620444739.a, A047357, A047357.P4875298562657142387.a]

end A302588

/-! ## A302588.P4936952541300014432

`A109340(n)+A001840(n+1)`
-/

namespace A302588.P4936952541300014432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109340 n + A001840 (n + 1)

end

end A302588.P4936952541300014432

namespace A302588

/-- `A109340(n)+A001840(n+1)` -/
def P4936952541300014432.Spec : Prop :=
  ∀ n, P4936952541300014432.a n = A302588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4936952541300014432.correct : P4936952541300014432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302588] [A302588.P4936952541300014432.a, A302588.P13087716869761217453.a] [A001840, A001840.P3786168868741047916.a, A109340, A109340.P4405614712542137968.a]

end A302588

/-! ## A302588.P3049285231626938353

`A001840(n+1)+A105770(n)-A047240(n+2)`
-/

namespace A302588.P3049285231626938353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (n + 1) + (A105770 n - A047240 (n + 2))

end

end A302588.P3049285231626938353

namespace A302588

/-- `A001840(n+1)+A105770(n)-A047240(n+2)` -/
def P3049285231626938353.Spec : Prop :=
  ∀ n, P3049285231626938353.a n = A302588 n

end A302588

/-!
# A302590: Squarefree numbers whose prime indices are prime numbers.

The programs for A302590, the canonical program `A302590.P4590414814496422150` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302590 has offset 1).

The definition of A302590 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6406 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302590.P4590414814496422150

`∩[A076610(n+1), A302539(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A302590

/-- `∩[A076610(n+1), A302539(n+1)]` -/
def P4590414814496422150.Spec : Prop :=
  ∀ n, (P4590414814496422150.a n : ℤ) = A302590 (n + 1)

theorem P4590414814496422150.correct : P4590414814496422150.Spec := by
  intro n
  simp only [A302590, Nat.add_sub_cancel]

end A302590

/-! ## A302590.P14574701388848600220

`∩[A076610(n+1), A291686(n+1)]`
-/

namespace A302590.P14574701388848600220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P14574701388848600220

namespace A302590

/-- `∩[A076610(n+1), A291686(n+1)]` -/
def P14574701388848600220.Spec : Prop :=
  ∀ n, (P14574701388848600220.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P15617552788240192518

`∩[A076610(n+1), A322531(n+1)]`
-/

namespace A302590.P15617552788240192518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P15617552788240192518

namespace A302590

/-- `∩[A076610(n+1), A322531(n+1)]` -/
def P15617552788240192518.Spec : Prop :=
  ∀ n, (P15617552788240192518.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P447331393561261010

`∩[A076610(n+1), A322833(n+1)]`
-/

namespace A302590.P447331393561261010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322833 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P447331393561261010

namespace A302590

/-- `∩[A076610(n+1), A322833(n+1)]` -/
def P447331393561261010.Spec : Prop :=
  ∀ n, (P447331393561261010.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P13997519676302489333

`∩[2*n+1, A291686(n+1)]`
-/

namespace A302590.P13997519676302489333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P13997519676302489333

namespace A302590

/-- `∩[2*n+1, A291686(n+1)]` -/
def P13997519676302489333.Spec : Prop :=
  ∀ n, (P13997519676302489333.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P1238249354974266405

`∩[2*n+1, A302539(n+1)]`
-/

namespace A302590.P1238249354974266405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P1238249354974266405

namespace A302590

/-- `∩[2*n+1, A302539(n+1)]` -/
def P1238249354974266405.Spec : Prop :=
  ∀ n, (P1238249354974266405.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P13054102945653303525

`∩[2*n+1, A353395(n+1)]`
-/

namespace A302590.P13054102945653303525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P13054102945653303525

namespace A302590

/-- `∩[2*n+1, A353395(n+1)]` -/
def P13054102945653303525.Spec : Prop :=
  ∀ n, (P13054102945653303525.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P9850577779275459334

`record[A007913(A076610(1+n))]`
-/

namespace A302590.P9850577779275459334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A076610 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302590.P9850577779275459334

namespace A302590

/-- `record[A007913(A076610(1+n))]` -/
def P9850577779275459334.Spec : Prop :=
  ∀ n, P9850577779275459334.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P14301422453067657221

`record[A007947(A076610(n+1))]`
-/

namespace A302590.P14301422453067657221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A076610 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302590.P14301422453067657221

namespace A302590

/-- `record[A007947(A076610(n+1))]` -/
def P14301422453067657221.Spec : Prop :=
  ∀ n, P14301422453067657221.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P6385321493687854086

`filter[A076610(n+1), A008966(#)]`
-/

namespace A302590.P6385321493687854086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A302590.P6385321493687854086

namespace A302590

/-- `filter[A076610(n+1), A008966(#)]` -/
def P6385321493687854086.Spec : Prop :=
  ∀ n, P6385321493687854086.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P3693098626135941866

`filter[A076610(n+1), A359590(#)]`
-/

namespace A302590.P3693098626135941866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A302590.P3693098626135941866

namespace A302590

/-- `filter[A076610(n+1), A359590(#)]` -/
def P3693098626135941866.Spec : Prop :=
  ∀ n, P3693098626135941866.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P10682624403387609174

`filter[A076610(n+1), A359592(#)]`
-/

namespace A302590.P10682624403387609174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359592 (f1 j).toNat = 1) n)

end

end A302590.P10682624403387609174

namespace A302590

/-- `filter[A076610(n+1), A359592(#)]` -/
def P10682624403387609174.Spec : Prop :=
  ∀ n, P10682624403387609174.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P718924793707725033

`filter[A076610(n+1), A359834(#)]`
-/

namespace A302590.P718924793707725033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359834 (f1 j).toNat = 1) n)

end

end A302590.P718924793707725033

namespace A302590

/-- `filter[A076610(n+1), A359834(#)]` -/
def P718924793707725033.Spec : Prop :=
  ∀ n, P718924793707725033.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P11506629901252045224

`filter[A302539(n+1), A322980(#)]`
-/

namespace A302590.P11506629901252045224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A302590.P11506629901252045224

namespace A302590

/-- `filter[A302539(n+1), A322980(#)]` -/
def P11506629901252045224.Spec : Prop :=
  ∀ n, P11506629901252045224.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P3725212380000078543

`filter[A302539(n+1), A359590(#)]`
-/

namespace A302590.P3725212380000078543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A302590.P3725212380000078543

namespace A302590

/-- `filter[A302539(n+1), A359590(#)]` -/
def P3725212380000078543.Spec : Prop :=
  ∀ n, P3725212380000078543.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P9598343439560789437

`filter[A302539(n+1), A359592(#)]`
-/

namespace A302590.P9598343439560789437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359592 (f1 j).toNat = 1) n)

end

end A302590.P9598343439560789437

namespace A302590

/-- `filter[A302539(n+1), A359592(#)]` -/
def P9598343439560789437.Spec : Prop :=
  ∀ n, P9598343439560789437.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P8917455583377110471

`filter[A302539(n+1), A373157(#)]`
-/

namespace A302590.P8917455583377110471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373157 (f1 j).toNat = 1) n)

end

end A302590.P8917455583377110471

namespace A302590

/-- `filter[A302539(n+1), A373157(#)]` -/
def P8917455583377110471.Spec : Prop :=
  ∀ n, P8917455583377110471.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P14391356993195569335

`filter[A302539(n+1), A379952(#)]`
-/

namespace A302590.P14391356993195569335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A302590.P14391356993195569335

namespace A302590

/-- `filter[A302539(n+1), A379952(#)]` -/
def P14391356993195569335.Spec : Prop :=
  ∀ n, P14391356993195569335.a n = A302590 (n + 1)

end A302590

/-! ## A302590.P8245236609190055757

`∩[A005117(n+1), A076610(n+1)]`
-/

namespace A302590.P8245236609190055757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P8245236609190055757

namespace A302590

/-- `∩[A005117(n+1), A076610(n+1)]` -/
def P8245236609190055757.Spec : Prop :=
  ∀ n, (P8245236609190055757.a n : ℤ) = A302590 (n + 1)

end A302590

/-! ## A302590.P1834566716088851421

`∩[A076610(n+1), A302521(n+1)]`
-/

namespace A302590.P1834566716088851421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302521 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302590.P1834566716088851421

namespace A302590

/-- `∩[A076610(n+1), A302521(n+1)]` -/
def P1834566716088851421.Spec : Prop :=
  ∀ n, (P1834566716088851421.a n : ℤ) = A302590 (n + 1)

end A302590

/-!
# A302591: One, powers of 2, and prime numbers of squarefree index.

The programs for A302591, the canonical program `A302591.P8686150023159748788` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302591 has offset 1).

The definition of A302591 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302591.P8686150023159748788

`∪[A000079(n), A302491(n+1)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A302591

/-- `∪[A000079(n), A302491(n+1)]` -/
def P8686150023159748788.Spec : Prop :=
  ∀ n, (P8686150023159748788.a n : ℤ) = A302591 (n + 1)

theorem P8686150023159748788.correct : P8686150023159748788.Spec := by
  intro n
  simp only [A302591, Nat.add_sub_cancel]

end A302591

/-! ## A302591.P3489774043907288877

`∪[A302491(1+n), A302592(n+1)]`
-/

namespace A302591.P3489774043907288877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302491 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302592 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302591.P3489774043907288877

namespace A302591

/-- `∪[A302491(1+n), A302592(n+1)]` -/
def P3489774043907288877.Spec : Prop :=
  ∀ n, (P3489774043907288877.a n : ℤ) = A302591 (n + 1)

end A302591

/-! ## A302591.P7697836398389739249

`∪[2^n, A000040(A005117(n+1))]`
-/

namespace A302591.P7697836398389739249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A005117 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302591.P7697836398389739249

namespace A302591

/-- `∪[2^n, A000040(A005117(n+1))]` -/
def P7697836398389739249.Spec : Prop :=
  ∀ n, (P7697836398389739249.a n : ℤ) = A302591 (n + 1)

end A302591

/-! ## A302591.P3470424445727832980

`∪[A000040(A005117(n+1)), A000079(n)]`
-/

namespace A302591.P3470424445727832980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A005117 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302591.P3470424445727832980

namespace A302591

/-- `∪[A000040(A005117(n+1)), A000079(n)]` -/
def P3470424445727832980.Spec : Prop :=
  ∀ n, (P3470424445727832980.a n : ℤ) = A302591 (n + 1)

end A302591

/-! ## A302591.P2196538923318578844

`∪[A000040(A005117(n+1)), A046055(n+1)]`
-/

namespace A302591.P2196538923318578844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A005117 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302591.P2196538923318578844

namespace A302591

/-- `∪[A000040(A005117(n+1)), A046055(n+1)]` -/
def P2196538923318578844.Spec : Prop :=
  ∀ n, (P2196538923318578844.a n : ℤ) = A302591 (n + 1)

end A302591

/-! ## A302591.P1092278439967635380

`filter[A322531(n+1), A354923(#)]`
-/

namespace A302591.P1092278439967635380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354923 (f1 j).toNat = 1) n)

end

end A302591.P1092278439967635380

namespace A302591

/-- `filter[A322531(n+1), A354923(#)]` -/
def P1092278439967635380.Spec : Prop :=
  ∀ n, P1092278439967635380.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P11210001204977287395

`filter[A322531(n+1), A354924(#)]`
-/

namespace A302591.P11210001204977287395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354924 (f1 j).toNat = 1) n)

end

end A302591.P11210001204977287395

namespace A302591

/-- `filter[A322531(n+1), A354924(#)]` -/
def P11210001204977287395.Spec : Prop :=
  ∀ n, P11210001204977287395.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P11793871256647770625

`filter[A322531(n+1), A091862(#)]`
-/

namespace A302591.P11793871256647770625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A091862 (f1 j).toNat = 1) n)

end

end A302591.P11793871256647770625

namespace A302591

/-- `filter[A322531(n+1), A091862(#)]` -/
def P11793871256647770625.Spec : Prop :=
  ∀ n, P11793871256647770625.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P4429511844556444340

`filter[A322531(n+1), A336546(#)]`
-/

namespace A302591.P4429511844556444340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336546 (f1 j).toNat = 1) n)

end

end A302591.P4429511844556444340

namespace A302591

/-- `filter[A322531(n+1), A336546(#)]` -/
def P4429511844556444340.Spec : Prop :=
  ∀ n, P4429511844556444340.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P10756035968889237138

`filter[A322531(n+1), A340363(#)]`
-/

namespace A302591.P10756035968889237138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A302591.P10756035968889237138

namespace A302591

/-- `filter[A322531(n+1), A340363(#)]` -/
def P10756035968889237138.Spec : Prop :=
  ∀ n, P10756035968889237138.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P15804822776534086936

`filter[A322531(n+1), A340371(#)]`
-/

namespace A302591.P15804822776534086936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A302591.P15804822776534086936

namespace A302591

/-- `filter[A322531(n+1), A340371(#)]` -/
def P15804822776534086936.Spec : Prop :=
  ∀ n, P15804822776534086936.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P13077435792352760355

`filter[A322531(n+1), A340372(#)]`
-/

namespace A302591.P13077435792352760355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340372 (f1 j).toNat = 1) n)

end

end A302591.P13077435792352760355

namespace A302591

/-- `filter[A322531(n+1), A340372(#)]` -/
def P13077435792352760355.Spec : Prop :=
  ∀ n, P13077435792352760355.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P10953162294843759551

`filter[A322531(n+1), A345064(#)]`
-/

namespace A302591.P10953162294843759551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345064 (f1 j).toNat = 1) n)

end

end A302591.P10953162294843759551

namespace A302591

/-- `filter[A322531(n+1), A345064(#)]` -/
def P10953162294843759551.Spec : Prop :=
  ∀ n, P10953162294843759551.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P1516592074734454465

`filter[A322531(n+1), A351564(#)]`
-/

namespace A302591.P1516592074734454465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A302591.P1516592074734454465

namespace A302591

/-- `filter[A322531(n+1), A351564(#)]` -/
def P1516592074734454465.Spec : Prop :=
  ∀ n, P1516592074734454465.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P16552942982905992219

`∩[A000961(n+1), A302505(n+1)]`
-/

namespace A302591.P16552942982905992219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302591.P16552942982905992219

namespace A302591

/-- `∩[A000961(n+1), A302505(n+1)]` -/
def P16552942982905992219.Spec : Prop :=
  ∀ n, (P16552942982905992219.a n : ℤ) = A302591 (n + 1)

end A302591

/-! ## A302591.P18076806119153509149

`filter[A302505(n+1), A321648(#)]`
-/

namespace A302591.P18076806119153509149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A321648 (f1 j).toNat = 1) n)

end

end A302591.P18076806119153509149

namespace A302591

/-- `filter[A302505(n+1), A321648(#)]` -/
def P18076806119153509149.Spec : Prop :=
  ∀ n, P18076806119153509149.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P15332236382212874479

`filter[A302505(n+1), A010055(#)]`
-/

namespace A302591.P15332236382212874479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A302591.P15332236382212874479

namespace A302591

/-- `filter[A302505(n+1), A010055(#)]` -/
def P15332236382212874479.Spec : Prop :=
  ∀ n, P15332236382212874479.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P8982690335565108735

`filter[A322531(n+1), A010055(#)]`
-/

namespace A302591.P8982690335565108735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A302591.P8982690335565108735

namespace A302591

/-- `filter[A322531(n+1), A010055(#)]` -/
def P8982690335565108735.Spec : Prop :=
  ∀ n, P8982690335565108735.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P7304917882449155643

`filter[A322531(n+1), A365605(#)]`
-/

namespace A302591.P7304917882449155643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365605 (f1 j).toNat = 1) n)

end

end A302591.P7304917882449155643

namespace A302591

/-- `filter[A322531(n+1), A365605(#)]` -/
def P7304917882449155643.Spec : Prop :=
  ∀ n, P7304917882449155643.a n = A302591 (n + 1)

end A302591

/-! ## A302591.P14343112559491028742

`record[A008966(A003963(n+1))*A028233(n+1)]`
-/

namespace A302591.P14343112559491028742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A003963 (n + 1)).toNat * A028233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302591.P14343112559491028742

namespace A302591

/-- `record[A008966(A003963(n+1))*A028233(n+1)]` -/
def P14343112559491028742.Spec : Prop :=
  ∀ n, P14343112559491028742.a n = A302591 (n + 1)

end A302591

/-!
# A302592: One, powers of 2, and prime numbers of prime index.

The programs for A302592, the canonical program `A302592.P18272059737878171190` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302592 has offset 1).

The definition of A302592 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302592.P18272059737878171190

`∪[2^n, A006450(n+1)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A302592

/-- `∪[2^n, A006450(n+1)]` -/
def P18272059737878171190.Spec : Prop :=
  ∀ n, (P18272059737878171190.a n : ℤ) = A302592 (n + 1)

theorem P18272059737878171190.correct : P18272059737878171190.Spec := by
  intro n
  simp only [A302592, Nat.add_sub_cancel]

end A302592

/-! ## A302592.P1213436512385968655

`∪[2^n, A141138(n)+1]`
-/

namespace A302592.P1213436512385968655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141138 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P1213436512385968655

namespace A302592

/-- `∪[2^n, A141138(n)+1]` -/
def P1213436512385968655.Spec : Prop :=
  ∀ n, (P1213436512385968655.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P5696569292670559186

`∪[2^n, A175247(n+1)]`
-/

namespace A302592.P5696569292670559186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P5696569292670559186

namespace A302592

/-- `∪[2^n, A175247(n+1)]` -/
def P5696569292670559186.Spec : Prop :=
  ∀ n, (P5696569292670559186.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P5618975261494991158

`∩[A302591(n+1), A302593(n+1)]`
-/

namespace A302592.P5618975261494991158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P5618975261494991158

namespace A302592

/-- `∩[A302591(n+1), A302593(n+1)]` -/
def P5618975261494991158.Spec : Prop :=
  ∀ n, (P5618975261494991158.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P9945485352408366476

`∩[A291686(n+1), A302591(n+1)]`
-/

namespace A302592.P9945485352408366476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P9945485352408366476

namespace A302592

/-- `∩[A291686(n+1), A302591(n+1)]` -/
def P9945485352408366476.Spec : Prop :=
  ∀ n, (P9945485352408366476.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P14768317449364946311

`∩[A302593(n+1), A322531(n+1)]`
-/

namespace A302592.P14768317449364946311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P14768317449364946311

namespace A302592

/-- `∩[A302593(n+1), A322531(n+1)]` -/
def P14768317449364946311.Spec : Prop :=
  ∀ n, (P14768317449364946311.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P5902157741849650347

`∪[2^n, A000040(A000040(n+1))]`
-/

namespace A302592.P5902157741849650347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000040 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P5902157741849650347

namespace A302592

/-- `∪[2^n, A000040(A000040(n+1))]` -/
def P5902157741849650347.Spec : Prop :=
  ∀ n, (P5902157741849650347.a n : ℤ) = A302592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5902157741849650347.correct : P5902157741849650347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302592] [A302592.P5902157741849650347.f1, A302592.P5902157741849650347.f2, A302592.P5902157741849650347.a, A302592.P18272059737878171190.f1, A302592.P18272059737878171190.f2, A302592.P18272059737878171190.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006450, A006450.P16445646407241112379.a]

end A302592

/-! ## A302592.P7652326883063475104

`∪[A000040(A000040(n+1)), A000079(n)]`
-/

namespace A302592.P7652326883063475104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000040 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P7652326883063475104

namespace A302592

/-- `∪[A000040(A000040(n+1)), A000079(n)]` -/
def P7652326883063475104.Spec : Prop :=
  ∀ n, (P7652326883063475104.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P2921557041543075004

`∩[A000961(n+1), A291686(n+1)]`
-/

namespace A302592.P2921557041543075004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P2921557041543075004

namespace A302592

/-- `∩[A000961(n+1), A291686(n+1)]` -/
def P2921557041543075004.Spec : Prop :=
  ∀ n, (P2921557041543075004.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P12214271380543594608

`∩[A174090(n+1), A302540(n+1)]`
-/

namespace A302592.P12214271380543594608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P12214271380543594608

namespace A302592

/-- `∩[A174090(n+1), A302540(n+1)]` -/
def P12214271380543594608.Spec : Prop :=
  ∀ n, (P12214271380543594608.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P1298139078004026559

`∩[A302540(n+1), A302591(n+1)]`
-/

namespace A302592.P1298139078004026559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P1298139078004026559

namespace A302592

/-- `∩[A302540(n+1), A302591(n+1)]` -/
def P1298139078004026559.Spec : Prop :=
  ∀ n, (P1298139078004026559.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P11932007972102002149

`∩[A291686(n+1), A302498(n+1)]`
-/

namespace A302592.P11932007972102002149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P11932007972102002149

namespace A302592

/-- `∩[A291686(n+1), A302498(n+1)]` -/
def P11932007972102002149.Spec : Prop :=
  ∀ n, (P11932007972102002149.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P16296080645733118499

`∩[A302498(n+1), A302591(n+1)]`
-/

namespace A302592.P16296080645733118499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P16296080645733118499

namespace A302592

/-- `∩[A302498(n+1), A302591(n+1)]` -/
def P16296080645733118499.Spec : Prop :=
  ∀ n, (P16296080645733118499.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P10133805869291515372

`∩[A291686(n+1), A328867(n+1)]`
-/

namespace A302592.P10133805869291515372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328867 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P10133805869291515372

namespace A302592

/-- `∩[A291686(n+1), A328867(n+1)]` -/
def P10133805869291515372.Spec : Prop :=
  ∀ n, (P10133805869291515372.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P6900301031406402889

`∩[A302498(n+1), A302505(n+1)]`
-/

namespace A302592.P6900301031406402889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P6900301031406402889

namespace A302592

/-- `∩[A302498(n+1), A302505(n+1)]` -/
def P6900301031406402889.Spec : Prop :=
  ∀ n, (P6900301031406402889.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P4023145268569516300

`∩[A302505(n+1), A382215(n+1)]`
-/

namespace A302592.P4023145268569516300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382215 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P4023145268569516300

namespace A302592

/-- `∩[A302505(n+1), A382215(n+1)]` -/
def P4023145268569516300.Spec : Prop :=
  ∀ n, (P4023145268569516300.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P5892585868452886532

`∩[A302591(n+1), A322847(n+1)]`
-/

namespace A302592.P5892585868452886532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302592.P5892585868452886532

namespace A302592

/-- `∩[A302591(n+1), A322847(n+1)]` -/
def P5892585868452886532.Spec : Prop :=
  ∀ n, (P5892585868452886532.a n : ℤ) = A302592 (n + 1)

end A302592

/-! ## A302592.P18344950016200736152

`record[A028233(A291686(n+1))]`
-/

namespace A302592.P18344950016200736152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (A291686 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302592.P18344950016200736152

namespace A302592

/-- `record[A028233(A291686(n+1))]` -/
def P18344950016200736152.Spec : Prop :=
  ∀ n, P18344950016200736152.a n = A302592 (n + 1)

end A302592

/-!
# A302593: Numbers whose prime indices are powers of a common prime number.

The programs for A302593, there is no canonical definition to state claims against.
-/

/-! ## A302593.P15852440719835794835

`∪[A000079(n), A320698(n+1)]`
-/

namespace A302593.P15852440719835794835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P15852440719835794835

/-! ## A302593.P8432687681962673406

`∪[A029746(n), A320698(n+1)]`
-/

namespace A302593.P8432687681962673406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P8432687681962673406

/-! ## A302593.P5994648533259035595

`∪[A029748(n), A320698(n+1)]`
-/

namespace A302593.P5994648533259035595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P5994648533259035595

/-! ## A302593.P3530733498070603739

`∪[A029749(n), A320698(n+1)]`
-/

namespace A302593.P3530733498070603739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P3530733498070603739

/-! ## A302593.P5351593512360940487

`∪[A133464(n), A320698(n+1)]`
-/

namespace A302593.P5351593512360940487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133464 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P5351593512360940487

/-! ## A302593.P5580422753298875352

`lt[A303975(1+n), 2]+1`
-/

namespace A302593.P5580422753298875352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303975 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A302593.P5580422753298875352

/-! ## A302593.P3904426253012497327

`eq[0, A297155(A003963(n+1))]+1`
-/

namespace A302593.P3904426253012497327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (A003963 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302593.P3904426253012497327

/-! ## A302593.P17111191150889431445

`eq[0, A281116(A290103(n+1))]+1`
-/

namespace A302593.P17111191150889431445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281116 (A290103 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A302593.P17111191150889431445

/-! ## A302593.P17668843454802685013

`lt[A001221(A156061(1+n)), 2]+1`
-/

namespace A302593.P17668843454802685013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A156061 (1 + n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A302593.P17668843454802685013

/-! ## A302593.P1207208028472242585

`∩[A302492(n+1), A318991(n+1)]`
-/

namespace A302593.P1207208028472242585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302593.P1207208028472242585

/-!
# A302594: Numbers whose prime indices other than 1 are equal prime numbers.

The programs for A302594, the canonical program `A302594.P10989140418562352812` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302594 has offset 1).

The definition of A302594 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2260 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302594.P10989140418562352812

`filter[A302540(1+n), A340363(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A302594

/-- `filter[A302540(1+n), A340363(#)]` -/
def P10989140418562352812.Spec : Prop :=
  ∀ n, P10989140418562352812.a n = A302594 (n + 1)

theorem P10989140418562352812.correct : P10989140418562352812.Spec := by
  intro n
  simp only [A302594, Nat.add_sub_cancel]

end A302594

/-! ## A302594.P831429655084453767

`∪[A371127(n+1), A000079(n)]`
-/

namespace A302594.P831429655084453767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P831429655084453767

namespace A302594

/-- `∪[A371127(n+1), A000079(n)]` -/
def P831429655084453767.Spec : Prop :=
  ∀ n, (P831429655084453767.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P7754200222384011903

`∪[A371127(1+n), A008860(n)]`
-/

namespace A302594.P7754200222384011903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P7754200222384011903

namespace A302594

/-- `∪[A371127(1+n), A008860(n)]` -/
def P7754200222384011903.Spec : Prop :=
  ∀ n, (P7754200222384011903.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P2405096504179870349

`∪[A371127(n+1), A008861(n)]`
-/

namespace A302594.P2405096504179870349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P2405096504179870349

namespace A302594

/-- `∪[A371127(n+1), A008861(n)]` -/
def P2405096504179870349.Spec : Prop :=
  ∀ n, (P2405096504179870349.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P9830962772924833710

`∪[A371127(n+1), A008862(n)]`
-/

namespace A302594.P9830962772924833710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P9830962772924833710

namespace A302594

/-- `∪[A371127(n+1), A008862(n)]` -/
def P9830962772924833710.Spec : Prop :=
  ∀ n, (P9830962772924833710.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P6951427298553626162

`∪[A371127(n+1), A008863(n)]`
-/

namespace A302594.P6951427298553626162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P6951427298553626162

namespace A302594

/-- `∪[A371127(n+1), A008863(n)]` -/
def P6951427298553626162.Spec : Prop :=
  ∀ n, (P6951427298553626162.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P15869388102643570275

`∪[A371127(n+1), A051535(n)]`
-/

namespace A302594.P15869388102643570275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051535 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P15869388102643570275

namespace A302594

/-- `∪[A371127(n+1), A051535(n)]` -/
def P15869388102643570275.Spec : Prop :=
  ∀ n, (P15869388102643570275.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P1176780732549889370

`∪[A371127(n+1), A133464(n)]`
-/

namespace A302594.P1176780732549889370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133464 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P1176780732549889370

namespace A302594

/-- `∪[A371127(n+1), A133464(n)]` -/
def P1176780732549889370.Spec : Prop :=
  ∀ n, (P1176780732549889370.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P12970989791371072475

`∪[A371127(n+1), A145114(n)]`
-/

namespace A302594.P12970989791371072475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145114 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P12970989791371072475

namespace A302594

/-- `∪[A371127(n+1), A145114(n)]` -/
def P12970989791371072475.Spec : Prop :=
  ∀ n, (P12970989791371072475.a n : ℤ) = A302594 (n + 1)

end A302594

/-! ## A302594.P16126501115914034726

`∪[A371127(n+1), A145115(n)]`
-/

namespace A302594.P16126501115914034726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145115 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A302594.P16126501115914034726

namespace A302594

/-- `∪[A371127(n+1), A145115(n)]` -/
def P16126501115914034726.Spec : Prop :=
  ∀ n, (P16126501115914034726.a n : ℤ) = A302594 (n + 1)

end A302594

/-!
# A302595: Triangle read by rows: T(n,k) is the number of ways to choose a k-dimensional subspace U of an n-dimensional vector space over GF(2) and then choose a subspace of U.

The programs for A302595, there is no canonical definition to state claims against.
-/

/-! ## A302595.P15619470039875296221

`A006116(A025581(n))*A022166(n)`
-/

namespace A302595.P15619470039875296221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006116 (A025581 n).toNat * A022166 n

end

end A302595.P15619470039875296221

/-! ## A302595.P8973349029974387146

`A022166(n)*A061034(A130321(n))`
-/

namespace A302595.P8973349029974387146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n * A061034 (A130321 n).toNat

end

end A302595.P8973349029974387146

/-! ## A302595.P315772030237467209

`A006116(A025669(1+n))*A022166(n)`
-/

namespace A302595.P315772030237467209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006116 (A025669 (1 + n)).toNat * A022166 n

end

end A302595.P315772030237467209

/-!
# A302596: Powers of prime numbers of prime index.

The programs for A302596, the canonical program `A302596.P16274167626410362612` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302596 has offset 1).

The definition of A302596 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2504 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302596.P11885292566214907826

`∩[A076610(n+1), A302593(n+1)]`
-/

namespace A302596.P11885292566214907826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P11885292566214907826

namespace A302596

/-- `∩[A076610(n+1), A302593(n+1)]` -/
def P11885292566214907826.Spec : Prop :=
  ∀ n, (P11885292566214907826.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P16274167626410362612

`∩[A076610(n+1), A302594(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A302596

/-- `∩[A076610(n+1), A302594(n+1)]` -/
def P16274167626410362612.Spec : Prop :=
  ∀ n, (P16274167626410362612.a n : ℤ) = A302596 (n + 1)

theorem P16274167626410362612.correct : P16274167626410362612.Spec := by
  intro n
  simp only [A302596, Nat.add_sub_cancel]

end A302596

/-! ## A302596.P5075651202682188783

`∩[A076610(n+1), A322553(n+1)]`
-/

namespace A302596.P5075651202682188783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322553 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P5075651202682188783

namespace A302596

/-- `∩[A076610(n+1), A322553(n+1)]` -/
def P5075651202682188783.Spec : Prop :=
  ∀ n, (P5075651202682188783.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P2587170045386432005

`∩[A076610(n+1), A061345(n)]`
-/

namespace A302596.P2587170045386432005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P2587170045386432005

namespace A302596

/-- `∩[A076610(n+1), A061345(n)]` -/
def P2587170045386432005.Spec : Prop :=
  ∀ n, (P2587170045386432005.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P2131978787836041930

`∩[A061345(n), A302594(n+1)]`
-/

namespace A302596.P2131978787836041930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P2131978787836041930

namespace A302596

/-- `∩[A061345(n), A302594(n+1)]` -/
def P2131978787836041930.Spec : Prop :=
  ∀ n, (P2131978787836041930.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P14583762143144122580

`∩[A076610(n+1), A235868(n+1)]`
-/

namespace A302596.P14583762143144122580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P14583762143144122580

namespace A302596

/-- `∩[A076610(n+1), A235868(n+1)]` -/
def P14583762143144122580.Spec : Prop :=
  ∀ n, (P14583762143144122580.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P13124970613454845647

`∩[A076610(n+1), A380757(n+1)]`
-/

namespace A302596.P13124970613454845647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P13124970613454845647

namespace A302596

/-- `∩[A076610(n+1), A380757(n+1)]` -/
def P13124970613454845647.Spec : Prop :=
  ∀ n, (P13124970613454845647.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P17095587929991286969

`∩[A000961(n+1), A076610(n+1)]`
-/

namespace A302596.P17095587929991286969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P17095587929991286969

namespace A302596

/-- `∩[A000961(n+1), A076610(n+1)]` -/
def P17095587929991286969.Spec : Prop :=
  ∀ n, (P17095587929991286969.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P15779598106166688208

`∩[A076610(n+1), A225657(n+1)]`
-/

namespace A302596.P15779598106166688208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P15779598106166688208

namespace A302596

/-- `∩[A076610(n+1), A225657(n+1)]` -/
def P15779598106166688208.Spec : Prop :=
  ∀ n, (P15779598106166688208.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P4595562908665218970

`∩[A076610(n+1), A141807(n+1)]`
-/

namespace A302596.P4595562908665218970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141807 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P4595562908665218970

namespace A302596

/-- `∩[A076610(n+1), A141807(n+1)]` -/
def P4595562908665218970.Spec : Prop :=
  ∀ n, (P4595562908665218970.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P14242217753243014537

`∩[A076610(n+1), A317589(n+1)]`
-/

namespace A302596.P14242217753243014537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P14242217753243014537

namespace A302596

/-- `∩[A076610(n+1), A317589(n+1)]` -/
def P14242217753243014537.Spec : Prop :=
  ∀ n, (P14242217753243014537.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P1447516493136067234

`∩[A076610(n+1), A081061(n+1)]`
-/

namespace A302596.P1447516493136067234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P1447516493136067234

namespace A302596

/-- `∩[A076610(n+1), A081061(n+1)]` -/
def P1447516493136067234.Spec : Prop :=
  ∀ n, (P1447516493136067234.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P2697692387730378756

`∩[A076610(n+1), A322903(n+1)]`
-/

namespace A302596.P2697692387730378756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P2697692387730378756

namespace A302596

/-- `∩[A076610(n+1), A322903(n+1)]` -/
def P2697692387730378756.Spec : Prop :=
  ∀ n, (P2697692387730378756.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P571577501276041545

`∩[A076610(n+1), A322902(n+1)]`
-/

namespace A302596.P571577501276041545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322902 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P571577501276041545

namespace A302596

/-- `∩[A076610(n+1), A322902(n+1)]` -/
def P571577501276041545.Spec : Prop :=
  ∀ n, (P571577501276041545.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P1370821554317344914

`∩[2*n+1, A302594(n+1)]`
-/

namespace A302596.P1370821554317344914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P1370821554317344914

namespace A302596

/-- `∩[2*n+1, A302594(n+1)]` -/
def P1370821554317344914.Spec : Prop :=
  ∀ n, (P1370821554317344914.a n : ℤ) = A302596 (n + 1)

end A302596

/-! ## A302596.P9396707921190372361

`filter[A076610(n+1), A354923(#)]`
-/

namespace A302596.P9396707921190372361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354923 (f1 j).toNat = 1) n)

end

end A302596.P9396707921190372361

namespace A302596

/-- `filter[A076610(n+1), A354923(#)]` -/
def P9396707921190372361.Spec : Prop :=
  ∀ n, P9396707921190372361.a n = A302596 (n + 1)

end A302596

/-! ## A302596.P12728806347883134086

`filter[A076610(n+1), A354924(#)]`
-/

namespace A302596.P12728806347883134086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354924 (f1 j).toNat = 1) n)

end

end A302596.P12728806347883134086

namespace A302596

/-- `filter[A076610(n+1), A354924(#)]` -/
def P12728806347883134086.Spec : Prop :=
  ∀ n, P12728806347883134086.a n = A302596 (n + 1)

end A302596

/-! ## A302596.P11188794947892540825

`filter[A302594(n+1), A374134(#)]`
-/

namespace A302596.P11188794947892540825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A302596.P11188794947892540825

namespace A302596

/-- `filter[A302594(n+1), A374134(#)]` -/
def P11188794947892540825.Spec : Prop :=
  ∀ n, P11188794947892540825.a n = A302596 (n + 1)

end A302596

/-! ## A302596.P11783892300797736800

`filter[A302594(n+1), A374136(#)]`
-/

namespace A302596.P11783892300797736800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374136 (f1 j).toNat = 1) n)

end

end A302596.P11783892300797736800

namespace A302596

/-- `filter[A302594(n+1), A374136(#)]` -/
def P11783892300797736800.Spec : Prop :=
  ∀ n, P11783892300797736800.a n = A302596 (n + 1)

end A302596

/-! ## A302596.P16193223214166198523

`∩[A076610(n+1), A326534(n+1)]`
-/

namespace A302596.P16193223214166198523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302596.P16193223214166198523

namespace A302596

/-- `∩[A076610(n+1), A326534(n+1)]` -/
def P16193223214166198523.Spec : Prop :=
  ∀ n, (P16193223214166198523.a n : ℤ) = A302596 (n + 1)

end A302596

/-!
# A302597: Squarefree numbers whose prime indices are powers of a common prime number.

The programs for A302597, there is no canonical definition to state claims against.
-/

/-! ## A302597.P17149306327012530517

`record[∏{p}[A302593(n+1), #]]`
-/

namespace A302597.P17149306327012530517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302597.P17149306327012530517

/-! ## A302597.P2461874882881801218

`∩[A302593(n+1), A382426(n+1)]`
-/

namespace A302597.P2461874882881801218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P2461874882881801218

/-! ## A302597.P1765117467084038497

`record[A007913(A302593(1+n))]`
-/

namespace A302597.P1765117467084038497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A302593 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A302597.P1765117467084038497

/-! ## A302597.P11048613983266020898

`filter[A302593(n+1), A008966(#)]`
-/

namespace A302597.P11048613983266020898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A302597.P11048613983266020898

/-! ## A302597.P4658388379933125725

`∩[A005117(n+1), A302593(n+1)]`
-/

namespace A302597.P4658388379933125725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P4658388379933125725

/-! ## A302597.P9147838044837514053

`∩[A322911(n+1), A382426(n+1)]`
-/

namespace A302597.P9147838044837514053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P9147838044837514053

/-! ## A302597.P6535706694059499830

`∩[A322901(n+1), A382426(n+1)]`
-/

namespace A302597.P6535706694059499830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P6535706694059499830

/-! ## A302597.P140161118393485599

`∩[A302593(n+1), A322846(n+1)]`
-/

namespace A302597.P140161118393485599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P140161118393485599

/-! ## A302597.P3890285623901402693

`∩[A322846(n+1), A322911(n+1)]`
-/

namespace A302597.P3890285623901402693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P3890285623901402693

/-! ## A302597.P17327196973982723956

`∩[A318991(n+1), A382426(n+1)]`
-/

namespace A302597.P17327196973982723956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P17327196973982723956

/-! ## A302597.P15070749856844444292

`∩[A302593(n+1), A326533(n+1)]`
-/

namespace A302597.P15070749856844444292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P15070749856844444292

/-! ## A302597.P7638082620429059396

`∩[A302593(n+1), A325396(n+1)]`
-/

namespace A302597.P7638082620429059396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P7638082620429059396

/-! ## A302597.P3459669752982898730

`∩[A302593(n+1), A325362(n+1)]`
-/

namespace A302597.P3459669752982898730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325362 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P3459669752982898730

/-! ## A302597.P16174750886088390101

`∩[A298540(n+1), A302593(n+1)]`
-/

namespace A302597.P16174750886088390101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P16174750886088390101

/-! ## A302597.P16631829942694149105

`∩[A302593(n+1), A319315(n+1)]`
-/

namespace A302597.P16631829942694149105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P16631829942694149105

/-! ## A302597.P10632223458062567343

`∩[A301899(n+1), A302593(n+1)]`
-/

namespace A302597.P10632223458062567343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P10632223458062567343

/-! ## A302597.P17917656340609484449

`∩[A302593(n+1), A325779(n+1)]`
-/

namespace A302597.P17917656340609484449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P17917656340609484449

/-! ## A302597.P6957988657878390441

`∩[A302593(n+1), A325467(n+1)]`
-/

namespace A302597.P6957988657878390441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P6957988657878390441

/-! ## A302597.P10774199755530617128

`∩[A302593(n+1), A326535(n+1)]`
-/

namespace A302597.P10774199755530617128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P10774199755530617128

/-! ## A302597.P3683442222797723048

`∩[A161203(n+1)-(n+1)², A302593(n+1)]`
-/

namespace A302597.P3683442222797723048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161203 (n + 1) - ((n + 1) ^ 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A302597.P3683442222797723048

/-!
# A302598: G.f.: Sum_{n>=0} (1 + (1+x)^n)^n / (2 + (1+x)^n)^(n+1).

The programs for A302598, there is no canonical definition to state claims against.
-/

/-! ## A302598.P5230708858312147042

`A315607((n-1)*a(n-1))` with `a(0)=1`
-/

namespace A302598.P5230708858312147042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A315607 (((n : ℤ) - 1) * a (n - 1)).toNat

end

end A302598.P5230708858312147042

/-!
# A302599: Numbers k such that digit_sum(k) > digit_sum(2k).

The programs for A302599, the canonical program `A302599.P10102814595459792599` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A302599 has offset 1).

The definition of A302599 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4604 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A302599.P10102814595459792599

`lt[A004092(n), A007953(n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A302599

/-- `lt[A004092(n), A007953(n)]` -/
def P10102814595459792599.Spec : Prop :=
  ∀ n, (P10102814595459792599.a n : ℤ) = A302599 (n + 1)

theorem P10102814595459792599.correct : P10102814595459792599.Spec := by
  intro n
  simp only [A302599, Nat.add_sub_cancel]

end A302599

/-! ## A302599.P188300681386161536

`lt[A004092(n)², A118881(n)]`
-/

namespace A302599.P188300681386161536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P188300681386161536

namespace A302599

/-- `lt[A004092(n)², A118881(n)]` -/
def P188300681386161536.Spec : Prop :=
  ∀ n, (P188300681386161536.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P10026456077087673259

`lt[A004092(n), log2(A329562(n))]`
-/

namespace A302599.P10026456077087673259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A329562 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A302599.P10026456077087673259

namespace A302599

/-- `lt[A004092(n), log2(A329562(n))]` -/
def P10026456077087673259.Spec : Prop :=
  ∀ n, (P10026456077087673259.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P17318627386231172014

`lt[∑{digits}[A004277(n), #], A007953(n)]`
-/

namespace A302599.P17318627386231172014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A302599.P17318627386231172014

namespace A302599

/-- `lt[∑{digits}[A004277(n), #], A007953(n)]` -/
def P17318627386231172014.Spec : Prop :=
  ∀ n, (P17318627386231172014.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P8088505674999484830

`lt[A004092(n), A053831(A171397(n))]`
-/

namespace A302599.P8088505674999484830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053831 (A171397 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P8088505674999484830

namespace A302599

/-- `lt[A004092(n), A053831(A171397(n))]` -/
def P8088505674999484830.Spec : Prop :=
  ∀ n, (P8088505674999484830.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P9162177914284459964

`lt[A007953(2*n), ∑{digits}[n, #]]`
-/

namespace A302599.P9162177914284459964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (2 * n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A302599.P9162177914284459964

namespace A302599

/-- `lt[A007953(2*n), ∑{digits}[n, #]]` -/
def P9162177914284459964.Spec : Prop :=
  ∀ n, (P9162177914284459964.a n : ℤ) = A302599 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9162177914284459964.correct : P9162177914284459964.Spec := by
  sequence_tactic Tactics.unfold_references [A302599] [A302599.P9162177914284459964.f1, A302599.P9162177914284459964.f3, A302599.P9162177914284459964.f2, A302599.P9162177914284459964.a, A302599.P10102814595459792599.f1, A302599.P10102814595459792599.f2, A302599.P10102814595459792599.a] [A004092, A004092.P17027968154304682565.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a] {features := []}

end A302599

/-! ## A302599.P8077522320129972547

`lt[A007953(2*n), A007953(n)]`
-/

namespace A302599.P8077522320129972547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P8077522320129972547

namespace A302599

/-- `lt[A007953(2*n), A007953(n)]` -/
def P8077522320129972547.Spec : Prop :=
  ∀ n, (P8077522320129972547.a n : ℤ) = A302599 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8077522320129972547.correct : P8077522320129972547.Spec := by
  sequence_tactic Tactics.unfold_references [A302599] [A302599.P8077522320129972547.f1, A302599.P8077522320129972547.f2, A302599.P8077522320129972547.a, A302599.P10102814595459792599.f1, A302599.P10102814595459792599.f2, A302599.P10102814595459792599.a] [A004092, A004092.P17027968154304682565.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a] {features := []}

end A302599

/-! ## A302599.P10375798614477340882

`lt[A118881(2*n), A118881(n)]`
-/

namespace A302599.P10375798614477340882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P10375798614477340882

namespace A302599

/-- `lt[A118881(2*n), A118881(n)]` -/
def P10375798614477340882.Spec : Prop :=
  ∀ n, (P10375798614477340882.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P11547513965037983765

`lt[A180018(2*n), A180018(n)]`
-/

namespace A302599.P11547513965037983765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180018 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180018 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P11547513965037983765

namespace A302599

/-- `lt[A180018(2*n), A180018(n)]` -/
def P11547513965037983765.Spec : Prop :=
  ∀ n, (P11547513965037983765.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P17353531921220850566

`lt[A329562(2*n), A329562(n)]`
-/

namespace A302599.P17353531921220850566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329562 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329562 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P17353531921220850566

namespace A302599

/-- `lt[A329562(2*n), A329562(n)]` -/
def P17353531921220850566.Spec : Prop :=
  ∀ n, (P17353531921220850566.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P3557812753065812900

`lt[A118881(A005843(n))+1, A118881(n)]`
-/

namespace A302599.P3557812753065812900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 (A005843 n).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P3557812753065812900

namespace A302599

/-- `lt[A118881(A005843(n))+1, A118881(n)]` -/
def P3557812753065812900.Spec : Prop :=
  ∀ n, (P3557812753065812900.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P13579103948129137879

`lt[A007953(A004277(n)), A169805(n)/2]`
-/

namespace A302599.P13579103948129137879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A004277 n).toNat

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169805 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A302599.P13579103948129137879

namespace A302599

/-- `lt[A007953(A004277(n)), A169805(n)/2]` -/
def P13579103948129137879.Spec : Prop :=
  ∀ n, (P13579103948129137879.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P12886458719956375294

`lt[A062028(A004277(n)), A062028(n)+n]`
-/

namespace A302599.P12886458719956375294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 (A004277 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P12886458719956375294

namespace A302599

/-- `lt[A062028(A004277(n)), A062028(n)+n]` -/
def P12886458719956375294.Spec : Prop :=
  ∀ n, (P12886458719956375294.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P7464540879929457817

`lt[A118880(2*n), A118880(n)]`
-/

namespace A302599.P7464540879929457817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118880 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118880 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P7464540879929457817

namespace A302599

/-- `lt[A118880(2*n), A118880(n)]` -/
def P7464540879929457817.Spec : Prop :=
  ∀ n, (P7464540879929457817.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P8707042136651715069

`lt[A169805(2*n), A169805(n)]`
-/

namespace A302599.P8707042136651715069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P8707042136651715069

namespace A302599

/-- `lt[A169805(2*n), A169805(n)]` -/
def P8707042136651715069.Spec : Prop :=
  ∀ n, (P8707042136651715069.a n : ℤ) = A302599 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8707042136651715069.correct : P8707042136651715069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A302599] [A302599.P8707042136651715069.f1, A302599.P8707042136651715069.f2, A302599.P8707042136651715069.a, A302599.P10102814595459792599.f1, A302599.P10102814595459792599.f2, A302599.P10102814595459792599.a] [A004092, A004092.P17027968154304682565.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A169805, A169805.P17977796700678006772.a]

end A302599

/-! ## A302599.P14480452059796400435

`lt[A007953(A005408(n)), A007953(n)+1]`
-/

namespace A302599.P14480452059796400435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A005408 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P14480452059796400435

namespace A302599

/-- `lt[A007953(A005408(n)), A007953(n)+1]` -/
def P14480452059796400435.Spec : Prop :=
  ∀ n, (P14480452059796400435.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P2441778071498155782

`lt[A169805(A005408(n)), A169805(n)+1]`
-/

namespace A302599.P2441778071498155782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 (A005408 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P2441778071498155782

namespace A302599

/-- `lt[A169805(A005408(n)), A169805(n)+1]` -/
def P2441778071498155782.Spec : Prop :=
  ∀ n, (P2441778071498155782.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P9637444358482177796

`lt[A329562(A005408(n)), A329562(n)+1]`
-/

namespace A302599.P9637444358482177796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329562 (A005408 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329562 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P9637444358482177796

namespace A302599

/-- `lt[A329562(A005408(n)), A329562(n)+1]` -/
def P9637444358482177796.Spec : Prop :=
  ∀ n, (P9637444358482177796.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P2713655400991366510

`lt[A004092(n), A053836(A102489(n))]`
-/

namespace A302599.P2713655400991366510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053836 (A102489 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P2713655400991366510

namespace A302599

/-- `lt[A004092(n), A053836(A102489(n))]` -/
def P2713655400991366510.Spec : Prop :=
  ∀ n, (P2713655400991366510.a n : ℤ) = A302599 (n + 1)

end A302599

/-! ## A302599.P2703382710858251179

`lt[A004092(n), A004092(A008587(n))]`
-/

namespace A302599.P2703382710858251179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 (A008587 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A302599.P2703382710858251179

namespace A302599

/-- `lt[A004092(n), A004092(A008587(n))]` -/
def P2703382710858251179.Spec : Prop :=
  ∀ n, (P2703382710858251179.a n : ℤ) = A302599 (n + 1)

end A302599

