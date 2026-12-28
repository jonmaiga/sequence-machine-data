import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C024
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C040
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C006
import Seq.B003.C000
import Seq.B004.C003
import Seq.B006.C001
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
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A345500: Numbers that are the sum of nine squares in three or more ways.

The programs for A345500, there is no canonical definition to state claims against.
-/

/-! ## A345500.P14538605382453183339

`A345490(1+n)+1`
-/

namespace A345500.P14538605382453183339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345490 (1 + n) + 1

end

end A345500.P14538605382453183339

/-!
# A345501: Numbers that are the sum of nine squares in four or more ways.

The programs for A345501, there is no canonical definition to state claims against.
-/

/-! ## A345501.P7004493407047415683

`A345495(1+n)-23`
-/

namespace A345501.P7004493407047415683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345495 (1 + n) - 23

end

end A345501.P7004493407047415683

/-!
# A345502: Numbers that are the sum of nine squares in five or more ways.

The programs for A345502, there is no canonical definition to state claims against.
-/

/-! ## A345502.P17341860491159404029

`A345489(n+4)+16`
-/

namespace A345502.P17341860491159404029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345489 (n + 4) + 16

end

end A345502.P17341860491159404029

/-!
# A345503: Numbers that are the sum of nine squares in six or more ways.

The programs for A345503, the canonical program `A345503.P12147658405358327728` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345503 has offset 1).

The definition of A345503 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345503.P12147658405358327728

`ogf((48-40x-7x^2+x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345503

/-- `ogf((48-40x-7x^2+x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))` -/
def P12147658405358327728.Spec : Prop :=
  ∀ n, P12147658405358327728.a n = A345503 (n + 1)

theorem P12147658405358327728.correct : P12147658405358327728.Spec := by
  intro n
  simp only [A345503, Nat.add_sub_cancel]

end A345503

/-!
# A345504: Numbers that are the sum of nine squares in seven or more ways.

The programs for A345504, there is no canonical definition to state claims against.
-/

/-! ## A345504.P10518594597674890964

`A345495(2+n)-2`
-/

namespace A345504.P10518594597674890964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345495 (2 + n) - 2

end

end A345504.P10518594597674890964

/-!
# A345505: Numbers that are the sum of nine squares in eight or more ways.

The programs for A345505, there is no canonical definition to state claims against.
-/

/-! ## A345505.P15987916775189033572

`A346807(n+1)-1`
-/

namespace A345505.P15987916775189033572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346807 (n + 1) - 1

end

end A345505.P15987916775189033572

/-!
# A345507: Numbers that are the sum of six fifth powers in two or more ways.

The programs for A345507, there is no canonical definition to state claims against.
-/

/-! ## A345507.P1600583643493453345

`∪[A345604(n+1), A346357(n+1)]`
-/

namespace A345507.P1600583643493453345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345604 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345507.P1600583643493453345

/-! ## A345507.P2528702978503679529

`A346357(n+1)%A063433(n)`
-/

namespace A345507.P2528702978503679529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346357 (n + 1)) (A063433 n)

end

end A345507.P2528702978503679529

/-! ## A345507.P13609864323394053031

`lcm(A123271(n+2), A346357(n+1))`
-/

namespace A345507.P13609864323394053031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A123271 (n + 2)) (A346357 (n + 1))

end

end A345507.P13609864323394053031

/-! ## A345507.P2853905022959284505

`A346357(n+1)%A054738(n)`
-/

namespace A345507.P2853905022959284505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346357 (n + 1)) (A054738 n)

end

end A345507.P2853905022959284505

/-! ## A345507.P10602136967538738689

`A346357(n+1)%A034820(n)`
-/

namespace A345507.P10602136967538738689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346357 (n + 1)) (A034820 n)

end

end A345507.P10602136967538738689

/-!
# A345508: Numbers that are the sum of ten squares in one or more ways.

The programs for A345508, the canonical program `A345508.P6001715025928644178` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345508 has offset 1).

The definition of A345508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345508.P6001715025928644178

`ogf((10-7x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345508

/-- `ogf((10-7x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))` -/
def P6001715025928644178.Spec : Prop :=
  ∀ n, P6001715025928644178.a n = A345508 (n + 1)

theorem P6001715025928644178.correct : P6001715025928644178.Spec := by
  intro n
  simp only [A345508, Nat.add_sub_cancel]

end A345508

/-!
# A345509: Numbers that are the sum of ten squares in two or more ways.

The programs for A345509, the canonical program `A345509.P17141335351448713952` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345509 has offset 1).

The definition of A345509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345509.P17141335351448713952

`ogf((25-22x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345509

/-- `ogf((25-22x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))` -/
def P17141335351448713952.Spec : Prop :=
  ∀ n, P17141335351448713952.a n = A345509 (n + 1)

theorem P17141335351448713952.correct : P17141335351448713952.Spec := by
  intro n
  simp only [A345509, Nat.add_sub_cancel]

end A345509

/-!
# A345510: Numbers that are the sum of ten squares in three or more ways.

The programs for A345510, the canonical program `A345510.P10383312817983670536` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345510 has offset 1).

The definition of A345510 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345510.P10383312817983670536

`ogf((34-31x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345510

/-- `ogf((34-31x-x^3-x^4+x^5-x^6+x^7-x^8)/(1-2x+x^2))` -/
def P10383312817983670536.Spec : Prop :=
  ∀ n, P10383312817983670536.a n = A345510 (n + 1)

theorem P10383312817983670536.correct : P10383312817983670536.Spec := by
  intro n
  simp only [A345510, Nat.add_sub_cancel]

end A345510

/-!
# A345511: Numbers that are the sum of six cubes in two or more ways.

The programs for A345511, there is no canonical definition to state claims against.
-/

/-! ## A345511.P7528831895150799227

`∪[A048930(n+1), A345512(n+1)]`
-/

namespace A345511.P7528831895150799227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048930 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345512 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345511.P7528831895150799227

/-! ## A345511.P18075064412246528417

`lt[1, A025459(n)]`
-/

namespace A345511.P18075064412246528417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345511.P18075064412246528417

/-! ## A345511.P4840507652712855797

`eq[1, A141044(A025459(n)²)]`
-/

namespace A345511.P4840507652712855797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 (A025459 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P4840507652712855797

/-! ## A345511.P15645144692995428987

`eq[1, A261143(A025459(n)²)]`
-/

namespace A345511.P15645144692995428987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 (A025459 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P15645144692995428987

/-! ## A345511.P6041656098645386467

`eq[1, A261143(A025459(n)+1)]`
-/

namespace A345511.P6041656098645386467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 (A025459 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P6041656098645386467

/-! ## A345511.P13551078220859229195

`eq[1, A261143(2*A025459(n))]`
-/

namespace A345511.P13551078220859229195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261143 (2 * A025459 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P13551078220859229195

/-! ## A345511.P14777245537572665072

`eq[1, A000045(a(A025459(n)))]` with `a(0)=3, a(1)=3`
-/

namespace A345511.P14777245537572665072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  A000045 (f2 (A025459 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P14777245537572665072

/-! ## A345511.P1965638003849908371

`eq[1, A140303(a(A025459(n)))]` with `a(0)=3, a(1)=3`
-/

namespace A345511.P1965638003849908371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  A140303 (f2 (A025459 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P1965638003849908371

/-! ## A345511.P2903377024968566047

`eq[2, A141044(A025459(n))+A141044(n)]`
-/

namespace A345511.P2903377024968566047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 (A025459 n).toNat + A141044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P2903377024968566047

/-! ## A345511.P15290639697470730145

`eq[1, A141044(A025459(n)*A141044(n))]`
-/

namespace A345511.P15290639697470730145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 (A025459 n * A141044 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P15290639697470730145

/-! ## A345511.P19163006421441146

`eq[1, A141044(A025459(n)/A141044(n))]`
-/

namespace A345511.P19163006421441146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 (SequenceMachineLib.roundAway ((A025459 n : ℚ) / (A141044 n : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P19163006421441146

/-! ## A345511.P11926410037387070809

`eq[2, A020639(A025459(n)!)]`
-/

namespace A345511.P11926410037387070809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.factorial (A025459 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345511.P11926410037387070809

/-!
# A345512: Numbers that are the sum of six cubes in three or more ways.

The programs for A345512, there is no canonical definition to state claims against.
-/

/-! ## A345512.P4308342304896160031

`∪[A048931(1+n), A345513(n+1)]`
-/

namespace A345512.P4308342304896160031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048931 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345512.P4308342304896160031

/-! ## A345512.P13827426418388912822

`lt[2, A025459(n)]`
-/

namespace A345512.P13827426418388912822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345512.P13827426418388912822

/-!
# A345513: Numbers that are the sum of six cubes in four or more ways.

The programs for A345513, there is no canonical definition to state claims against.
-/

/-! ## A345513.P16766204998054022264

`∪[A345514(1+n), A345766(n+1)]`
-/

namespace A345513.P16766204998054022264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345514 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345513.P16766204998054022264

/-! ## A345513.P15487546478874484331

`lt[3, A025459(n)]`
-/

namespace A345513.P15487546478874484331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345513.P15487546478874484331

/-! ## A345513.P1935318742591717139

`A345766(∑[A053501(n)])`
-/

namespace A345513.P1935318742591717139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053501 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345766 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A345513.P1935318742591717139

/-! ## A345513.P1071194132342879455

`A115510(A345766(n+1))`
-/

namespace A345513.P1071194132342879455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (A345766 (n + 1)).toNat

end

end A345513.P1071194132342879455

/-!
# A345514: Numbers that are the sum of six cubes in five or more ways.

The programs for A345514, there is no canonical definition to state claims against.
-/

/-! ## A345514.P369357446384560831

`∪[A345515(n+1), A345767(n+1)]`
-/

namespace A345514.P369357446384560831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345514.P369357446384560831

/-! ## A345514.P8068819572899276131

`lt[4, A025459(n)]`
-/

namespace A345514.P8068819572899276131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345514.P8068819572899276131

/-!
# A345515: Numbers that are the sum of six cubes in six or more ways.

The programs for A345515, there is no canonical definition to state claims against.
-/

/-! ## A345515.P5484776551897297230

`∪[A345516(n+1), A345768(n+1)]`
-/

namespace A345515.P5484776551897297230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345516 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345515.P5484776551897297230

/-! ## A345515.P15411398060826513872

`A345768(A004913(n+2))`
-/

namespace A345515.P15411398060826513872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345768 (A004913 (n + 2)).toNat

end

end A345515.P15411398060826513872

/-!
# A345516: Numbers that are the sum of six cubes in seven or more ways.

The programs for A345516, there is no canonical definition to state claims against.
-/

/-! ## A345516.P17284894879660191245

`∪[A345517(n+1), A345769(n+1)]`
-/

namespace A345516.P17284894879660191245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345516.P17284894879660191245

/-!
# A345517: Numbers that are the sum of six cubes in eight or more ways.

The programs for A345517, there is no canonical definition to state claims against.
-/

/-! ## A345517.P5400479682107408874

`∪[A345518(n+1), A345770(n+1)]`
-/

namespace A345517.P5400479682107408874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345517.P5400479682107408874

/-! ## A345517.P3620491456712653720

`A345770(A004913(n+2))`
-/

namespace A345517.P3620491456712653720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345770 (A004913 (n + 2)).toNat

end

end A345517.P3620491456712653720

/-!
# A345518: Numbers that are the sum of six cubes in nine or more ways.

The programs for A345518, there is no canonical definition to state claims against.
-/

/-! ## A345518.P15266676966537052179

`∪[A345519(n+1), A345771(n+1)]`
-/

namespace A345518.P15266676966537052179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345518.P15266676966537052179

/-! ## A345518.P9231866185373427535

`A345771(A122204(∑[n+1]))`
-/

namespace A345518.P9231866185373427535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (A122204 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A345518.P9231866185373427535

/-! ## A345518.P12528580325311541035

`record[A345771(A307081(n+1))]`
-/

namespace A345518.P12528580325311541035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (A307081 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345518.P12528580325311541035

/-! ## A345518.P15278438020860415334

`A345771(A004918(n+2))`
-/

namespace A345518.P15278438020860415334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (A004918 (n + 2)).toNat

end

end A345518.P15278438020860415334

/-! ## A345518.P1224741632672555871

`A345771(A077741(n+1))`
-/

namespace A345518.P1224741632672555871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (A077741 (n + 1)).toNat

end

end A345518.P1224741632672555871

/-!
# A345520: Numbers that are the sum of seven cubes in two or more ways.

The programs for A345520, there is no canonical definition to state claims against.
-/

/-! ## A345520.P15347210797791630569

`lt[1, A025460(n)]`
-/

namespace A345520.P15347210797791630569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345520.P15347210797791630569

/-! ## A345520.P295164415667300370

`lt[A025450(n)+1, A025451(n)]`
-/

namespace A345520.P295164415667300370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345520.P295164415667300370

/-! ## A345520.P4302131951866729250

`lt[A025450(n), A023443(A025451(n))]`
-/

namespace A345520.P4302131951866729250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A025451 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345520.P4302131951866729250

/-! ## A345520.P14838030698949891346

`∪[A345521(n+1), A345774(n+1)]`
-/

namespace A345520.P14838030698949891346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345520.P14838030698949891346

/-! ## A345520.P11705320817806368301

`eq[2, A275325(A025460(n)²)]`
-/

namespace A345520.P11705320817806368301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275325 (A025460 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345520.P11705320817806368301

/-! ## A345520.P1736409553165009237

`eq[2, A020639(A025460(n)!)]`
-/

namespace A345520.P1736409553165009237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.factorial (A025460 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345520.P1736409553165009237

/-! ## A345520.P11319533743004668775

`eq[1, A033999(A025460(n)!)]`
-/

namespace A345520.P11319533743004668775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (Nat.factorial (A025460 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345520.P11319533743004668775

/-!
# A345521: Numbers that are the sum of seven cubes in three or more ways.

The programs for A345521, there is no canonical definition to state claims against.
-/

/-! ## A345521.P16855791309391453314

`lt[2, A025460(n)]`
-/

namespace A345521.P16855791309391453314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345521.P16855791309391453314

/-! ## A345521.P17259356937808918588

`∪[A345522(n+1), A345775(n+1)]`
-/

namespace A345521.P17259356937808918588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345521.P17259356937808918588

/-! ## A345521.P13134175335653530226

`record[A345775(A299481(n+1))]`
-/

namespace A345521.P13134175335653530226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345775 (A299481 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345521.P13134175335653530226

/-! ## A345521.P18311310271487220369

`record[A345775(A319846(n+1))]`
-/

namespace A345521.P18311310271487220369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345775 (A319846 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345521.P18311310271487220369

/-! ## A345521.P11616126600782295976

`A345775(n+1)%A213301(n)`
-/

namespace A345521.P11616126600782295976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345775 (n + 1)) (A213301 n)

end

end A345521.P11616126600782295976

/-!
# A345522: Numbers that are the sum of seven cubes in four or more ways.

The programs for A345522, there is no canonical definition to state claims against.
-/

/-! ## A345522.P2945088499417492888

`lt[3, A025460(n)]`
-/

namespace A345522.P2945088499417492888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345522.P2945088499417492888

/-! ## A345522.P6250411451005510997

`∪[A345523(n+1), A345776(n+1)]`
-/

namespace A345522.P6250411451005510997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345522.P6250411451005510997

/-!
# A345523: Numbers that are the sum of seven cubes in five or more ways.

The programs for A345523, there is no canonical definition to state claims against.
-/

/-! ## A345523.P6788018542162648350

`lt[4, A025460(n)]`
-/

namespace A345523.P6788018542162648350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345523.P6788018542162648350

/-! ## A345523.P2762090905504934436

`∪[A345524(n+1), A345777(n+1)]`
-/

namespace A345523.P2762090905504934436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345523.P2762090905504934436

/-! ## A345523.P11162991892066698192

`A345777(A089840(∑[n+1]))`
-/

namespace A345523.P11162991892066698192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345777 (A089840 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A345523.P11162991892066698192

/-! ## A345523.P18239702118749615680

`A345777(A004896(n+2))`
-/

namespace A345523.P18239702118749615680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345777 (A004896 (n + 2)).toNat

end

end A345523.P18239702118749615680

/-! ## A345523.P10848158271483099353

`A345777(A061497(n+1))`
-/

namespace A345523.P10848158271483099353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345777 (A061497 (n + 1)).toNat

end

end A345523.P10848158271483099353

/-!
# A345524: Numbers that are the sum of seven cubes in six or more ways.

The programs for A345524, there is no canonical definition to state claims against.
-/

/-! ## A345524.P14602365423779972308

`lt[33, A025460(n)²]`
-/

namespace A345524.P14602365423779972308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  33

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345524.P14602365423779972308

/-! ## A345524.P4694419205501147558

`∪[A345525(n+1), A345778(n+1)]`
-/

namespace A345524.P4694419205501147558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345524.P4694419205501147558

/-! ## A345524.P1553288594301584187

`lt[A000124(n), A061520(A025460(n))]`
-/

namespace A345524.P1553288594301584187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061520 (A025460 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345524.P1553288594301584187

/-! ## A345524.P13647834420347583898

`lt[A001844(n), A061520(A025460(n))]`
-/

namespace A345524.P13647834420347583898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061520 (A025460 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345524.P13647834420347583898

/-! ## A345524.P14279294234027050480

`lt[A045943(n), A061520(A025460(n))]`
-/

namespace A345524.P14279294234027050480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061520 (A025460 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345524.P14279294234027050480

/-! ## A345524.P1843350529015869481

`lt[A260179(n+1), A061520(A025460(n))]`
-/

namespace A345524.P1843350529015869481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061520 (A025460 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345524.P1843350529015869481

/-!
# A345525: Numbers that are the sum of seven cubes in seven or more ways.

The programs for A345525, there is no canonical definition to state claims against.
-/

/-! ## A345525.P3080983285588563392

`lt[6, A025460(n)]`
-/

namespace A345525.P3080983285588563392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345525.P3080983285588563392

/-! ## A345525.P2142863948994223956

`∪[A345526(1+n), A345779(n+1)]`
-/

namespace A345525.P2142863948994223956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345526 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345525.P2142863948994223956

/-! ## A345525.P11584407811623491513

`xor(A185246(A104993(n)), A345779(n+1))`
-/

namespace A345525.P11584407811623491513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185246 (A104993 n).toNat) (A345779 (n + 1))

end

end A345525.P11584407811623491513

/-!
# A345526: Numbers that are the sum of seven cubes in eight or more ways.

The programs for A345526, there is no canonical definition to state claims against.
-/

/-! ## A345526.P17451547086448046086

`∪[A345527(n+1), A345780(n+1)]`
-/

namespace A345526.P17451547086448046086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345527 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345526.P17451547086448046086

/-!
# A345527: Numbers that are the sum of seven cubes in nine or more ways.

The programs for A345527, there is no canonical definition to state claims against.
-/

/-! ## A345527.P5023682571120257695

`∪[A345506(n+1), A345781(n+1)]`
-/

namespace A345527.P5023682571120257695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345527.P5023682571120257695

/-!
# A345529: Primes that yield a prime when any single digit is replaced by its 10's complement.

The programs for A345529, there is no canonical definition to state claims against.
-/

/-! ## A345529.P17856927458454659866

`p?[A345343(n+1)]`
-/

namespace A345529.P17856927458454659866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A345529.P17856927458454659866

/-! ## A345529.P7124558927085710756

`filter[A345343(n+1), A010051(#)]`
-/

namespace A345529.P7124558927085710756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A345529.P7124558927085710756

/-! ## A345529.P14118733521679343667

`filter[A345343(n+1), A174275(#)]`
-/

namespace A345529.P14118733521679343667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174275 (f1 j).toNat = 1) n)

end

end A345529.P14118733521679343667

/-! ## A345529.P5047487648171334333

`filter[A345343(n+1), A211487(#)]`
-/

namespace A345529.P5047487648171334333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A345529.P5047487648171334333

/-! ## A345529.P17791495545555292233

`filter[A345343(n+1), A257531(#)]`
-/

namespace A345529.P17791495545555292233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A345529.P17791495545555292233

/-!
# A345530: Triangle T(n,k) read by rows of the number of n-bit words with maximum overlap k.

The programs for A345530, there is no canonical definition to state claims against.
-/

/-! ## A345530.P12143391723573960354

`2*A345710(1+n)`
-/

namespace A345530.P12143391723573960354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A345710 (1 + n)

end

end A345530.P12143391723573960354

/-! ## A345530.P10473440687867369976

`A345710(1+n)+A345710(n+1)`
-/

namespace A345530.P10473440687867369976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345710 (1 + n) + A345710 (n + 1)

end

end A345530.P10473440687867369976

/-! ## A345530.P14758254083761539761

`A004277(A345710(1+n))`
-/

namespace A345530.P14758254083761539761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A345710 (1 + n)).toNat

end

end A345530.P14758254083761539761

/-! ## A345530.P3913315157518674865

`A004275(A345710(n+1)+1)`
-/

namespace A345530.P3913315157518674865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A345710 (n + 1) + 1).toNat

end

end A345530.P3913315157518674865

/-! ## A345530.P11264054403337135575

`A005843(or(A000007(n), A345710(n+1)))`
-/

namespace A345530.P11264054403337135575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (Int.lor (A000007 n) (A345710 (n + 1))).toNat

end

end A345530.P11264054403337135575

/-!
# A345531: Smallest prime power greater than the n-th prime.

The programs for A345531, the canonical program `A345531.P10760789407017531318` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345531 has offset 1).

The definition of A345531 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000015, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345531.P10760789407017531318

`A000015(A008864(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A345531

/-- `A000015(A008864(n+1))` -/
def P10760789407017531318.Spec : Prop :=
  ∀ n, P10760789407017531318.a n = A345531 (n + 1)

theorem P10760789407017531318.correct : P10760789407017531318.Spec := by
  intro n
  simp only [A345531, Nat.add_sub_cancel]

end A345531

/-! ## A345531.P7857124338999864326

`A000015(1+A000040(n+1))`
-/

namespace A345531.P7857124338999864326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (1 + A000040 (n + 1)).toNat

end

end A345531.P7857124338999864326

namespace A345531

/-- `A000015(1+A000040(n+1))` -/
def P7857124338999864326.Spec : Prop :=
  ∀ n, P7857124338999864326.a n = A345531 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7857124338999864326.correct : P7857124338999864326.Spec := by
  sequence_tactic Tactics.unfold_references [A345531] [A345531.P7857124338999864326.a, A345531.P10760789407017531318.a] [A000015, A000015.P2530082583010810879.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A031218, A031218.P11079871404618641815.a, A097106, A097106.P14132093488680178125.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a] {features := []}

end A345531

/-! ## A345531.P12705087574863347987

`A246655(A024620(n+1))`
-/

namespace A345531.P12705087574863347987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (A024620 (n + 1)).toNat

end

end A345531.P12705087574863347987

namespace A345531

/-- `A246655(A024620(n+1))` -/
def P12705087574863347987.Spec : Prop :=
  ∀ n, P12705087574863347987.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P14235170277791273468

`A000961(A024620(n+1)+1)`
-/

namespace A345531.P14235170277791273468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A024620 (n + 1) + 1).toNat

end

end A345531.P14235170277791273468

namespace A345531

/-- `A000961(A024620(n+1)+1)` -/
def P14235170277791273468.Spec : Prop :=
  ∀ n, P14235170277791273468.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P97754933865840735

`A322991(p?[a(n-1)+2])` with `a(0)=2, a(1)=1`
-/

namespace A345531.P97754933865840735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322991 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A345531.P97754933865840735

namespace A345531

/-- `A322991(p?[a(n-1)+2])` -/
def P97754933865840735.Spec : Prop :=
  ∀ n, P97754933865840735.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P2855659483069994454

`A120635(p?[comp[n²]])`
-/

namespace A345531.P2855659483069994454
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120635 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A345531.P2855659483069994454

namespace A345531

/-- `A120635(p?[comp[n²]])` -/
def P2855659483069994454.Spec : Prop :=
  ∀ n, P2855659483069994454.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P1670740891859773030

`A000015(p?[n-(-1)^n]+1)`
-/

namespace A345531.P1670740891859773030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat

end

end A345531.P1670740891859773030

namespace A345531

/-- `A000015(p?[n-(-1)^n]+1)` -/
def P1670740891859773030.Spec : Prop :=
  ∀ n, P1670740891859773030.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P233582080152903342

`A188666(2*p?[a(n-1)+2])` with `a(0)=2, a(1)=1`
-/

namespace A345531.P233582080152903342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A345531.P233582080152903342

namespace A345531

/-- `A188666(2*p?[a(n-1)+2])` -/
def P233582080152903342.Spec : Prop :=
  ∀ n, P233582080152903342.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P10768364265073019326

`A377703(n)+a(n-1)` with `a(0)=3`
-/

namespace A345531.P10768364265073019326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A377703 n + a (n - 1)

end

end A345531.P10768364265073019326

namespace A345531

/-- `A377703(n)+a(n-1)` -/
def P10768364265073019326.Spec : Prop :=
  ∀ n, P10768364265073019326.a n = A345531 (n + 1)

end A345531

/-! ## A345531.P10449947226048826232

`A377281(n+1)+A000040(n+1)`
-/

namespace A345531.P10449947226048826232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377281 (n + 1) + A000040 (n + 1)

end

end A345531.P10449947226048826232

namespace A345531

/-- `A377281(n+1)+A000040(n+1)` -/
def P10449947226048826232.Spec : Prop :=
  ∀ n, P10449947226048826232.a n = A345531 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10449947226048826232.correct : P10449947226048826232.Spec := by
  sequence_tactic Tactics.unfold_references [A345531] [A345531.P10449947226048826232.a, A345531.P10760789407017531318.a] [A000015, A000015.P2530082583010810879.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A377281, A377281.P17101682936717077421.a, A031218, A031218.P11079871404618641815.a, A097106, A097106.P14132093488680178125.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a] {features := []}

end A345531

/-!
# A345532: Numbers that are the sum of eight cubes in two or more ways.

The programs for A345532, there is no canonical definition to state claims against.
-/

/-! ## A345532.P13211716775746262935

`lt[2, A000032(A025461(n)²²)]`
-/

namespace A345532.P13211716775746262935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ((A025461 n ^ 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345532.P13211716775746262935

/-!
# A345533: Numbers that are the sum of eight cubes in three or more ways.

The programs for A345533, there is no canonical definition to state claims against.
-/

/-! ## A345533.P8290858249680054674

`A345785(n+1)-A358477(A026012(n))`
-/

namespace A345533.P8290858249680054674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345785 (n + 1) - A358477 (A026012 n).toNat

end

end A345533.P8290858249680054674

/-!
# A345534: Numbers that are the sum of eight cubes in four or more ways.

The programs for A345534, there is no canonical definition to state claims against.
-/

/-! ## A345534.P12845831529184740073

`A345786(A062399(n+1))`
-/

namespace A345534.P12845831529184740073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345786 (A062399 (n + 1)).toNat

end

end A345534.P12845831529184740073

/-!
# A345535: Numbers that are the sum of eight cubes in five or more ways.

The programs for A345535, there is no canonical definition to state claims against.
-/

/-! ## A345535.P17806418834768876112

`A345787(n+1)-A265336(A120053(n))`
-/

namespace A345535.P17806418834768876112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345787 (n + 1) - A265336 (A120053 n).toNat

end

end A345535.P17806418834768876112

/-!
# A345536: Numbers that are the sum of eight cubes in six or more ways.

The programs for A345536, there is no canonical definition to state claims against.
-/

/-! ## A345536.P4091950155539184668

`A345788(n+1)-A184943(A058343(n))`
-/

namespace A345536.P4091950155539184668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345788 (n + 1) - A184943 (A058343 n).toNat

end

end A345536.P4091950155539184668

/-!
# A345537: Numbers that are the sum of eight cubes in seven or more ways.

The programs for A345537, there is no canonical definition to state claims against.
-/

/-! ## A345537.P2847660458460189735

`A345789(A292125(n+1))`
-/

namespace A345537.P2847660458460189735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345789 (A292125 (n + 1)).toNat

end

end A345537.P2847660458460189735

/-!
# A345539: Numbers that are the sum of eight cubes in nine or more ways.

The programs for A345539, there is no canonical definition to state claims against.
-/

/-! ## A345539.P10829432520791217632

`A345791(n+1)-A077394(A001523(n))`
-/

namespace A345539.P10829432520791217632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345791 (n + 1) - A077394 (A001523 n).toNat

end

end A345539.P10829432520791217632

/-!
# A345541: Numbers that are the sum of nine cubes in two or more ways.

The programs for A345541, there is no canonical definition to state claims against.
-/

/-! ## A345541.P5085098393341149373

`eq[0, A204689(A025462(n)!)]`
-/

namespace A345541.P5085098393341149373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204689 (Nat.factorial (A025462 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345541.P5085098393341149373

/-!
# A345542: Numbers that are the sum of nine positive cubes in three or more ways.

The programs for A345542, there is no canonical definition to state claims against.
-/

/-! ## A345542.P17988637068755674660

`∪[A345795(n+1), A345796(n+1)]%A345795(3*n+1)`
-/

namespace A345542.P17988637068755674660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345795 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345796 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) (A345795 (3 * n + 1))

end

end A345542.P17988637068755674660

/-!
# A345543: Numbers that are the sum of nine cubes in four or more ways.

The programs for A345543, there is no canonical definition to state claims against.
-/

/-! ## A345543.P5610996009719153829

`A345796(n+1)-A000999(A203338(n+1))`
-/

namespace A345543.P5610996009719153829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345796 (n + 1) - A000999 (A203338 (n + 1)).toNat

end

end A345543.P5610996009719153829

/-!
# A345544: Numbers that are the sum of nine cubes in five or more ways.

The programs for A345544, there is no canonical definition to state claims against.
-/

/-! ## A345544.P11340468522603861658

`A345797(n+1)-A184954(A184954(n))`
-/

namespace A345544.P11340468522603861658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345797 (n + 1) - A184954 (A184954 n).toNat

end

end A345544.P11340468522603861658

/-!
# A345545: Numbers that are the sum of nine cubes in six or more ways.

The programs for A345545, there is no canonical definition to state claims against.
-/

/-! ## A345545.P15476359884902868139

`∪[A345798(n+1), A345799(n+1)]%A345801(2*(n+2))`
-/

namespace A345545.P15476359884902868139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345799 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) (A345801 (2 * (n + 2)))

end

end A345545.P15476359884902868139

/-!
# A345546: Numbers that are the sum of nine cubes in seven or more ways.

The programs for A345546, there is no canonical definition to state claims against.
-/

/-! ## A345546.P10617319888203407786

`A345799(n+1)-A034394(A309864(n))`
-/

namespace A345546.P10617319888203407786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345799 (n + 1) - A034394 (A309864 n).toNat

end

end A345546.P10617319888203407786

/-!
# A345547: Numbers that are the sum of nine cubes in eight or more ways.

The programs for A345547, there is no canonical definition to state claims against.
-/

/-! ## A345547.P11811959704802398190

`∪[A345800(n+1), A345801(n+1)]%A345801(2*(n+2))`
-/

namespace A345547.P11811959704802398190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345801 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) (A345801 (2 * (n + 2)))

end

end A345547.P11811959704802398190

/-!
# A345548: Numbers that are the sum of nine cubes in nine or more ways.

The programs for A345548, there is no canonical definition to state claims against.
-/

/-! ## A345548.P403553052113639861

`A345801(A381225(n))`
-/

namespace A345548.P403553052113639861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345801 (A381225 n).toNat

end

end A345548.P403553052113639861

/-!
# A345550: Numbers that are the sum of ten cubes in two or more ways.

The programs for A345550, there is no canonical definition to state claims against.
-/

/-! ## A345550.P10982626890375279908

`eq[0, A204689(A025463(n)!)]`
-/

namespace A345550.P10982626890375279908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204689 (Nat.factorial (A025463 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345550.P10982626890375279908

/-!
# A345552: Numbers that are the sum of ten cubes in four or more ways.

The programs for A345552, there is no canonical definition to state claims against.
-/

/-! ## A345552.P7350174487054152344

`∪[A345806(n+1), A345807(A043318(n+1))]`
-/

namespace A345552.P7350174487054152344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345806 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345807 (A043318 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345552.P7350174487054152344

/-!
# A345553: Numbers that are the sum of ten cubes in five or more ways.

The programs for A345553, there is no canonical definition to state claims against.
-/

/-! ## A345553.P15706060973093091986

`A345807(A043318(n+1))`
-/

namespace A345553.P15706060973093091986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345807 (A043318 (n + 1)).toNat

end

end A345553.P15706060973093091986

/-!
# A345554: Numbers that are the sum of ten cubes in six or more ways.

The programs for A345554, there is no canonical definition to state claims against.
-/

/-! ## A345554.P8314571804858710533

`A345544(n+4)+A008966(A037055(n))`
-/

namespace A345554.P8314571804858710533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345544 (n + 4) + A008966 (A037055 n).toNat

end

end A345554.P8314571804858710533

/-!
# A345555: Numbers that are the sum of ten cubes in seven or more ways.

The programs for A345555, there is no canonical definition to state claims against.
-/

/-! ## A345555.P7776489250207372604

`A345809(n+1)-A184955(n)%A345483(n+1)`
-/

namespace A345555.P7776489250207372604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345809 (n + 1) - Int.tmod (A184955 n) (A345483 (n + 1))

end

end A345555.P7776489250207372604

/-!
# A345556: Numbers that are the sum of ten cubes in eight or more ways.

The programs for A345556, there is no canonical definition to state claims against.
-/

/-! ## A345556.P4418803791716788180

`∪[A345810(n+1), A345811(A100793(n))]`
-/

namespace A345556.P4418803791716788180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345811 (A100793 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345556.P4418803791716788180

/-!
# A345557: Numbers that are the sum of ten cubes in nine or more ways.

The programs for A345557, there is no canonical definition to state claims against.
-/

/-! ## A345557.P10462605083190643903

`A345811(A100793(n))`
-/

namespace A345557.P10462605083190643903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345811 (A100793 n).toNat

end

end A345557.P10462605083190643903

/-!
# A345559: Numbers that are the sum of six fourth powers in two or more ways.

The programs for A345559, there is no canonical definition to state claims against.
-/

/-! ## A345559.P4769090266446047578

`∪[A345560(n+1), A345814(n+1)]`
-/

namespace A345559.P4769090266446047578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345559.P4769090266446047578

/-! ## A345559.P6049634410985975473

`A286956(A345814(n+1))`
-/

namespace A345559.P6049634410985975473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286956 (A345814 (n + 1)).toNat

end

end A345559.P6049634410985975473

/-! ## A345559.P3993785120017929782

`A345814(A187829(n+1))`
-/

namespace A345559.P3993785120017929782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345814 (A187829 (n + 1)).toNat

end

end A345559.P3993785120017929782

/-! ## A345559.P3894353551612684067

`A345814(A077168(n))`
-/

namespace A345559.P3894353551612684067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345814 (A077168 n).toNat

end

end A345559.P3894353551612684067

/-! ## A345559.P18035842298424336413

`A075617(A345814(n+1))`
-/

namespace A345559.P18035842298424336413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075617 (A345814 (n + 1)).toNat

end

end A345559.P18035842298424336413

/-!
# A345560: Numbers that are the sum of six fourth powers in three or more ways.

The programs for A345560, there is no canonical definition to state claims against.
-/

/-! ## A345560.P10976441801944010652

`∪[A345561(n+1), A345815(n+1)]`
-/

namespace A345560.P10976441801944010652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345560.P10976441801944010652

/-! ## A345560.P1485826198090883297

`A345815(A187829(n+1))`
-/

namespace A345560.P1485826198090883297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345815 (A187829 (n + 1)).toNat

end

end A345560.P1485826198090883297

/-! ## A345560.P5525054001703704415

`A345815(A077168(n))`
-/

namespace A345560.P5525054001703704415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345815 (A077168 n).toNat

end

end A345560.P5525054001703704415

/-!
# A345561: Numbers that are the sum of six fourth powers in four or more ways.

The programs for A345561, there is no canonical definition to state claims against.
-/

/-! ## A345561.P11604088044198433949

`∪[A345562(1+n), A345816(n+1)]`
-/

namespace A345561.P11604088044198433949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345562 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345816 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345561.P11604088044198433949

/-! ## A345561.P7239297007118599428

`A345816(A187829(n+1))`
-/

namespace A345561.P7239297007118599428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345816 (A187829 (n + 1)).toNat

end

end A345561.P7239297007118599428

/-! ## A345561.P14103499984080609054

`A345816(A077168(n))`
-/

namespace A345561.P14103499984080609054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345816 (A077168 n).toNat

end

end A345561.P14103499984080609054

/-! ## A345561.P7172587435810313334

`A270418(A345816(n+1))`
-/

namespace A345561.P7172587435810313334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270418 (A345816 (n + 1)).toNat

end

end A345561.P7172587435810313334

/-!
# A345562: Numbers that are the sum of six fourth powers in five or more ways.

The programs for A345562, there is no canonical definition to state claims against.
-/

/-! ## A345562.P2768811662477913244

`∪[A345563(n+1), A345817(n+1)]`
-/

namespace A345562.P2768811662477913244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345563 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345817 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345562.P2768811662477913244

/-! ## A345562.P16779726172332105835

`A345817(A032551(n+2))`
-/

namespace A345562.P16779726172332105835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345817 (A032551 (n + 2)).toNat

end

end A345562.P16779726172332105835

/-!
# A345563: Numbers that are the sum of six fourth powers in six or more ways.

The programs for A345563, there is no canonical definition to state claims against.
-/

/-! ## A345563.P6131818920385782704

`∪[A345564(n+1), A345818(n+1)]`
-/

namespace A345563.P6131818920385782704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345563.P6131818920385782704

/-!
# A345564: Numbers that are the sum of six fourth powers in seven or more ways.

The programs for A345564, there is no canonical definition to state claims against.
-/

/-! ## A345564.P9496528246356871944

`∪[A345565(1+n), A345819(n+1)]`
-/

namespace A345564.P9496528246356871944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345565 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345564.P9496528246356871944

/-!
# A345565: Numbers that are the sum of six fourth powers in eight or more ways.

The programs for A345565, there is no canonical definition to state claims against.
-/

/-! ## A345565.P10722594190481434158

`∪[A345566(n+1), A345820(n+1)]`
-/

namespace A345565.P10722594190481434158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345566 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345820 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345565.P10722594190481434158

/-!
# A345566: Numbers that are the sum of six fourth powers in nine or more ways.

The programs for A345566, there is no canonical definition to state claims against.
-/

/-! ## A345566.P6306782293622389600

`∪[A345567(n+1), A345821(n+1)]`
-/

namespace A345566.P6306782293622389600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345566.P6306782293622389600

/-!
# A345567: Numbers that are the sum of six fourth powers in ten or more ways.

The programs for A345567, there is no canonical definition to state claims against.
-/

/-! ## A345567.P18208404572991318765

`A345822(A032551(n+2))`
-/

namespace A345567.P18208404572991318765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345822 (A032551 (n + 2)).toNat

end

end A345567.P18208404572991318765

/-! ## A345567.P14186218704806857778

`A345822(A292125(n+1))`
-/

namespace A345567.P14186218704806857778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345822 (A292125 (n + 1)).toNat

end

end A345567.P14186218704806857778

/-!
# A345568: Numbers that are the sum of seven fourth powers in two or more ways.

The programs for A345568, there is no canonical definition to state claims against.
-/

/-! ## A345568.P17940830740151963851

`∪[A345569(1+n), A345824(n+1)]`
-/

namespace A345568.P17940830740151963851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345569 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345824 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345568.P17940830740151963851

/-! ## A345568.P7756935830106944476

`A345824(n+1)%A059666(n+1)`
-/

namespace A345568.P7756935830106944476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345824 (n + 1)) (A059666 (n + 1))

end

end A345568.P7756935830106944476

/-! ## A345568.P7248825449622874835

`lcm(A123271(n+2), A345824(n+1))`
-/

namespace A345568.P7248825449622874835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A123271 (n + 2)) (A345824 (n + 1))

end

end A345568.P7248825449622874835

/-! ## A345568.P7475390474116831471

`A345824(n+1)%A063058(n)`
-/

namespace A345568.P7475390474116831471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345824 (n + 1)) (A063058 n)

end

end A345568.P7475390474116831471

/-! ## A345568.P11876092028614108054

`A345824(n+1)%A054738(n)`
-/

namespace A345568.P11876092028614108054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345824 (n + 1)) (A054738 n)

end

end A345568.P11876092028614108054

/-!
# A345569: Numbers that are the sum of seven fourth powers in three or more ways.

The programs for A345569, there is no canonical definition to state claims against.
-/

/-! ## A345569.P4612847578713177982

`∪[A345570(1+n), A345825(n+1)]`
-/

namespace A345569.P4612847578713177982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345570 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345569.P4612847578713177982

/-! ## A345569.P4242500031221481318

`A345825(A292125(n+1))`
-/

namespace A345569.P4242500031221481318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345825 (A292125 (n + 1)).toNat

end

end A345569.P4242500031221481318

/-!
# A345570: Numbers that are the sum of seven fourth powers in four or more ways.

The programs for A345570, there is no canonical definition to state claims against.
-/

/-! ## A345570.P10226623468500455553

`∪[A345571(1+n), A345826(n+1)]`
-/

namespace A345570.P10226623468500455553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345571 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345570.P10226623468500455553

/-! ## A345570.P10168301209948795978

`A345826(A000005(5^n))`
-/

namespace A345570.P10168301209948795978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345826 (A000005 (5 ^ n)).toNat

end

end A345570.P10168301209948795978

/-! ## A345570.P5366687535210882971

`A345826(A032551(n+2))`
-/

namespace A345570.P5366687535210882971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345826 (A032551 (n + 2)).toNat

end

end A345570.P5366687535210882971

/-!
# A345571: Numbers that are the sum of seven fourth powers in five or more ways.

The programs for A345571, there is no canonical definition to state claims against.
-/

/-! ## A345571.P6412729466459079262

`∪[A345572(n+1), A345827(n+1)]`
-/

namespace A345571.P6412729466459079262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345827 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345571.P6412729466459079262

/-! ## A345571.P15465854568024577347

`A345827(A187829(n+1))`
-/

namespace A345571.P15465854568024577347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345827 (A187829 (n + 1)).toNat

end

end A345571.P15465854568024577347

/-! ## A345571.P15212326909190614290

`A345827(A077168(n))`
-/

namespace A345571.P15212326909190614290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345827 (A077168 n).toNat

end

end A345571.P15212326909190614290

/-! ## A345571.P3107280231959212323

`A004151(A345827(n+1))`
-/

namespace A345571.P3107280231959212323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A345827 (n + 1)).toNat

end

end A345571.P3107280231959212323

/-!
# A345572: Numbers that are the sum of seven fourth powers in six or more ways.

The programs for A345572, there is no canonical definition to state claims against.
-/

/-! ## A345572.P8723683055326251611

`∪[A345573(1+n), A345828(n+1)]`
-/

namespace A345572.P8723683055326251611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345573 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345828 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345572.P8723683055326251611

/-! ## A345572.P16345439930152912206

`A345828(A000005(5^n))`
-/

namespace A345572.P16345439930152912206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345828 (A000005 (5 ^ n)).toNat

end

end A345572.P16345439930152912206

/-! ## A345572.P13039131429662540972

`A345828(A032551(n+2))`
-/

namespace A345572.P13039131429662540972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345828 (A032551 (n + 2)).toNat

end

end A345572.P13039131429662540972

/-!
# A345573: Numbers that are the sum of seven fourth powers in seven or more ways.

The programs for A345573, there is no canonical definition to state claims against.
-/

/-! ## A345573.P8788766200626082897

`∪[A345574(1+n), A345829(n+1)]`
-/

namespace A345573.P8788766200626082897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345574 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345829 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345573.P8788766200626082897

/-!
# A345574: Numbers that are the sum of seven fourth powers in eight or more ways.

The programs for A345574, there is no canonical definition to state claims against.
-/

/-! ## A345574.P15231548509038656183

`∪[A345575(n+1), A345830(n+1)]`
-/

namespace A345574.P15231548509038656183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345575 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345830 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345574.P15231548509038656183

/-!
# A345575: Numbers that are the sum of seven fourth powers in nine or more ways.

The programs for A345575, there is no canonical definition to state claims against.
-/

/-! ## A345575.P1331380419827687454

`∪[A345576(n+1), A345831(n+1)]`
-/

namespace A345575.P1331380419827687454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345576 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345575.P1331380419827687454

/-!
# A345577: Numbers that are the sum of eight fourth powers in two or more ways.

The programs for A345577, there is no canonical definition to state claims against.
-/

/-! ## A345577.P7128631023018235760

`∪[A345578(n+1), A345834(n+1)]`
-/

namespace A345577.P7128631023018235760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345577.P7128631023018235760

/-! ## A345577.P10362350163731431796

`A345834(A122289(∑[n+1]))`
-/

namespace A345577.P10362350163731431796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345834 (A122289 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A345577.P10362350163731431796

/-! ## A345577.P8069879569980953938

`record[A345834(A319572(n)+1)]`
-/

namespace A345577.P8069879569980953938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345834 (A319572 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345577.P8069879569980953938

/-! ## A345577.P7434269424110754517

`A345834(A062399(n+1))`
-/

namespace A345577.P7434269424110754517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345834 (A062399 (n + 1)).toNat

end

end A345577.P7434269424110754517

/-! ## A345577.P1287046637499702727

`A345834(A032555(n+1))`
-/

namespace A345577.P1287046637499702727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345834 (A032555 (n + 1)).toNat

end

end A345577.P1287046637499702727

/-!
# A345578: Numbers that are the sum of eight fourth powers in three or more ways.

The programs for A345578, there is no canonical definition to state claims against.
-/

/-! ## A345578.P14417313411700475424

`∪[A345579(n+1), A345835(n+1)]`
-/

namespace A345578.P14417313411700475424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345579 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345835 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345578.P14417313411700475424

/-! ## A345578.P1133875820897437200

`A345835(A062399(n+1))`
-/

namespace A345578.P1133875820897437200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345835 (A062399 (n + 1)).toNat

end

end A345578.P1133875820897437200

/-! ## A345578.P15298754946942924409

`A345835(A032555(n+1))`
-/

namespace A345578.P15298754946942924409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345835 (A032555 (n + 1)).toNat

end

end A345578.P15298754946942924409

/-!
# A345579: Numbers that are the sum of eight fourth powers in four or more ways.

The programs for A345579, there is no canonical definition to state claims against.
-/

/-! ## A345579.P338994167301199797

`∪[A345580(n+1), A345836(n+1)]`
-/

namespace A345579.P338994167301199797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345579.P338994167301199797

/-! ## A345579.P9384692123870871042

`A345836(∑[(1-Δ[∑{digits}[n, #]])!])`
-/

namespace A345579.P9384692123870871042
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (1 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345836 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A345579.P9384692123870871042

/-!
# A345580: Numbers that are the sum of eight fourth powers in five or more ways.

The programs for A345580, there is no canonical definition to state claims against.
-/

/-! ## A345580.P16859664606345718832

`∪[A345581(n+1), A345837(n+1)]`
-/

namespace A345580.P16859664606345718832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345837 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345580.P16859664606345718832

/-! ## A345580.P4000376352850283224

`A345837(A062399(n+1))`
-/

namespace A345580.P4000376352850283224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345837 (A062399 (n + 1)).toNat

end

end A345580.P4000376352850283224

/-! ## A345580.P14968355704033227834

`A345837(A032555(n+1))`
-/

namespace A345580.P14968355704033227834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345837 (A032555 (n + 1)).toNat

end

end A345580.P14968355704033227834

/-!
# A345581: Numbers that are the sum of eight fourth powers in six or more ways.

The programs for A345581, there is no canonical definition to state claims against.
-/

/-! ## A345581.P5408119474240941474

`∪[A345582(n+1), A345838(n+1)]`
-/

namespace A345581.P5408119474240941474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345582 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345581.P5408119474240941474

/-! ## A345581.P14871211630428087872

`A345838(A032551(n+2))`
-/

namespace A345581.P14871211630428087872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345838 (A032551 (n + 2)).toNat

end

end A345581.P14871211630428087872

/-!
# A345582: Numbers that are the sum of eight fourth powers in seven or more ways.

The programs for A345582, there is no canonical definition to state claims against.
-/

/-! ## A345582.P13286516192582750818

`∪[A345583(n+1), A345839(n+1)]`
-/

namespace A345582.P13286516192582750818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345582.P13286516192582750818

/-! ## A345582.P8880020695610192741

`A345839(A187829(n+1))`
-/

namespace A345582.P8880020695610192741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345839 (A187829 (n + 1)).toNat

end

end A345582.P8880020695610192741

/-! ## A345582.P14844853622517194291

`A345839(A077168(n))`
-/

namespace A345582.P14844853622517194291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345839 (A077168 n).toNat

end

end A345582.P14844853622517194291

/-!
# A345583: Numbers that are the sum of eight fourth powers in eight or more ways.

The programs for A345583, there is no canonical definition to state claims against.
-/

/-! ## A345583.P9139094373733697428

`∪[A345584(n+1), A345840(n+1)]`
-/

namespace A345583.P9139094373733697428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345840 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345583.P9139094373733697428

/-!
# A345584: Numbers that are the sum of eight fourth powers in nine or more ways.

The programs for A345584, there is no canonical definition to state claims against.
-/

/-! ## A345584.P6535745808272649969

`∪[A345585(n+1), A345841(n+1)]`
-/

namespace A345584.P6535745808272649969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345584.P6535745808272649969

/-!
# A345585: Numbers that are the sum of eight fourth powers in ten or more ways.

The programs for A345585, there is no canonical definition to state claims against.
-/

/-! ## A345585.P4668409785771619241

`A345842(A292125(n+1))`
-/

namespace A345585.P4668409785771619241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345842 (A292125 (n + 1)).toNat

end

end A345585.P4668409785771619241

/-! ## A345585.P11202803794882351874

`A345842(n+1)^A102233(n)!`
-/

namespace A345585.P11202803794882351874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345842 (n + 1) ^ Nat.factorial (A102233 n).toNat

end

end A345585.P11202803794882351874

/-!
# A345586: Numbers that are the sum of nine fourth powers in two or more ways.

The programs for A345586, there is no canonical definition to state claims against.
-/

/-! ## A345586.P10649925747375529172

`∪[A345587(n+1), A345844(n+1)]`
-/

namespace A345586.P10649925747375529172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345587 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345586.P10649925747375529172

/-! ## A345586.P4003975638106141062

`A345844(∑[A058276(n)!])`
-/

namespace A345586.P4003975638106141062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A058276 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345844 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A345586.P4003975638106141062

/-! ## A345586.P15846001001224231117

`record[A345844(A261283(n)+1)]`
-/

namespace A345586.P15846001001224231117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345844 (A261283 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345586.P15846001001224231117

/-! ## A345586.P9720942618546631767

`record[A345844(A001222(n+2))]`
-/

namespace A345586.P9720942618546631767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345844 (A001222 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345586.P9720942618546631767

/-! ## A345586.P13407030503734601168

`A345844(A187829(n+1))`
-/

namespace A345586.P13407030503734601168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345844 (A187829 (n + 1)).toNat

end

end A345586.P13407030503734601168

/-!
# A345587: Numbers that are the sum of nine fourth powers in three or more ways.

The programs for A345587, there is no canonical definition to state claims against.
-/

/-! ## A345587.P15669187502762132909

`∪[A345588(n+1), A345845(n+1)]`
-/

namespace A345587.P15669187502762132909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345587.P15669187502762132909

/-! ## A345587.P8671042815130542170

`A345845(A187829(n+1))`
-/

namespace A345587.P8671042815130542170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345845 (A187829 (n + 1)).toNat

end

end A345587.P8671042815130542170

/-! ## A345587.P7669987581647232305

`A345845(A077168(n))`
-/

namespace A345587.P7669987581647232305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345845 (A077168 n).toNat

end

end A345587.P7669987581647232305

/-! ## A345587.P7068681230203671581

`A286956(A345845(n+1))`
-/

namespace A345587.P7068681230203671581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286956 (A345845 (n + 1)).toNat

end

end A345587.P7068681230203671581

/-!
# A345588: Numbers that are the sum of nine fourth powers in four or more ways.

The programs for A345588, there is no canonical definition to state claims against.
-/

/-! ## A345588.P14434950849039735457

`∪[A345589(n+1), A345846(n+1)]`
-/

namespace A345588.P14434950849039735457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345589 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345588.P14434950849039735457

/-! ## A345588.P15480766286974748865

`A345846(A062399(n+1))`
-/

namespace A345588.P15480766286974748865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345846 (A062399 (n + 1)).toNat

end

end A345588.P15480766286974748865

/-! ## A345588.P2989623983617172969

`A345846(A032555(n+1))`
-/

namespace A345588.P2989623983617172969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345846 (A032555 (n + 1)).toNat

end

end A345588.P2989623983617172969

/-!
# A345589: Numbers that are the sum of nine fourth powers in five or more ways.

The programs for A345589, there is no canonical definition to state claims against.
-/

/-! ## A345589.P5054097575654190480

`∪[A345590(1+n), A345847(n+1)]`
-/

namespace A345589.P5054097575654190480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345590 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345589.P5054097575654190480

/-! ## A345589.P8086063317333022308

`A345847(n+1)-A281462(A227762(3*n+2))`
-/

namespace A345589.P8086063317333022308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345847 (n + 1) - A281462 (A227762 (3 * n + 2)).toNat

end

end A345589.P8086063317333022308

/-! ## A345589.P7145316873652730695

`A345847(∏{p}[n+1, gcd(n+1, #^3)]^floor(n^(1/3))^3)`
-/

namespace A345589.P7145316873652730695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345847 (SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (n + 1) (p ^ 3) : ℕ) : ℚ) ^ (⌊(n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋ ^ 3 : ℤ))).toNat

end

end A345589.P7145316873652730695

/-!
# A345590: Numbers that are the sum of nine fourth powers in six or more ways.

The programs for A345590, there is no canonical definition to state claims against.
-/

/-! ## A345590.P10303642716371785645

`∪[A345591(1+n), A345848(n+1)]`
-/

namespace A345590.P10303642716371785645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345591 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345590.P10303642716371785645

/-! ## A345590.P16626778860477533256

`A345848(A062399(n+1))`
-/

namespace A345590.P16626778860477533256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345848 (A062399 (n + 1)).toNat

end

end A345590.P16626778860477533256

/-! ## A345590.P1998495272839459458

`A345848(A032555(n+1))`
-/

namespace A345590.P1998495272839459458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345848 (A032555 (n + 1)).toNat

end

end A345590.P1998495272839459458

/-!
# A345591: Numbers that are the sum of nine fourth powers in seven or more ways.

The programs for A345591, there is no canonical definition to state claims against.
-/

/-! ## A345591.P563498382625998879

`∪[A345592(1+n), A345849(n+1)]`
-/

namespace A345591.P563498382625998879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345592 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345591.P563498382625998879

/-!
# A345592: Numbers that are the sum of nine fourth powers in eight or more ways.

The programs for A345592, there is no canonical definition to state claims against.
-/

/-! ## A345592.P492674546782088551

`∪[A345593(n+1), A345850(n+1)]`
-/

namespace A345592.P492674546782088551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345850 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345592.P492674546782088551

/-!
# A345593: Numbers that are the sum of nine fourth powers in nine or more ways.

The programs for A345593, there is no canonical definition to state claims against.
-/

/-! ## A345593.P8771944262869232803

`∪[A345594(1+n), A345851(n+1)]`
-/

namespace A345593.P8771944262869232803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345594 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345851 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345593.P8771944262869232803

/-!
# A345594: Numbers that are the sum of nine fourth powers in ten or more ways.

The programs for A345594, there is no canonical definition to state claims against.
-/

/-! ## A345594.P11126494219823205280

`A345852(A077168(n))`
-/

namespace A345594.P11126494219823205280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345852 (A077168 n).toNat

end

end A345594.P11126494219823205280

/-!
# A345595: Numbers that are the sum of ten fourth powers in two or more ways.

The programs for A345595, there is no canonical definition to state claims against.
-/

/-! ## A345595.P13704860990744075945

`∪[A345596(1+n), A345854(n+1)]`
-/

namespace A345595.P13704860990744075945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345596 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345595.P13704860990744075945

/-! ## A345595.P18006129757842468891

`∑{e}[A198633(n), A345854(#)]`
-/

namespace A345595.P18006129757842468891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A345854 (Nat.factorization (f1 n).natAbs p)

end

end A345595.P18006129757842468891

/-! ## A345595.P5979264413797624335

`A345854(A187829(n+1))`
-/

namespace A345595.P5979264413797624335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345854 (A187829 (n + 1)).toNat

end

end A345595.P5979264413797624335

/-! ## A345595.P5668745814285003059

`A345854(A077168(n))`
-/

namespace A345595.P5668745814285003059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345854 (A077168 n).toNat

end

end A345595.P5668745814285003059

/-! ## A345595.P5096735721520782683

`A401899(A345854(n+1))`
-/

namespace A345595.P5096735721520782683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401899 (A345854 (n + 1)).toNat

end

end A345595.P5096735721520782683

/-!
# A345596: Numbers that are the sum of ten fourth powers in three or more ways.

The programs for A345596, there is no canonical definition to state claims against.
-/

/-! ## A345596.P15346550987200329846

`∪[A345597(n+1), A345855(n+1)]`
-/

namespace A345596.P15346550987200329846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345855 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345596.P15346550987200329846

/-! ## A345596.P11574999048531902768

`A345855(A187829(n+1))`
-/

namespace A345596.P11574999048531902768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345855 (A187829 (n + 1)).toNat

end

end A345596.P11574999048531902768

/-! ## A345596.P9711749071500186125

`A345855(A077168(n))`
-/

namespace A345596.P9711749071500186125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345855 (A077168 n).toNat

end

end A345596.P9711749071500186125

/-! ## A345596.P1050874200352430263

`A075617(A345855(n+1))`
-/

namespace A345596.P1050874200352430263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075617 (A345855 (n + 1)).toNat

end

end A345596.P1050874200352430263

/-!
# A345597: Numbers that are the sum of ten fourth powers in four or more ways.

The programs for A345597, there is no canonical definition to state claims against.
-/

/-! ## A345597.P556347383629428854

`∪[A345598(n+1), A345856(n+1)]`
-/

namespace A345597.P556347383629428854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345598 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345597.P556347383629428854

/-! ## A345597.P15412737793484868677

`A345856(C(gcd(11, C(9, n))+n, n))`
-/

namespace A345597.P15412737793484868677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345856 (Nat.choose (Nat.gcd 11 (Nat.choose 9 n) + n) n)

end

end A345597.P15412737793484868677

/-!
# A345598: Numbers that are the sum of ten fourth powers in five or more ways.

The programs for A345598, there is no canonical definition to state claims against.
-/

/-! ## A345598.P7665263282100819570

`∪[A345599(1+n), A345857(n+1)]`
-/

namespace A345598.P7665263282100819570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345599 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345598.P7665263282100819570

/-!
# A345599: Numbers that are the sum of ten fourth powers in six or more ways.

The programs for A345599, there is no canonical definition to state claims against.
-/

/-! ## A345599.P15956336287819452270

`∪[A345600(n+1), A345858(n+1)]`
-/

namespace A345599.P15956336287819452270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345600 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345599.P15956336287819452270

/-! ## A345599.P10754560446962642418

`A345858(A032551(n+2))`
-/

namespace A345599.P10754560446962642418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345858 (A032551 (n + 2)).toNat

end

end A345599.P10754560446962642418

