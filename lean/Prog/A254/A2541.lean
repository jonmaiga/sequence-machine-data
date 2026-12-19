import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C006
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
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A254100: Postludic numbers: Second column of Ludic array A255127.

The programs for A254100, there is no canonical definition to state claims against.
-/

/-! ## A254100.P11608613934265140114

`A255407(A001248(n+1))`
-/

namespace A254100.P11608613934265140114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255407 (A001248 (n + 1)).toNat

end

end A254100.P11608613934265140114

/-! ## A254100.P2972488081641747364

`A276606(n)+a(n-1)` with `a(0)=4`
-/

namespace A254100.P2972488081641747364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A276606 n + a (n - 1)

end

end A254100.P2972488081641747364

/-! ## A254100.P2360417621517038491

`A256482(1+n)+A003309(n+2)`
-/

namespace A254100.P2360417621517038491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256482 (1 + n) + A003309 (n + 2)

end

end A254100.P2360417621517038491

/-! ## A254100.P5911331228648972597

`A003309(n+2)+2*A256483(n+1)`
-/

namespace A254100.P5911331228648972597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003309 (n + 2) + 2 * A256483 (n + 1)

end

end A254100.P5911331228648972597

/-! ## A254100.P7220321182725654681

`A256482(n+1)+A255324(n+2)+A008578(n+2)`
-/

namespace A254100.P7220321182725654681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256482 (n + 1) + (A255324 (n + 2) + A008578 (n + 2))

end

end A254100.P7220321182725654681

/-! ## A254100.P9096343356250583651

`A256482(n+1)+A256486(n+2)+A000959(n+2)`
-/

namespace A254100.P9096343356250583651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256482 (n + 1) + (A256486 (n + 2) + A000959 (n + 2))

end

end A254100.P9096343356250583651

/-! ## A254100.P11560722007149421592

`A256487(n+1)+A219178(n+1)`
-/

namespace A254100.P11560722007149421592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256487 (n + 1) + A219178 (n + 1)

end

end A254100.P11560722007149421592

/-! ## A254100.P11321631867570577868

`A219178(n+1)+2*A256488(n+1)`
-/

namespace A254100.P11321631867570577868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) + 2 * A256488 (n + 1)

end

end A254100.P11321631867570577868

/-! ## A254100.P17164815780274680898

`A269379(a(n-1))` with `a(0)=4`
-/

namespace A254100.P17164815780274680898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A269379 (a (n - 1)).toNat

end

end A254100.P17164815780274680898

/-! ## A254100.P2235240487781569578

`∩[A302036(n+1), A302038(n+1)]`
-/

namespace A254100.P2235240487781569578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302036 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A254100.P2235240487781569578

/-! ## A254100.P6487607702952154264

`A260741(A269370(A219178(n+2)))`
-/

namespace A254100.P6487607702952154264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260741 (A269370 (A219178 (n + 2)).toNat).toNat

end

end A254100.P6487607702952154264

/-! ## A254100.P825285040994885459

`A255127(C(n+3, 2))`
-/

namespace A254100.P825285040994885459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255127 (Nat.choose (n + 3) 2)

end

end A254100.P825285040994885459

/-! ## A254100.P6818689367110799121

`A255129(∑[n+1]+3)`
-/

namespace A254100.P6818689367110799121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255129 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A254100.P6818689367110799121

/-! ## A254100.P10729294879048668149

`eq[2, A260739(n+1)]+1`
-/

namespace A254100.P10729294879048668149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260739 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A254100.P10729294879048668149

/-! ## A254100.P15306169973081664748

`fp[A271420(n+1)]+1`
-/

namespace A254100.P15306169973081664748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271420 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A254100.P15306169973081664748

/-! ## A254100.P8463765637743950245

`eq[2, A260739(A028310(n))]`
-/

namespace A254100.P8463765637743950245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260739 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254100.P8463765637743950245

/-!
# A254101: Square array A(row,col) = A000265(A254051(row,col)).

The programs for A254101, the canonical program `A254101.P16318865568851900675` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254101 has offset 1).

The definition of A254101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254101.P17190035339198489685

`2*A254055(n+1)-1`
-/

namespace A254101.P17190035339198489685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A254055 (n + 1) - 1

end

end A254101.P17190035339198489685

namespace A254101

/-- `2*A254055(n+1)-1` -/
def P17190035339198489685.Spec : Prop :=
  ∀ n, P17190035339198489685.a n = A254101 (n + 1)

end A254101

/-! ## A254101.P16318865568851900675

`A000265(A254051(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A254101

/-- `A000265(A254051(n+1))` -/
def P16318865568851900675.Spec : Prop :=
  ∀ n, P16318865568851900675.a n = A254101 (n + 1)

theorem P16318865568851900675.correct : P16318865568851900675.Spec := by
  intro n
  simp only [A254101, Nat.add_sub_cancel]

end A254101

/-! ## A254101.P16692120249423226953

`∑{d}[A038879(n+1), A254055(n+1)-or(#, -1)]-3`
-/

namespace A254101.P16692120249423226953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A254055 (n + 1) - Int.lor (d : ℤ) (-1)) - 3

end

end A254101.P16692120249423226953

namespace A254101

/-- `∑{d}[A038879(n+1), A254055(n+1)-or(#, -1)]-3` -/
def P16692120249423226953.Spec : Prop :=
  ∀ n, P16692120249423226953.a n = A254101 (n + 1)

end A254101

/-! ## A254101.P14682773688441875743

`A254055(A000027(n+1))+A254055(n+1)-1`
-/

namespace A254101.P14682773688441875743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254055 (A000027 (n + 1)).toNat + (A254055 (n + 1) - 1)

end

end A254101.P14682773688441875743

namespace A254101

/-- `A254055(A000027(n+1))+A254055(n+1)-1` -/
def P14682773688441875743.Spec : Prop :=
  ∀ n, P14682773688441875743.a n = A254101 (n + 1)

end A254101

/-! ## A254101.P4249583928858546102

`A004273(A254055(n+1))`
-/

namespace A254101.P4249583928858546102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A254055 (n + 1)).toNat

end

end A254101.P4249583928858546102

namespace A254101

/-- `A004273(A254055(n+1))` -/
def P4249583928858546102.Spec : Prop :=
  ∀ n, P4249583928858546102.a n = A254101 (n + 1)

end A254101

/-! ## A254101.P9892966652840498839

`A161151(A135765(n+1))`
-/

namespace A254101.P9892966652840498839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161151 (A135765 (n + 1)).toNat

end

end A254101.P9892966652840498839

namespace A254101

/-- `A161151(A135765(n+1))` -/
def P9892966652840498839.Spec : Prop :=
  ∀ n, P9892966652840498839.a n = A254101 (n + 1)

end A254101

/-!
# A254102: Square array A(row,col) = A253887(A254055(row,col)) = A126760(A254101(row,col)).

The programs for A254102, there is no canonical definition to state claims against.
-/

/-! ## A254102.P2027113523645069366

`A126760(A254101(1+n))`
-/

namespace A254102.P2027113523645069366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A254101 (1 + n)).toNat

end

end A254102.P2027113523645069366

/-! ## A254102.P16020087863683400267

`A253887(A254055(1+n))`
-/

namespace A254102.P16020087863683400267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253887 (A254055 (1 + n)).toNat

end

end A254102.P16020087863683400267

/-! ## A254102.P9568080346215381871

`A126760(A254051(n+1))`
-/

namespace A254102.P9568080346215381871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A254051 (n + 1)).toNat

end

end A254102.P9568080346215381871

/-! ## A254102.P17706555206782391327

`A254048(A135765(n+1)+1)`
-/

namespace A254102.P17706555206782391327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254048 (A135765 (n + 1) + 1).toNat

end

end A254102.P17706555206782391327

/-!
# A254103: Permutation of natural numbers: a(0) = 0, a(2n) = (3*a(n))-1, a(2n+1) = floor((3*(1+a(n)))/2).

The programs for A254103, there is no canonical definition to state claims against.
-/

/-! ## A254103.P6827965555399714671

`fo[A254104(n)]`
-/

namespace A254103.P6827965555399714671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254104 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A254103.P6827965555399714671

/-!
# A254104: Permutation of natural numbers: a(0) = 0, a(3n) = 1 + 2*a(2n - 1), a(3n+1) = 1 + 2*a(2n), a(3n+2) = 2*a(n+1).

The programs for A254104, there is no canonical definition to state claims against.
-/

/-! ## A254104.P16758324547270081529

`fo[A254103(n)]`
-/

namespace A254104.P16758324547270081529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254103 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A254104.P16758324547270081529

/-!
# A254105: Dispersion of A055938; starting from its complementary sequence A005187 as the first column of square array A(row,col), read by antidiagonals A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ...

The programs for A254105, the canonical program `A254105.P17679957524053403368` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254105 has offset 1).

The definition of A254105 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254105.P17679957524053403368

`A254107(∑[char[∑[n]]]²-n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A254105

/-- `A254107(∑[char[∑[n]]]²-n)` -/
def P17679957524053403368.Spec : Prop :=
  ∀ n, P17679957524053403368.a n = A254105 (n + 1)

theorem P17679957524053403368.correct : P17679957524053403368.Spec := by
  intro n
  simp only [A254105, Nat.add_sub_cancel]

end A254105

/-! ## A254105.P9108709850881881432

`fo[A254106(n+1)-1]+1`
-/

namespace A254105.P9108709850881881432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254106 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254105.P9108709850881881432

namespace A254105

/-- `fo[A254106(n+1)-1]+1` -/
def P9108709850881881432.Spec : Prop :=
  ∀ n, (P9108709850881881432.a n : ℤ) = A254105 (n + 1)

end A254105

/-!
# A254106: Inverse permutation to A254105.

The programs for A254106, there is no canonical definition to state claims against.
-/

/-! ## A254106.P4490259762438489348

`A254108(n+1)+A254112(n+1)-A254111(n+1)`
-/

namespace A254106.P4490259762438489348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254108 (n + 1) + (A254112 (n + 1) - A254111 (n + 1))

end

end A254106.P4490259762438489348

/-! ## A254106.P2327798013412750440

`A038722(A254108(1+n))`
-/

namespace A254106.P2327798013412750440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A254108 (1 + n)).toNat

end

end A254106.P2327798013412750440

/-! ## A254106.P15341133401367105619

`A061579(A254108(1+n)-1)+1`
-/

namespace A254106.P15341133401367105619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 (A254108 (1 + n) - 1).toNat + 1

end

end A254106.P15341133401367105619

/-! ## A254106.P977540510134545750

`A127739(A254108(n+1))-A254110(n+1)`
-/

namespace A254106.P977540510134545750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127739 (A254108 (n + 1)).toNat - A254110 (n + 1)

end

end A254106.P977540510134545750

/-! ## A254106.P7928597128051135008

`fo[A254105(n+1)-1]+1`
-/

namespace A254106.P7928597128051135008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254105 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254106.P7928597128051135008

/-!
# A254107: Transposed dispersion of A055938.

The programs for A254107, the canonical program `A254107.P2033463997681992724` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254107 has offset 1).

The definition of A254107 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254107.P260762445757969596

`A254105(∑[char[∑[n]]]²-n)`
-/

namespace A254107.P260762445757969596
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254105 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A254107.P260762445757969596

namespace A254107

/-- `A254105(∑[char[∑[n]]]²-n)` -/
def P260762445757969596.Spec : Prop :=
  ∀ n, P260762445757969596.a n = A254107 (n + 1)

end A254107

/-! ## A254107.P2033463997681992724

`A005187(A130128(n+1))-A002262(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A254107

/-- `A005187(A130128(n+1))-A002262(n)` -/
def P2033463997681992724.Spec : Prop :=
  ∀ n, P2033463997681992724.a n = A254107 (n + 1)

theorem P2033463997681992724.correct : P2033463997681992724.Spec := by
  intro n
  simp only [A254107, Nat.add_sub_cancel]

end A254107

/-! ## A254107.P17151931775351936948

`fo[A254108(n+1)-1]+1`
-/

namespace A254107.P17151931775351936948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254108 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254107.P17151931775351936948

namespace A254107

/-- `fo[A254108(n+1)-1]+1` -/
def P17151931775351936948.Spec : Prop :=
  ∀ n, (P17151931775351936948.a n : ℤ) = A254107 (n + 1)

end A254107

/-!
# A254108: Inverse permutation to A254107.

The programs for A254108, there is no canonical definition to state claims against.
-/

/-! ## A254108.P16716312544346636786

`A254106(n+1)+A254111(n+1)-A254112(n+1)`
-/

namespace A254108.P16716312544346636786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254106 (n + 1) + (A254111 (n + 1) - A254112 (n + 1))

end

end A254108.P16716312544346636786

/-! ## A254108.P9376656381040488397

`A038722(A254106(1+n))`
-/

namespace A254108.P9376656381040488397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A254106 (1 + n)).toNat

end

end A254108.P9376656381040488397

/-! ## A254108.P14471406026258872104

`A061579(A254106(1+n)-1)+1`
-/

namespace A254108.P14471406026258872104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 (A254106 (1 + n) - 1).toNat + 1

end

end A254108.P14471406026258872104

/-! ## A254108.P17028278480277853769

`fo[A254107(n+1)-1]+1`
-/

namespace A254108.P17028278480277853769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254107 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254108.P17028278480277853769

/-! ## A254108.P13979358719091375407

`A254106(A254107(A254106(n+1)))`
-/

namespace A254108.P13979358719091375407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254106 (A254107 (A254106 (n + 1)).toNat).toNat

end

end A254108.P13979358719091375407

/-!
# A254110: Zero-based column index of n in A254105: if A234017(n) = 0, then a(n) = 0, otherwise a(n) = 1 + a(A234017(n)).

The programs for A254110, the canonical program `A254110.P14785946217750073186` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254110 has offset 1).

The definition of A254110 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254110.P18341936074212405186

`A254111(1+n)-1`
-/

namespace A254110.P18341936074212405186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254111 (1 + n) - 1

end

end A254110.P18341936074212405186

namespace A254110

/-- `A254111(1+n)-1` -/
def P18341936074212405186.Spec : Prop :=
  ∀ n, P18341936074212405186.a n = A254110 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18341936074212405186.correct : P18341936074212405186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254110] [A254110.P18341936074212405186.a, A254110.P14785946217750073186.a] [A005187, A005187.P3874015513960485494.a, A046699, A046699.P9378092664418736944.a, A254111, A254111.P598288694993165657.a]

end A254110

/-! ## A254110.P15963090970055107634

`val(A123390(1+n), 2)`
-/

namespace A254110.P15963090970055107634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A123390 (1 + n)).toNat 2

end

end A254110.P15963090970055107634

namespace A254110

/-- `val(A123390(1+n), 2)` -/
def P15963090970055107634.Spec : Prop :=
  ∀ n, (P15963090970055107634.a n : ℤ) = A254110 (n + 1)

end A254110

/-! ## A254110.P14867751400078306810

`val(A279338(1+n), 2)`
-/

namespace A254110.P14867751400078306810
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A279338 (1 + n)).toNat 2

end

end A254110.P14867751400078306810

namespace A254110

/-- `val(A279338(1+n), 2)` -/
def P14867751400078306810.Spec : Prop :=
  ∀ n, (P14867751400078306810.a n : ℤ) = A254110 (n + 1)

end A254110

/-! ## A254110.P16313111005410197667

`val(A279348(n+1), 2)`
-/

namespace A254110.P16313111005410197667
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A279348 (n + 1)).toNat 2

end

end A254110.P16313111005410197667

namespace A254110

/-- `val(A279348(n+1), 2)` -/
def P16313111005410197667.Spec : Prop :=
  ∀ n, (P16313111005410197667.a n : ℤ) = A254110 (n + 1)

end A254110

/-! ## A254110.P6783153189004241145

`A007814(A123390(n+1))`
-/

namespace A254110.P6783153189004241145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A123390 (n + 1)).toNat

end

end A254110.P6783153189004241145

namespace A254110

/-- `A007814(A123390(n+1))` -/
def P6783153189004241145.Spec : Prop :=
  ∀ n, P6783153189004241145.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P7251215743601247119

`A337821(A108918(n+1))`
-/

namespace A254110.P7251215743601247119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337821 (A108918 (n + 1)).toNat

end

end A254110.P7251215743601247119

namespace A254110

/-- `A337821(A108918(n+1))` -/
def P7251215743601247119.Spec : Prop :=
  ∀ n, P7251215743601247119.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P15063515219357624129

`A001511(A279343(n+1)+1)-1`
-/

namespace A254110.P15063515219357624129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A279343 (n + 1) + 1).toNat - 1

end

end A254110.P15063515219357624129

namespace A254110

/-- `A001511(A279343(n+1)+1)-1` -/
def P15063515219357624129.Spec : Prop :=
  ∀ n, P15063515219357624129.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P3122476508632635601

`A011371(A007843(n+1))-(n+1)`
-/

namespace A254110.P3122476508632635601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (A007843 (n + 1)).toNat - (n + 1 : ℤ)

end

end A254110.P3122476508632635601

namespace A254110

/-- `A011371(A007843(n+1))-(n+1)` -/
def P3122476508632635601.Spec : Prop :=
  ∀ n, P3122476508632635601.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P14785946217750073186

`A005187(A046699(n+2))-(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A254110

/-- `A005187(A046699(n+2))-(n+1)` -/
def P14785946217750073186.Spec : Prop :=
  ∀ n, P14785946217750073186.a n = A254110 (n + 1)

theorem P14785946217750073186.correct : P14785946217750073186.Spec := by
  intro n
  simp only [A254110, Nat.add_sub_cancel]

end A254110

/-! ## A254110.P6823283159196961125

`val(A233277(n+1), 2)`
-/

namespace A254110.P6823283159196961125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A233277 (n + 1)).toNat 2

end

end A254110.P6823283159196961125

namespace A254110

/-- `val(A233277(n+1), 2)` -/
def P6823283159196961125.Spec : Prop :=
  ∀ n, (P6823283159196961125.a n : ℤ) = A254110 (n + 1)

end A254110

/-! ## A254110.P6130662938414948261

`A091090(A233275(n+1))-1`
-/

namespace A254110.P6130662938414948261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A233275 (n + 1)).toNat - 1

end

end A254110.P6130662938414948261

namespace A254110

/-- `A091090(A233275(n+1))-1` -/
def P6130662938414948261.Spec : Prop :=
  ∀ n, P6130662938414948261.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P14107023009868139739

`A265332(A276346(n+1))-1`
-/

namespace A254110.P14107023009868139739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (A276346 (n + 1)).toNat - 1

end

end A254110.P14107023009868139739

namespace A254110

/-- `A265332(A276346(n+1))-1` -/
def P14107023009868139739.Spec : Prop :=
  ∀ n, P14107023009868139739.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P13329498039171935465

`A254111(n+2)%A254111(n+1)`
-/

namespace A254110.P13329498039171935465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A254111 (n + 2)) (A254111 (n + 1))

end

end A254110.P13329498039171935465

namespace A254110

/-- `A254111(n+2)%A254111(n+1)` -/
def P13329498039171935465.Spec : Prop :=
  ∀ n, P13329498039171935465.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P4033016285989842054

`A354223(A080578(n+2))-1`
-/

namespace A254110.P4033016285989842054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354223 (A080578 (n + 2)).toNat - 1

end

end A254110.P4033016285989842054

namespace A254110

/-- `A354223(A080578(n+2))-1` -/
def P4033016285989842054.Spec : Prop :=
  ∀ n, P4033016285989842054.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P4871180682912670925

`A200748(n)%A254111(n+1)`
-/

namespace A254110.P4871180682912670925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A254111 (n + 1))

end

end A254110.P4871180682912670925

namespace A254110

/-- `A200748(n)%A254111(n+1)` -/
def P4871180682912670925.Spec : Prop :=
  ∀ n, P4871180682912670925.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P7760005462827965673

`A058197(n+1)%A254111(n+1)`
-/

namespace A254110.P7760005462827965673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058197 (n + 1)) (A254111 (n + 1))

end

end A254110.P7760005462827965673

namespace A254110

/-- `A058197(n+1)%A254111(n+1)` -/
def P7760005462827965673.Spec : Prop :=
  ∀ n, P7760005462827965673.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P1626633685564344918

`A000989(A354047(n+1))`
-/

namespace A254110.P1626633685564344918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000989 (A354047 (n + 1)).toNat

end

end A254110.P1626633685564344918

namespace A254110

/-- `A000989(A354047(n+1))` -/
def P1626633685564344918.Spec : Prop :=
  ∀ n, P1626633685564344918.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P13962778995982438907

`A001511(A279338(n+1))-1`
-/

namespace A254110.P13962778995982438907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A279338 (n + 1)).toNat - 1

end

end A254110.P13962778995982438907

namespace A254110

/-- `A001511(A279338(n+1))-1` -/
def P13962778995982438907.Spec : Prop :=
  ∀ n, P13962778995982438907.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P16260495351867885425

`A002260(A254108(n+1))-1`
-/

namespace A254110.P16260495351867885425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A254108 (n + 1)).toNat - 1

end

end A254110.P16260495351867885425

namespace A254110

/-- `A002260(A254108(n+1))-1` -/
def P16260495351867885425.Spec : Prop :=
  ∀ n, P16260495351867885425.a n = A254110 (n + 1)

end A254110

/-! ## A254110.P17865077512363990652

`A004736(A254106(n+1))-1`
-/

namespace A254110.P17865077512363990652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A254106 (n + 1)).toNat - 1

end

end A254110.P17865077512363990652

namespace A254110

/-- `A004736(A254106(n+1))-1` -/
def P17865077512363990652.Spec : Prop :=
  ∀ n, P17865077512363990652.a n = A254110 (n + 1)

end A254110

/-!
# A254111: One-based column index of n in A254105: If A234017(n) = 0, then a(n) = 1, otherwise a(n) = 1 + a(A234017(n)).

The programs for A254111, the canonical program `A254111.P598288694993165657` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254111 has offset 1).

The definition of A254111 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254111.P598288694993165657

`A254110(1+n)+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A254111

/-- `A254110(1+n)+1` -/
def P598288694993165657.Spec : Prop :=
  ∀ n, P598288694993165657.a n = A254111 (n + 1)

theorem P598288694993165657.correct : P598288694993165657.Spec := by
  intro n
  simp only [A254111, Nat.add_sub_cancel]

end A254111

/-! ## A254111.P4964709494766354254

`Δ[n+a(A234016(n))]` with `a(0)=0`
-/

namespace A254111.P4964709494766354254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  n + f1 (A234016 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A254111.P4964709494766354254

namespace A254111

/-- `Δ[n+a(A234016(n))]` -/
def P4964709494766354254.Spec : Prop :=
  ∀ n, P4964709494766354254.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P2536168357734932399

`val(A123390(1+n), 2)+1`
-/

namespace A254111.P2536168357734932399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A123390 (1 + n)).toNat 2 + 1

end

end A254111.P2536168357734932399

namespace A254111

/-- `val(A123390(1+n), 2)+1` -/
def P2536168357734932399.Spec : Prop :=
  ∀ n, (P2536168357734932399.a n : ℤ) = A254111 (n + 1)

end A254111

/-! ## A254111.P6608391405514927505

`val(A279338(1+n), 2)+1`
-/

namespace A254111.P6608391405514927505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A279338 (1 + n)).toNat 2 + 1

end

end A254111.P6608391405514927505

namespace A254111

/-- `val(A279338(1+n), 2)+1` -/
def P6608391405514927505.Spec : Prop :=
  ∀ n, (P6608391405514927505.a n : ℤ) = A254111 (n + 1)

end A254111

/-! ## A254111.P11064399781709694109

`val(A279348(n+1), 2)+1`
-/

namespace A254111.P11064399781709694109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A279348 (n + 1)).toNat 2 + 1

end

end A254111.P11064399781709694109

namespace A254111

/-- `val(A279348(n+1), 2)+1` -/
def P11064399781709694109.Spec : Prop :=
  ∀ n, (P11064399781709694109.a n : ℤ) = A254111 (n + 1)

end A254111

/-! ## A254111.P4585122819623633997

`A001511(A123390(n+1))`
-/

namespace A254111.P4585122819623633997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A123390 (n + 1)).toNat

end

end A254111.P4585122819623633997

namespace A254111

/-- `A001511(A123390(n+1))` -/
def P4585122819623633997.Spec : Prop :=
  ∀ n, P4585122819623633997.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P453508621700189977

`A089309(A108918(n+1))`
-/

namespace A254111.P453508621700189977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A108918 (n + 1)).toNat

end

end A254111.P453508621700189977

namespace A254111

/-- `A089309(A108918(n+1))` -/
def P453508621700189977.Spec : Prop :=
  ∀ n, P453508621700189977.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P10365539568866747610

`A011371(Δ[A029715(n)])-n`
-/

namespace A254111.P10365539568866747610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029715 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (f1 (n + 1) - f1 n).toNat - (n : ℤ)

end

end A254111.P10365539568866747610

namespace A254111

/-- `A011371(Δ[A029715(n)])-n` -/
def P10365539568866747610.Spec : Prop :=
  ∀ n, P10365539568866747610.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P7942553686145103784

`A007814(2*A123390(n+1))`
-/

namespace A254111.P7942553686145103784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (2 * A123390 (n + 1)).toNat

end

end A254111.P7942553686145103784

namespace A254111

/-- `A007814(2*A123390(n+1))` -/
def P7942553686145103784.Spec : Prop :=
  ∀ n, P7942553686145103784.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P15269930920239108995

`A011371(A007843(n+1))-n`
-/

namespace A254111.P15269930920239108995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (A007843 (n + 1)).toNat - (n : ℤ)

end

end A254111.P15269930920239108995

namespace A254111

/-- `A011371(A007843(n+1))-n` -/
def P15269930920239108995.Spec : Prop :=
  ∀ n, P15269930920239108995.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P13331446486043432714

`A005187(A046699(n+2))-n`
-/

namespace A254111.P13331446486043432714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A046699 (n + 2)).toNat - (n : ℤ)

end

end A254111.P13331446486043432714

namespace A254111

/-- `A005187(A046699(n+2))-n` -/
def P13331446486043432714.Spec : Prop :=
  ∀ n, P13331446486043432714.a n = A254111 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13331446486043432714.correct : P13331446486043432714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254111] [A254111.P13331446486043432714.a, A254111.P598288694993165657.a] [A005187, A005187.P3874015513960485494.a, A046699, A046699.P9378092664418736944.a, A254110, A254110.P14785946217750073186.a]

end A254111

/-! ## A254111.P2718693640021858095

`A005187(∑[char[A005187(n)]])-n`
-/

namespace A254111.P2718693640021858095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ)

end

end A254111.P2718693640021858095

namespace A254111

/-- `A005187(∑[char[A005187(n)]])-n` -/
def P2718693640021858095.Spec : Prop :=
  ∀ n, P2718693640021858095.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P13483236420023234059

`A007814(A279343(n+1)+1)+1`
-/

namespace A254111.P13483236420023234059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A279343 (n + 1) + 1).toNat + 1

end

end A254111.P13483236420023234059

namespace A254111

/-- `A007814(A279343(n+1)+1)+1` -/
def P13483236420023234059.Spec : Prop :=
  ∀ n, P13483236420023234059.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P5612227117407840733

`A011371(A055938(n+1)-n)-n`
-/

namespace A254111.P5612227117407840733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (A055938 (n + 1) - (n : ℤ)).toNat - (n : ℤ)

end

end A254111.P5612227117407840733

namespace A254111

/-- `A011371(A055938(n+1)-n)-n` -/
def P5612227117407840733.Spec : Prop :=
  ∀ n, P5612227117407840733.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P3191371038384637037

`min(A354223(n+1), A354223(n+2))`
-/

namespace A254111.P3191371038384637037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A354223 (n + 1)) (A354223 (n + 2))

end

end A254111.P3191371038384637037

namespace A254111

/-- `min(A354223(n+1), A354223(n+2))` -/
def P3191371038384637037.Spec : Prop :=
  ∀ n, P3191371038384637037.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P9467645383559688046

`A005187(A007843(n+1))-A055938(n+1)`
-/

namespace A254111.P9467645383559688046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A007843 (n + 1)).toNat - A055938 (n + 1)

end

end A254111.P9467645383559688046

namespace A254111

/-- `A005187(A007843(n+1))-A055938(n+1)` -/
def P9467645383559688046.Spec : Prop :=
  ∀ n, P9467645383559688046.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P3020523846870076957

`A100661(n+1)-A048881(A100661(n+1)+n)`
-/

namespace A254111.P3020523846870076957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100661 (n + 1) - A048881 (A100661 (n + 1) + (n : ℤ)).toNat

end

end A254111.P3020523846870076957

namespace A254111

/-- `A100661(n+1)-A048881(A100661(n+1)+n)` -/
def P3020523846870076957.Spec : Prop :=
  ∀ n, P3020523846870076957.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P9281421547849301026

`A005187(A045412(n+1)-n)-A045412(n+1)`
-/

namespace A254111.P9281421547849301026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A045412 (n + 1) - (n : ℤ)).toNat - A045412 (n + 1)

end

end A254111.P9281421547849301026

namespace A254111

/-- `A005187(A045412(n+1)-n)-A045412(n+1)` -/
def P9281421547849301026.Spec : Prop :=
  ∀ n, P9281421547849301026.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P10852272437160878281

`A254112(n+1)+A254108(n+1)-A254106(n+1)`
-/

namespace A254111.P10852272437160878281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254112 (n + 1) + A254108 (n + 1) - A254106 (n + 1)

end

end A254111.P10852272437160878281

namespace A254111

/-- `A254112(n+1)+A254108(n+1)-A254106(n+1)` -/
def P10852272437160878281.Spec : Prop :=
  ∀ n, P10852272437160878281.a n = A254111 (n + 1)

end A254111

/-! ## A254111.P7685702761329700215

`A091090(A233275(n+1))`
-/

namespace A254111.P7685702761329700215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A233275 (n + 1)).toNat

end

end A254111.P7685702761329700215

namespace A254111

/-- `A091090(A233275(n+1))` -/
def P7685702761329700215.Spec : Prop :=
  ∀ n, P7685702761329700215.a n = A254111 (n + 1)

end A254111

/-!
# A254112: Row index of n in A254105: If A234017(n) = 0, then a(n) = A213714(n), otherwise a(n) = a(A234017(n)).

The programs for A254112, there is no canonical definition to state claims against.
-/

/-! ## A254112.P10828065484213227445

`col(A254106(n+1)-1)+1`
-/

namespace A254112.P10828065484213227445
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A254106 (n + 1) - 1).toNat + 1

end

end A254112.P10828065484213227445

/-! ## A254112.P6232701452734502314

`A254106(n+1)+A254111(n+1)-A254108(n+1)`
-/

namespace A254112.P6232701452734502314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254106 (n + 1) + (A254111 (n + 1) - A254108 (n + 1))

end

end A254112.P6232701452734502314

/-! ## A254112.P5125151953223429838

`A002260(A254106(1+n))`
-/

namespace A254112.P5125151953223429838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A254106 (1 + n)).toNat

end

end A254112.P5125151953223429838

/-! ## A254112.P9387907231062586992

`A004736(A254108(n+1))`
-/

namespace A254112.P9387907231062586992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A254108 (n + 1)).toNat

end

end A254112.P9387907231062586992

/-! ## A254112.P2480156355986929171

`A002024(A254108(n+1))-A254110(n+1)`
-/

namespace A254112.P2480156355986929171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A254108 (n + 1)).toNat - A254110 (n + 1)

end

end A254112.P2480156355986929171

/-! ## A254112.P2696094601922217010

`A002024(A254106(n+1))-A254110(n+1)`
-/

namespace A254112.P2696094601922217010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A254106 (n + 1)).toNat - A254110 (n + 1)

end

end A254112.P2696094601922217010

/-! ## A254112.P5684180480823817066

`A279339(A064989(A279338(n+1)))`
-/

namespace A254112.P5684180480823817066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279339 (A064989 (A279338 (n + 1)).toNat).toNat

end

end A254112.P5684180480823817066

/-! ## A254112.P16075312993751226990

`A279349(A268674(A279348(n+1)))`
-/

namespace A254112.P16075312993751226990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279349 (A268674 (A279348 (n + 1)).toNat).toNat

end

end A254112.P16075312993751226990

/-!
# A254113: a(n) = A010059(A255056(n)).

The programs for A254113, there is no canonical definition to state claims against.
-/

/-! ## A254113.P824462977763425321

`A010059(A255056(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254113.P824462977763425321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A255056 n).toNat

end

end A254113.P824462977763425321

/-! ## A254113.P10949761898025911868

`1-A254114(n)`
-/

namespace A254113.P10949761898025911868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A254114 n

end

end A254113.P10949761898025911868

/-! ## A254113.P14571037618822664902

`A010051(A254114(n)+A151800(n+4))`
-/

namespace A254113.P14571037618822664902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A254114 n + A151800 (n + 4)).toNat

end

end A254113.P14571037618822664902

/-! ## A254113.P4899030514201928297

`A000035(A254114(n)+2*n+1)`
-/

namespace A254113.P4899030514201928297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A254114 n + (2 * n + 1 : ℤ)).toNat

end

end A254113.P4899030514201928297

/-! ## A254113.P2983055406901489331

`1-A010060(A255057(n))`
-/

namespace A254113.P2983055406901489331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010060 (A255057 n).toNat

end

end A254113.P2983055406901489331

/-! ## A254113.P12858220505057755287

`2-A001285(A255056(n)/2)`
-/

namespace A254113.P12858220505057755287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A001285 (SequenceMachineLib.roundAway ((A255056 n : ℚ) / 2)).toNat

end

end A254113.P12858220505057755287

/-! ## A254113.P9836967454823314370

`A010060(A255056(n)+1)`
-/

namespace A254113.P9836967454823314370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A255056 n + 1).toNat

end

end A254113.P9836967454823314370

/-! ## A254113.P6724011689284752219

`1-A010060(∑[A255336(n)])`
-/

namespace A254113.P6724011689284752219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255336 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010060 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A254113.P6724011689284752219

/-! ## A254113.P12412699865696828474

`A001285(A255056(n)+1)-1`
-/

namespace A254113.P12412699865696828474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A255056 n + 1).toNat - 1

end

end A254113.P12412699865696828474

/-! ## A254113.P12379059075909531755

`1-A095190(A255056(n)+1)`
-/

namespace A254113.P12379059075909531755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A095190 (A255056 n + 1).toNat

end

end A254113.P12379059075909531755

/-!
# A254114: a(n) = A010060(A255056(n)).

The programs for A254114, there is no canonical definition to state claims against.
-/

/-! ## A254114.P599598226608324743

`A010060(A255056(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254114.P599598226608324743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A255056 n).toNat

end

end A254114.P599598226608324743

/-! ## A254114.P13264593653986496673

`1-A254113(n)`
-/

namespace A254114.P13264593653986496673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A254113 n

end

end A254114.P13264593653986496673

/-! ## A254114.P6329647897152424595

`A254377(A255056(n)+1)`
-/

namespace A254114.P6329647897152424595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A255056 n + 1).toNat

end

end A254114.P6329647897152424595

/-! ## A254114.P11337464762178756343

`A000035(A268354(n+1)+A254113(n))`
-/

namespace A254114.P11337464762178756343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A268354 (n + 1) + A254113 n).toNat

end

end A254114.P11337464762178756343

/-! ## A254114.P6085362707126955964

`A005187(A255057(n))%2`
-/

namespace A254114.P6085362707126955964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005187 (A255057 n).toNat) 2

end

end A254114.P6085362707126955964

/-! ## A254114.P14511757894309391793

`A010059(A000069(n+1)*A254113(n))`
-/

namespace A254114.P14511757894309391793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A000069 (n + 1) * A254113 n).toNat

end

end A254114.P14511757894309391793

/-! ## A254114.P2649878748787812914

`A001285(A255056(n)/2)-1`
-/

namespace A254114.P2649878748787812914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (SequenceMachineLib.roundAway ((A255056 n : ℚ) / 2)).toNat - 1

end

end A254114.P2649878748787812914

/-! ## A254114.P8062202338923443079

`1-A010059(A255056(n)/2)`
-/

namespace A254114.P8062202338923443079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010059 (SequenceMachineLib.roundAway ((A255056 n : ℚ) / 2)).toNat

end

end A254114.P8062202338923443079

/-! ## A254114.P10600504547223334267

`A010059(A255056(n)+1)`
-/

namespace A254114.P10600504547223334267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A255056 n + 1).toNat

end

end A254114.P10600504547223334267

/-! ## A254114.P13675603451464901621

`A095190(A255056(n)+1)`
-/

namespace A254114.P13675603451464901621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095190 (A255056 n + 1).toNat

end

end A254114.P13675603451464901621

/-! ## A254114.P1920988066146515375

`2-A001285(A255056(n)+1)`
-/

namespace A254114.P1920988066146515375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A001285 (A255056 n + 1).toNat

end

end A254114.P1920988066146515375

/-! ## A254114.P15719236503391407672

`A001285(2*A255056(n))-1`
-/

namespace A254114.P15719236503391407672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (2 * A255056 n).toNat - 1

end

end A254114.P15719236503391407672

/-!
# A254115: Permutation of natural numbers: a(n) = A254104(A048673(n)).

The programs for A254115, there is no canonical definition to state claims against.
-/

/-! ## A254115.P5071070700134415019

`A254104(A048673(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254115.P5071070700134415019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254104 (A048673 (n + 1)).toNat

end

end A254115.P5071070700134415019

/-! ## A254115.P17493230564341459477

`fo[A254116(n+1)-1]+1`
-/

namespace A254115.P17493230564341459477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254116 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254115.P17493230564341459477

/-!
# A254116: Permutation of natural numbers: a(n) = A064216(A254103(n)).

The programs for A254116, there is no canonical definition to state claims against.
-/

/-! ## A254116.P8614953892478759639

`A064216(A254103(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254116.P8614953892478759639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (A254103 (n + 1)).toNat

end

end A254116.P8614953892478759639

/-! ## A254116.P2571088764930500979

`fo[A254115(n+1)-1]+1`
-/

namespace A254116.P2571088764930500979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254115 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254116.P2571088764930500979

/-!
# A254117: Permutation of natural numbers: a(n) = A254104(A249746(1+n)-1).

The programs for A254117, there is no canonical definition to state claims against.
-/

/-! ## A254117.P4057387373847654537

`(A254115(2*(n+1)+1)-1)/2`
-/

namespace A254117.P4057387373847654537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254115 (2 * (n + 1) + 1) - 1 : ℚ) / 2

end

end A254117.P4057387373847654537

/-! ## A254117.P6824217180591053557

`A254104(A249746(n+2)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254117.P6824217180591053557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254104 (A249746 (n + 2) - 1).toNat

end

end A254117.P6824217180591053557

/-! ## A254117.P4451757907857202335

`A254104(A249746(1+n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254117.P4451757907857202335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254104 (A249746 (1 + (n + 1)) - 1).toNat

end

end A254117.P4451757907857202335

/-! ## A254117.P16223311383395191835

`floor(A254115(2*n+3)/2)`
-/

namespace A254117.P16223311383395191835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A254115 (2 * n + 3) : ℚ) / 2⌋

end

end A254117.P16223311383395191835

/-! ## A254117.P2774966690201817574

`∑[Δ[A254115(2*n+1)]/2]`
-/

namespace A254117.P2774966690201817574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254115 (2 * n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254117.P2774966690201817574

/-! ## A254117.P12106175064187240312

`A014682(A254115(2*n+3)-1)`
-/

namespace A254117.P12106175064187240312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A254115 (2 * n + 3) - 1).toNat

end

end A254117.P12106175064187240312

/-! ## A254117.P15864686273936172481

`fo[A254118(n+1)-1]+1`
-/

namespace A254117.P15864686273936172481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254118 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254117.P15864686273936172481

/-! ## A254117.P7371014161871586025

`A123108(A254115(2*n+3))`
-/

namespace A254117.P7371014161871586025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A254115 (2 * n + 3)).toNat

end

end A254117.P7371014161871586025

/-! ## A254117.P6533864287758367863

`A004525(A254115(2*n+3)-1)`
-/

namespace A254117.P6533864287758367863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A254115 (2 * n + 3) - 1).toNat

end

end A254117.P6533864287758367863

/-! ## A254117.P10349435627175358555

`A110654(A254115(2*n+3)-1)`
-/

namespace A254117.P10349435627175358555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A254115 (2 * n + 3) - 1).toNat

end

end A254117.P10349435627175358555

/-! ## A254117.P4331226093742114769

`A003602(A254115(2*n+3)-2)`
-/

namespace A254117.P4331226093742114769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A254115 (2 * n + 3) - 2).toNat

end

end A254117.P4331226093742114769

/-! ## A254117.P7904325355841208191

`A008619(A254115(2*n+3)-2)`
-/

namespace A254117.P7904325355841208191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A254115 (2 * n + 3) - 2).toNat

end

end A254117.P7904325355841208191

/-! ## A254117.P11130217820962153248

`A004526(A254104(A254049(n+2)))`
-/

namespace A254117.P11130217820962153248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A254104 (A254049 (n + 2)).toNat).toNat

end

end A254117.P11130217820962153248

/-!
# A254118: Permutation of natural numbers: a(n) = A249745(1+A254103(n)) - 1.

The programs for A254118, there is no canonical definition to state claims against.
-/

/-! ## A254118.P1609305824550518867

`(A254116(2*(n+1)+1)-1)/2`
-/

namespace A254118.P1609305824550518867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254116 (2 * (n + 1) + 1) - 1 : ℚ) / 2

end

end A254118.P1609305824550518867

/-! ## A254118.P11574442523403921274

`A249745(1+A254103(n+1))-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254118.P11574442523403921274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249745 (1 + A254103 (n + 1)).toNat - 1

end

end A254118.P11574442523403921274

/-! ## A254118.P9039076101769245652

`floor(A254116(2*n+3)/2)`
-/

namespace A254118.P9039076101769245652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A254116 (2 * n + 3) : ℚ) / 2⌋

end

end A254118.P9039076101769245652

/-! ## A254118.P10619694616225649735

`fo[A254117(n+1)-1]+1`
-/

namespace A254118.P10619694616225649735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254117 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A254118.P10619694616225649735

/-! ## A254118.P17687259089201503263

`A004526(A254116(2*n+3))`
-/

namespace A254118.P17687259089201503263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A254116 (2 * n + 3)).toNat

end

end A254118.P17687259089201503263

/-! ## A254118.P3266037706279364292

`A029579(A254116(2*n+3)-3)`
-/

namespace A254118.P3266037706279364292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (A254116 (2 * n + 3) - 3).toNat

end

end A254118.P3266037706279364292

/-! ## A254118.P11684424857097740189

`A106466(A254116(2*n+3)-3)`
-/

namespace A254118.P11684424857097740189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (A254116 (2 * n + 3) - 3).toNat

end

end A254118.P11684424857097740189

/-! ## A254118.P4642138548462737112

`A285712(A254103(2*n+3))-1`
-/

namespace A254118.P4642138548462737112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285712 (A254103 (2 * n + 3)).toNat - 1

end

end A254118.P4642138548462737112

/-!
# A254119: a(n) = A213709(n) - A255071(n).

The programs for A254119, the canonical program `A254119.P11166563169654256296` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254119 has offset 1).

The definition of A254119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254119.P11166563169654256296

`A213709(n+1)-A255071(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A254119

/-- `A213709(n+1)-A255071(n+1)` -/
def P11166563169654256296.Spec : Prop :=
  ∀ n, P11166563169654256296.a n = A254119 (n + 1)

theorem P11166563169654256296.correct : P11166563169654256296.Spec := by
  intro n
  simp only [A254119, Nat.add_sub_cancel]

end A254119

/-! ## A254119.P1565285467442552347

`A213709(n+1)+A255061(n+1)-A255061(n+2)`
-/

namespace A254119.P1565285467442552347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213709 (n + 1) + (A255061 (n + 1) - A255061 (n + 2))

end

end A254119.P1565285467442552347

namespace A254119

/-- `A213709(n+1)+A255061(n+1)-A255061(n+2)` -/
def P1565285467442552347.Spec : Prop :=
  ∀ n, P1565285467442552347.a n = A254119 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1565285467442552347.correct : P1565285467442552347.Spec := by
  intro n
  simp only [A254119, Nat.add_sub_cancel, A254119.P1565285467442552347.a, A254119.P11166563169654256296.a, A213709, A213709.P17085692847900461859.a, A255061, A255061.P11875405185225927149.a, A255071, A255071.P3876478389989175484.a, A000918, A000918.P14329454465793069288.a, A071542, A071542.P16885098736669888413.a, A255072, A255072.P11066675909169792664.a, A000120, A000120.P2816527436160941581.a, A236840, A236840.P5330150570220508668.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254119

/-!
# A254120: a(n) = A254118(2^n).

The programs for A254120, there is no canonical definition to state claims against.
-/

/-! ## A254120.P3422495488960450042

`A254118(2^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254120.P3422495488960450042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254118 (2 ^ n)

end

end A254120.P3422495488960450042

/-!
# A254122: Numbers requiring two Fibonacci numbers to build using + or *.

The programs for A254122, there is no canonical definition to state claims against.
-/

/-! ## A254122.P16568658408145688227

`eq[2, A254123(1+n)]+1`
-/

namespace A254122.P16568658408145688227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A254122.P16568658408145688227

/-! ## A254122.P3913674930249751900

`eq[2, A254123(n^floor(atan(n)))]`
-/

namespace A254122.P3913674930249751900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P3913674930249751900

/-! ## A254122.P5436041392730633339

`lt[1, 2*a(A254123(n)-1)]` with `a(0)=0, a(1)=1`
-/

namespace A254122.P5436041392730633339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 * f2 (A254123 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A254122.P5436041392730633339

/-! ## A254122.P6863029300746098114

`eq[2, A254123(A028310(n))]`
-/

namespace A254122.P6863029300746098114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P6863029300746098114

/-! ## A254122.P11969189424980453720

`A020725(eq[2, A254123(n+1)])`
-/

namespace A254122.P11969189424980453720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A254122.P11969189424980453720

/-! ## A254122.P2316181628021154636

`A065475(eq[2, A254123(n+1)])`
-/

namespace A254122.P2316181628021154636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A254122.P2316181628021154636

/-! ## A254122.P11977885867747736340

`eq[2, A254123(A233583(n+1))]`
-/

namespace A254122.P11977885867747736340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P11977885867747736340

/-! ## A254122.P16292428435811640389

`eq[2, A254123(A065033(2*n))]`
-/

namespace A254122.P16292428435811640389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P16292428435811640389

/-! ## A254122.P6724230027218821019

`eq[2, A254123(A123108(2*n))]`
-/

namespace A254122.P6724230027218821019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P6724230027218821019

/-! ## A254122.P13411964128247273056

`eq[2, A254123(1-(n-A004273(n)))]`
-/

namespace A254122.P13411964128247273056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254123 (1 - ((n : ℤ) - A004273 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A254122.P13411964128247273056

/-!
# A254123: Least number of terms needed to build n from Fibonacci numbers using + and *.

The programs for A254123, there is no canonical definition to state claims against.
-/

/-! ## A254123.P10195398818493270650

`A060502(A055881(n+8)*A060112(n+2))`
-/

namespace A254123.P10195398818493270650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A055881 (n + 8) * A060112 (n + 2)).toNat

end

end A254123.P10195398818493270650

/-! ## A254123.P15106815021212482656

`A007895(Δ[A173068(n)]+n+1)`
-/

namespace A254123.P15106815021212482656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173068 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (f1 (n + 1) - f1 n + (n + 1 : ℤ)).toNat

end

end A254123.P15106815021212482656

/-! ## A254123.P16923160025886570875

`A007895(n+1)-A025437(A136868(n))`
-/

namespace A254123.P16923160025886570875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (n + 1) - A025437 (A136868 n).toNat

end

end A254123.P16923160025886570875

/-! ## A254123.P14722015967312221136

`A354582(A371176(n+1))`
-/

namespace A254123.P14722015967312221136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354582 (A371176 (n + 1)).toNat

end

end A254123.P14722015967312221136

/-! ## A254123.P6745045787925478019

`A257089(A277332(n+1))`
-/

namespace A254123.P6745045787925478019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257089 (A277332 (n + 1)).toNat

end

end A254123.P6745045787925478019

/-!
# A254124: The number of tilings of a 3 X n rectangle using integer length rectangles with at least one side of length 1, i.e., tiles are 1 X 1, 1 X 2, ..., 1 X n, 2 X 1, 3 X 1.

The programs for A254124, the canonical program `A254124.P3181535143212909741` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254124 has offset 0).

The definition of A254124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254124.P3319295696793795038

`ogf((1-8x+5x^2)/(1-12x+24x^2-5x^3))`
-/

namespace A254124.P3319295696793795038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 5] [1, -12, 24, -5] n

end

end A254124.P3319295696793795038

namespace A254124

/-- `ogf((1-8x+5x^2)/(1-12x+24x^2-5x^3))` -/
def P3319295696793795038.Spec : Prop :=
  ∀ n, P3319295696793795038.a n = A254124 n

/-- Found by the tactic `generating_function`. -/
theorem P3319295696793795038.correct : P3319295696793795038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A254124, Nat.add_sub_cancel, A254124.P3319295696793795038.a, A254124.P3181535143212909741.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A254124

/-! ## A254124.P3181535143212909741

`12*a(n-1)-24*a(n-2)+5*a(n-3)` with `a(0)=1, a(1)=4, a(2)=29`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254124

/-- `12*a(n-1)-24*a(n-2)+5*a(n-3)` -/
def P3181535143212909741.Spec : Prop :=
  ∀ n, P3181535143212909741.a n = A254124 n

theorem P3181535143212909741.correct : P3181535143212909741.Spec := by
  intro n
  simp only [A254124]

end A254124

/-! ## A254124.P8359564689242856521

`A254414(A167614(n+2))`
-/

namespace A254124.P8359564689242856521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (A167614 (n + 2)).toNat

end

end A254124.P8359564689242856521

namespace A254124

/-- `A254414(A167614(n+2))` -/
def P8359564689242856521.Spec : Prop :=
  ∀ n, P8359564689242856521.a n = A254124 n

end A254124

/-! ## A254124.P15136185048936241557

`record[A010054(n)*A254414(n+3)]`
-/

namespace A254124.P15136185048936241557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A254414 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254124.P15136185048936241557

namespace A254124

/-- `record[A010054(n)*A254414(n+3)]` -/
def P15136185048936241557.Spec : Prop :=
  ∀ n, P15136185048936241557.a n = A254124 n

end A254124

/-! ## A254124.P14316723647513932209

`A254414(∑[n+3]+n+3)`
-/

namespace A254124.P14316723647513932209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A254124.P14316723647513932209

namespace A254124

/-- `A254414(∑[n+3]+n+3)` -/
def P14316723647513932209.Spec : Prop :=
  ∀ n, P14316723647513932209.a n = A254124 n

end A254124

/-!
# A254125: The number of tilings of a 4 X n rectangle using integer length rectangles with at least one side of length 1, i.e., tiles are 1 X 1, 1 X 2, ..., 1 X n, 2 X 1, 3 X 1, 4 X 1.

The programs for A254125, the canonical program `A254125.P13773522411304624516` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254125 has offset 0).

The definition of A254125 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254125.P13773522411304624516

`ogf((1-22x+86x^2-92x^3+16x^4)/(1-30x+202x^2-396x^3+248x^4-32x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254125

/-- `ogf((1-22x+86x^2-92x^3+16x^4)/(1-30x+202x^2-396x^3+248x^4-32x^5))` -/
def P13773522411304624516.Spec : Prop :=
  ∀ n, P13773522411304624516.a n = A254125 n

theorem P13773522411304624516.correct : P13773522411304624516.Spec := by
  intro n
  simp only [A254125]

end A254125

/-! ## A254125.P3902572057351658864

`A254414(A056000(n)+14)`
-/

namespace A254125.P3902572057351658864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (A056000 n + 14).toNat

end

end A254125.P3902572057351658864

namespace A254125

/-- `A254414(A056000(n)+14)` -/
def P3902572057351658864.Spec : Prop :=
  ∀ n, P3902572057351658864.a n = A254125 n

end A254125

/-! ## A254125.P15137254878335414058

`A254414(A052905(n+2))`
-/

namespace A254125.P15137254878335414058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (A052905 (n + 2)).toNat

end

end A254125.P15137254878335414058

namespace A254125

/-- `A254414(A052905(n+2))` -/
def P15137254878335414058.Spec : Prop :=
  ∀ n, P15137254878335414058.a n = A254125 n

end A254125

/-!
# A254126: The number of tilings of a 5 X n rectangle using integer length rectangles with at least one length of size 1, i.e., tiles are 1 X 1, 1 X 2, ..., 1 X n, 2 X 1, 3 X 1, 4 X 1, 5 X 1.

The programs for A254126, there is no canonical definition to state claims against.
-/

/-! ## A254126.P2479566615502685852

`A254414(∑[5+n]+15)`
-/

namespace A254126.P2479566615502685852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A254126.P2479566615502685852

/-!
# A254127: The number of tilings of an n X n rectangle using integer length rectangles with at least one side of length 1, i.e., tiles are of size (1 X i) or (i X 1) with 1<=i<=n.

The programs for A254127, there is no canonical definition to state claims against.
-/

/-! ## A254127.P17437488322486084448

`A254414(∑[4*n])`
-/

namespace A254127.P17437488322486084448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254414 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A254127.P17437488322486084448

/-!
# A254128: Number of binary strings of length n that begin with an odd-length palindrome.

The programs for A254128, the canonical program `A254128.P15982088991823615533` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254128 has offset 0).

The definition of A254128 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254128.P15982088991823615533

`2*A094536(abs(1-n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A254128

/-- `2*A094536(abs(1-n))` -/
def P15982088991823615533.Spec : Prop :=
  ∀ n, P15982088991823615533.a n = A254128 n

theorem P15982088991823615533.correct : P15982088991823615533.Spec := by
  intro n
  simp only [A254128]

end A254128

/-! ## A254128.P17796295861704077875

`4*A094537(abs(1-n))`
-/

namespace A254128.P17796295861704077875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A094537 |1 - (n : ℤ)|.toNat

end

end A254128.P17796295861704077875

namespace A254128

/-- `4*A094537(abs(1-n))` -/
def P17796295861704077875.Spec : Prop :=
  ∀ n, P17796295861704077875.a n = A254128 n

end A254128

/-! ## A254128.P14923330401412841118

`2*A342240(A212342(n))`
-/

namespace A254128.P14923330401412841118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A342240 (A212342 n).toNat

end

end A254128.P14923330401412841118

namespace A254128

/-- `2*A342240(A212342(n))` -/
def P14923330401412841118.Spec : Prop :=
  ∀ n, P14923330401412841118.a n = A254128 n

end A254128

/-! ## A254128.P14689337117697650359

`A008586(A094537(abs(1-n)))`
-/

namespace A254128.P14689337117697650359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A094537 |1 - (n : ℤ)|.toNat).toNat

end

end A254128.P14689337117697650359

namespace A254128

/-- `A008586(A094537(abs(1-n)))` -/
def P14689337117697650359.Spec : Prop :=
  ∀ n, P14689337117697650359.a n = A254128 n

end A254128

/-! ## A254128.P14892892911869147373

`A324700(A356507(n))`
-/

namespace A254128.P14892892911869147373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324700 (A356507 n).toNat

end

end A254128.P14892892911869147373

namespace A254128

/-- `A324700(A356507(n))` -/
def P14892892911869147373.Spec : Prop :=
  ∀ n, P14892892911869147373.a n = A254128 n

end A254128

/-!
# A254131: Rectangular array A read by upward antidiagonals in which the entry in row n and column k is defined by A(n,k) = A254067(n,k) - A257499(n,k), n,k >= 1.

The programs for A254131, there is no canonical definition to state claims against.
-/

/-! ## A254131.P11810447524202575269

`A254067(n+1)-A257499(n+1)`
-/

namespace A254131.P11810447524202575269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254067 (n + 1) - A257499 (n + 1)

end

end A254131.P11810447524202575269

/-! ## A254131.P40061678003161473

`A254067(n+1)-(2*A258415(n+1)-1)`
-/

namespace A254131.P40061678003161473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254067 (n + 1) - (2 * A258415 (n + 1) - 1)

end

end A254131.P40061678003161473

/-! ## A254131.P3922361661254446514

`A254067(n+1)-A004273(A258415(n+1))`
-/

namespace A254131.P3922361661254446514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254067 (n + 1) - A004273 (A258415 (n + 1)).toNat

end

end A254131.P3922361661254446514

/-! ## A254131.P1866575195002944072

`A254067(n+1)-A005408(A258415(n+1)-1)`
-/

namespace A254131.P1866575195002944072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254067 (n + 1) - A005408 (A258415 (n + 1) - 1).toNat

end

end A254131.P1866575195002944072

/-! ## A254131.P14389457406164551145

`A254067(n+1)-A014681(2*A258415(n+1))`
-/

namespace A254131.P14389457406164551145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254067 (n + 1) - A014681 (2 * A258415 (n + 1)).toNat

end

end A254131.P14389457406164551145

/-!
# A254132: a(0)=1 and a(1)=2, then each term is x + y + x*y where x and y are the 2 last terms.

The programs for A254132, the canonical program `A254132.P10806994663292580795` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254132 has offset 0).

The definition of A254132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254132.P10806994663292580795

`a(n-1)+a(n-2)+a(n-1)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254132

/-- `a(n-1)+a(n-2)+a(n-1)*a(n-2)` -/
def P10806994663292580795.Spec : Prop :=
  ∀ n, (P10806994663292580795.a n : ℤ) = A254132 n

theorem P10806994663292580795.correct : P10806994663292580795.Spec := by
  intro n
  simp only [A254132]

end A254132

/-! ## A254132.P10013959343286418290

`(a(n-1)+1)*(a(n-2)+1)-1` with `a(0)=1, a(1)=2`
-/

namespace A254132.P10013959343286418290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (a (n - 1) + 1) * (a (n - 2) + 1) - 1

end

end A254132.P10013959343286418290

namespace A254132

/-- `(a(n-1)+1)*(a(n-2)+1)-1` -/
def P10013959343286418290.Spec : Prop :=
  ∀ n, P10013959343286418290.a n = A254132 n

end A254132

/-! ## A254132.P10210407857475733840

`lcm(a(n-1), a(n-2))+a(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A254132.P10210407857475733840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm (a (n - 1)) (a (n - 2)) + (a (n - 2) + a (n - 1))

end

end A254132.P10210407857475733840

namespace A254132

/-- `lcm(a(n-1), a(n-2))+a(n-2)+a(n-1)` -/
def P10210407857475733840.Spec : Prop :=
  ∀ n, (P10210407857475733840.a n : ℤ) = A254132 n

end A254132

/-! ## A254132.P17235140374140133613

`A000304(n+2)-1`
-/

namespace A254132.P17235140374140133613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000304 (n + 2) - 1

end

end A254132.P17235140374140133613

namespace A254132

/-- `A000304(n+2)-1` -/
def P17235140374140133613.Spec : Prop :=
  ∀ n, P17235140374140133613.a n = A254132 n

end A254132

/-! ## A254132.P17263836083726309287

`A258948(n+2)/2`
-/

namespace A254132.P17263836083726309287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258948 (n + 2) : ℚ) / 2

end

end A254132.P17263836083726309287

namespace A254132

/-- `A258948(n+2)/2` -/
def P17263836083726309287.Spec : Prop :=
  ∀ n, P17263836083726309287.a n = (A254132 n : ℚ)

end A254132

/-!
# A254136: Indices of pentagonal numbers (A000326) which are also centered hexagonal numbers (A003215).

The programs for A254136, there is no canonical definition to state claims against.
-/

/-! ## A254136.P1776881786899666679

`floor(sqrt(2)*A254137(n+1))`
-/

namespace A254136.P1776881786899666679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (A254137 (n + 1) : ℝ)⌋

end

end A254136.P1776881786899666679

/-! ## A254136.P4023200203172571647

`A251896(n+1)+A251895(n+1)`
-/

namespace A254136.P4023200203172571647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251896 (n + 1) + A251895 (n + 1)

end

end A254136.P4023200203172571647

/-! ## A254136.P9280131117854833965

`floor(A254137(n+1)+A251896(n+1)/2)`
-/

namespace A254136.P9280131117854833965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A254137 (n + 1) : ℚ) + (A251896 (n + 1) : ℚ) / 2⌋

end

end A254136.P9280131117854833965

/-! ## A254136.P35734217464666709

`A251896(n+1)+A006451(n%2+4*n)/3`
-/

namespace A254136.P35734217464666709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251896 (n + 1) : ℚ) + (A006451 (n % 2 + 4 * n) : ℚ) / 3

end

end A254136.P35734217464666709

/-! ## A254136.P15684701975831600436

`A251896(n+1)+A006451(A047615(n+1))/3`
-/

namespace A254136.P15684701975831600436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251896 (n + 1) : ℚ) + (A006451 (A047615 (n + 1)).toNat : ℚ) / 3

end

end A254136.P15684701975831600436

/-!
# A254137: Indices of centered hexagonal numbers (A003215) which are also pentagonal numbers (A000326).

The programs for A254137, there is no canonical definition to state claims against.
-/

/-! ## A254137.P3900082459397795238

`∑[3^(n%2)*A001541(2*n)]`
-/

namespace A254137.P3900082459397795238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A001541 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254137.P3900082459397795238

/-! ## A254137.P11516201397435849606

`∑[A010684(n)*A056771(n)]`
-/

namespace A254137.P11516201397435849606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A056771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254137.P11516201397435849606

/-! ## A254137.P1673409100495751877

`record[∑[A123335(A047444(1+n))]]`
-/

namespace A254137.P1673409100495751877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123335 (A047444 (1 + n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254137.P1673409100495751877

/-! ## A254137.P12816980052139963065

`∑[A001541(2*n)*A010684(n)]`
-/

namespace A254137.P12816980052139963065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 (2 * n) * A010684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254137.P12816980052139963065

/-! ## A254137.P5338596264234099066

`∑[A001541(2*n)*A176040(n+1)]`
-/

namespace A254137.P5338596264234099066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 (2 * n) * A176040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254137.P5338596264234099066

/-!
# A254142: a(n) = (9*n+10)*binomial(n+9,9)/10.

The programs for A254142, the canonical program `A254142.P2828002348033351208` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254142 has offset 0).

The definition of A254142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A254142.P2828002348033351208

`(9*n+10)*C(n+9, 9)/10`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254142

/-- `(9*n+10)*C(n+9, 9)/10` -/
def P2828002348033351208.Spec : Prop :=
  ∀ n, P2828002348033351208.a n = (A254142 n : ℚ)

end A254142

/-! ## A254142.P5443892637734188748

`ogf((1+8x)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`
-/

namespace A254142.P5443892637734188748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] n

end

end A254142.P5443892637734188748

namespace A254142

/-- `ogf((1+8x)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P5443892637734188748.Spec : Prop :=
  ∀ n, P5443892637734188748.a n = A254142 n

end A254142

/-! ## A254142.P2693954525942924138

`∑[(1+n)*C(n+8, 8)]`
-/

namespace A254142.P2693954525942924138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * Nat.choose (n + 8) 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254142.P2693954525942924138

namespace A254142

/-- `∑[(1+n)*C(n+8, 8)]` -/
def P2693954525942924138.Spec : Prop :=
  ∀ n, (P2693954525942924138.a n : ℤ) = A254142 n

end A254142

/-! ## A254142.P13332813875924776201

`(n+1)*C(n+8, 8)+a(n-1)` with `a(0)=1`
-/

namespace A254142.P13332813875924776201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * Nat.choose (n + 8) 8 + a (n - 1)

end

end A254142.P13332813875924776201

namespace A254142

/-- `(n+1)*C(n+8, 8)+a(n-1)` -/
def P13332813875924776201.Spec : Prop :=
  ∀ n, (P13332813875924776201.a n : ℤ) = A254142 n

end A254142

/-! ## A254142.P799721948423731825

`∑[(n+1)*∑[∑[∑[∑[∑[∑[∑[n+1]]]]]]]]`
-/

namespace A254142.P799721948423731825
noncomputable section

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A254142.P799721948423731825

namespace A254142

/-- `∑[(n+1)*∑[∑[∑[∑[∑[∑[∑[n+1]]]]]]]]` -/
def P799721948423731825.Spec : Prop :=
  ∀ n, (P799721948423731825.a n : ℤ) = A254142 n

end A254142

/-! ## A254142.P86346931417539781

`a(n-1)+(n+1)*A000581(n+8)` with `a(0)=1`
-/

namespace A254142.P86346931417539781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1 : ℤ) * A000581 (n + 8)

end

end A254142.P86346931417539781

namespace A254142

/-- `a(n-1)+(n+1)*A000581(n+8)` -/
def P86346931417539781.Spec : Prop :=
  ∀ n, P86346931417539781.a n = A254142 n

end A254142

/-! ## A254142.P7281216067159839581

`A056128(n+1)-(A056128(n)+A056003(n+1))`
-/

namespace A254142.P7281216067159839581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056128 (n + 1) - (A056128 n + A056003 (n + 1))

end

end A254142.P7281216067159839581

namespace A254142

/-- `A056128(n+1)-(A056128(n)+A056003(n+1))` -/
def P7281216067159839581.Spec : Prop :=
  ∀ n, P7281216067159839581.a n = A254142 n

end A254142

/-!
# A254143: Products of any two not necessarily distinct terms of A237424.

The programs for A254143, there is no canonical definition to state claims against.
-/

/-! ## A254143.P700502621295693021

`A254323(A077168(n))`
-/

namespace A254143.P700502621295693021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254323 (A077168 n).toNat

end

end A254143.P700502621295693021

/-! ## A254143.P730881282920676284

`record[A254323(A194053(n+1))]`
-/

namespace A254143.P730881282920676284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254323 (A194053 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254143.P730881282920676284

/-! ## A254143.P14626886035149753119

`A254323(n+1)%A269160(∑[2^n])`
-/

namespace A254143.P14626886035149753119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A254323 (n + 1)) (A269160 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A254143.P14626886035149753119

/-!
# A254144: a(n) = 1*6^n + 2*5^n + 3*4^n + 4*3^n + 5*2^n + 6*1^n.

The programs for A254144, the canonical program `A254144.P2458627174334544638` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254144 has offset 0).

The definition of A254144 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n+2*5^n+3*4^n+4*3^n+5*2^n+6` (program `A254144.P2458627174334544638`, by `A254144.P2458627174334544638.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A254144.P2458627174334544638

`6^n+2*5^n+3*4^n+4*3^n+5*2^n+6`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254144

/-- `6^n+2*5^n+3*4^n+4*3^n+5*2^n+6` -/
def P2458627174334544638.Spec : Prop :=
  ∀ n, (P2458627174334544638.a n : ℤ) = A254144 n

theorem P2458627174334544638.correct : P2458627174334544638.Spec := by
  intro n
  simp only [A254144]

end A254144

/-! ## A254144.P17613229873798649428

`1*6^n+2*5^n+3*4^n+4*3^n+5*2^n+6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254144.P17613229873798649428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 * 6 ^ n + 2 * 5 ^ n + 3 * 4 ^ n + 4 * 3 ^ n + 5 * 2 ^ n + 6

end

end A254144.P17613229873798649428

namespace A254144

/-- `1*6^n+2*5^n+3*4^n+4*3^n+5*2^n+6` -/
def P17613229873798649428.Spec : Prop :=
  ∀ n, (P17613229873798649428.a n : ℤ) = A254144 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17613229873798649428.correct : P17613229873798649428.Spec := by
  intro n
  simp only [A254144, Nat.add_sub_cancel, A254144.P17613229873798649428.a, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A254144

/-! ## A254144.P14842253356629583137

`6^n+2*5^n+3*4^n+4*3^n+5*2^n+6*1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A254144.P14842253356629583137
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n + 2 * 5 ^ n + 3 * 4 ^ n + 4 * 3 ^ n + 5 * 2 ^ n + 6 * 1

end

end A254144.P14842253356629583137

namespace A254144

/-- `6^n+2*5^n+3*4^n+4*3^n+5*2^n+6*1` -/
def P14842253356629583137.Spec : Prop :=
  ∀ n, (P14842253356629583137.a n : ℤ) = A254144 n

/-- Found by the tactic `unfold`. -/
theorem P14842253356629583137.correct : P14842253356629583137.Spec := by
  intro n
  simp only [A254144, Nat.add_sub_cancel, A254144.P14842253356629583137.a, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]

end A254144

/-! ## A254144.P9016355132793347529

`∑{#}[20, (col(#)+1)^n]`
-/

namespace A254144.P9016355132793347529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (SequenceMachineLib.triCol k + 1) ^ n

end

end A254144.P9016355132793347529

namespace A254144

/-- `∑{#}[20, (col(#)+1)^n]` -/
def P9016355132793347529.Spec : Prop :=
  ∀ n, (P9016355132793347529.a n : ℤ) = A254144 n

end A254144

/-! ## A254144.P475783021895220101

`abs(A254364(n)-A254463(n))`
-/

namespace A254144.P475783021895220101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254364 n - A254463 n|

end

end A254144.P475783021895220101

namespace A254144

/-- `abs(A254364(n)-A254463(n))` -/
def P475783021895220101.Spec : Prop :=
  ∀ n, P475783021895220101.a n = A254144 n

end A254144

/-! ## A254144.P15102181596791997390

`abs(A001554(n)-A254145(n))`
-/

namespace A254144.P15102181596791997390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001554 n - A254145 n|

end

end A254144.P15102181596791997390

namespace A254144

/-- `abs(A001554(n)-A254145(n))` -/
def P15102181596791997390.Spec : Prop :=
  ∀ n, P15102181596791997390.a n = A254144 n

end A254144

/-!
# A254145: a(n) = 1*7^n + 2*6^n + 3*5^n + 4*4^n + 5*3^n + 6*2^n + 7*1^n.

The programs for A254145, the canonical program `A254145.P1687355752389577353` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254145 has offset 0).

The definition of A254145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254145.P1687355752389577353

`A254144(n)+A001554(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A254145

/-- `A254144(n)+A001554(n)` -/
def P1687355752389577353.Spec : Prop :=
  ∀ n, P1687355752389577353.a n = A254145 n

theorem P1687355752389577353.correct : P1687355752389577353.Spec := by
  intro n
  simp only [A254145]

end A254145

/-! ## A254145.P873799450383960043

`A254464(n)-A254463(n)`
-/

namespace A254145.P873799450383960043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254464 n - A254463 n

end

end A254145.P873799450383960043

namespace A254145

/-- `A254464(n)-A254463(n)` -/
def P873799450383960043.Spec : Prop :=
  ∀ n, P873799450383960043.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P873799450383960043.correct : P873799450383960043.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P873799450383960043.a, A254145.P1687355752389577353.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, A254463, A254463.P7377881334045121171.a, A254464, A254464.P2241084014738837999.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P10865685474118188681

`A000420(n)+A254144(n)+A001553(n)`
-/

namespace A254145.P10865685474118188681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n + (A254144 n + A001553 n)

end

end A254145.P10865685474118188681

namespace A254145

/-- `A000420(n)+A254144(n)+A001553(n)` -/
def P10865685474118188681.Spec : Prop :=
  ∀ n, P10865685474118188681.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P10865685474118188681.correct : P10865685474118188681.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P10865685474118188681.a, A254145.P1687355752389577353.a, A000420, A000420.P3695589171832359676.a, A001553, A001553.P11361571009777096566.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P12490121811590739013

`A001553(n)+A254031(n)+A001554(n)`
-/

namespace A254145.P12490121811590739013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001553 n + (A254031 n + A001554 n)

end

end A254145.P12490121811590739013

namespace A254145

/-- `A001553(n)+A254031(n)+A001554(n)` -/
def P12490121811590739013.Spec : Prop :=
  ∀ n, P12490121811590739013.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P12490121811590739013.correct : P12490121811590739013.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P12490121811590739013.a, A254145.P1687355752389577353.a, A001553, A001553.P11361571009777096566.a, A001554, A001554.P2025650633643354615.a, A254031, A254031.P9701992009848056109.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P12780459838029658953

`A254146(n)-A001555(n)`
-/

namespace A254145.P12780459838029658953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254146 n - A001555 n

end

end A254145.P12780459838029658953

namespace A254145

/-- `A254146(n)-A001555(n)` -/
def P12780459838029658953.Spec : Prop :=
  ∀ n, P12780459838029658953.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P12780459838029658953.correct : P12780459838029658953.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P12780459838029658953.a, A254145.P1687355752389577353.a, A001554, A001554.P2025650633643354615.a, A001555, A001555.P13748076003785863365.a, A254144, A254144.P2458627174334544638.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P159973462944381608

`A001555(n)+A254144(n)-A001018(n)`
-/

namespace A254145.P159973462944381608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001555 n + (A254144 n - A001018 n)

end

end A254145.P159973462944381608

namespace A254145

/-- `A001555(n)+A254144(n)-A001018(n)` -/
def P159973462944381608.Spec : Prop :=
  ∀ n, P159973462944381608.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P159973462944381608.correct : P159973462944381608.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P159973462944381608.a, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001555, A001555.P13748076003785863365.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P1617464070489511605

`A254146(n)-(A001554(n)+A001018(n))`
-/

namespace A254145.P1617464070489511605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254146 n - (A001554 n + A001018 n)

end

end A254145.P1617464070489511605

namespace A254145

/-- `A254146(n)-(A001554(n)+A001018(n))` -/
def P1617464070489511605.Spec : Prop :=
  ∀ n, P1617464070489511605.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P1617464070489511605.correct : P1617464070489511605.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P1617464070489511605.a, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, A254146, A254146.P6523098754647194470.a, A001555, A001555.P13748076003785863365.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-! ## A254145.P15660647863618316438

`A001019(n)+A254146(n)-A001556(n)`
-/

namespace A254145.P15660647863618316438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n + (A254146 n - A001556 n)

end

end A254145.P15660647863618316438

namespace A254145

/-- `A001019(n)+A254146(n)-A001556(n)` -/
def P15660647863618316438.Spec : Prop :=
  ∀ n, P15660647863618316438.a n = A254145 n

/-- Found by the tactic `unfold_references`. -/
theorem P15660647863618316438.correct : P15660647863618316438.Spec := by
  intro n
  simp only [A254145, Nat.add_sub_cancel, A254145.P15660647863618316438.a, A254145.P1687355752389577353.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A254144, A254144.P2458627174334544638.a, A254146, A254146.P6523098754647194470.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254145

/-!
# A254146: a(n) = 1*8^n + 2*7^n + 3*6^n + 4*5^n + 5*4^n + 6*3^n + 7*2^n + 8*1^n.

The programs for A254146, the canonical program `A254146.P6523098754647194470` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254146 has offset 0).

The definition of A254146 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254146.P6523098754647194470

`A254145(n)+A001555(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A254146

/-- `A254145(n)+A001555(n)` -/
def P6523098754647194470.Spec : Prop :=
  ∀ n, P6523098754647194470.a n = A254146 n

theorem P6523098754647194470.correct : P6523098754647194470.Spec := by
  intro n
  simp only [A254146]

end A254146

/-! ## A254146.P17004734506714026110

`A001018(n)+A254145(n)+A001554(n)`
-/

namespace A254146.P17004734506714026110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n + (A254145 n + A001554 n)

end

end A254146.P17004734506714026110

namespace A254146

/-- `A001018(n)+A254145(n)+A001554(n)` -/
def P17004734506714026110.Spec : Prop :=
  ∀ n, P17004734506714026110.a n = A254146 n

/-- Found by the tactic `unfold_references`. -/
theorem P17004734506714026110.correct : P17004734506714026110.Spec := by
  intro n
  simp only [A254146, Nat.add_sub_cancel, A254146.P17004734506714026110.a, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001555, A001555.P13748076003785863365.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254146

/-! ## A254146.P2138422537327857068

`A001554(n)+A254144(n)+A001555(n)`
-/

namespace A254146.P2138422537327857068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001554 n + (A254144 n + A001555 n)

end

end A254146.P2138422537327857068

namespace A254146

/-- `A001554(n)+A254144(n)+A001555(n)` -/
def P2138422537327857068.Spec : Prop :=
  ∀ n, P2138422537327857068.a n = A254146 n

/-- Found by the tactic `unfold_references`. -/
theorem P2138422537327857068.correct : P2138422537327857068.Spec := by
  intro n
  simp only [A254146, Nat.add_sub_cancel, A254146.P2138422537327857068.a, A254146.P6523098754647194470.a, A001554, A001554.P2025650633643354615.a, A001555, A001555.P13748076003785863365.a, A254144, A254144.P2458627174334544638.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254146

/-! ## A254146.P7991723383022058938

`A254147(n)-A001556(n)`
-/

namespace A254146.P7991723383022058938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254147 n - A001556 n

end

end A254146.P7991723383022058938

namespace A254146

/-- `A254147(n)-A001556(n)` -/
def P7991723383022058938.Spec : Prop :=
  ∀ n, P7991723383022058938.a n = A254146 n

/-- Found by the tactic `unfold_references`. -/
theorem P7991723383022058938.correct : P7991723383022058938.Spec := by
  intro n
  simp only [A254146, Nat.add_sub_cancel, A254146.P7991723383022058938.a, A254146.P6523098754647194470.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A254145, A254145.P1687355752389577353.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254146

/-! ## A254146.P16010635341234743791

`A001556(n)+A254145(n)-A001019(n)`
-/

namespace A254146.P16010635341234743791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001556 n + (A254145 n - A001019 n)

end

end A254146.P16010635341234743791

namespace A254146

/-- `A001556(n)+A254145(n)-A001019(n)` -/
def P16010635341234743791.Spec : Prop :=
  ∀ n, P16010635341234743791.a n = A254146 n

/-- Found by the tactic `unfold_references`. -/
theorem P16010635341234743791.correct : P16010635341234743791.Spec := by
  intro n
  simp only [A254146, Nat.add_sub_cancel, A254146.P16010635341234743791.a, A254146.P6523098754647194470.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254146

/-! ## A254146.P1068733835857793166

`A254147(n)-(A001555(n)+A000244(n)²)`
-/

namespace A254146.P1068733835857793166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254147 n - (A001555 n + A000244 n ^ 2)

end

end A254146.P1068733835857793166

namespace A254146

/-- `A254147(n)-(A001555(n)+A000244(n)²)` -/
def P1068733835857793166.Spec : Prop :=
  ∀ n, P1068733835857793166.a n = A254146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1068733835857793166.correct : P1068733835857793166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254146] [A254146.P1068733835857793166.a, A254146.P6523098754647194470.a] [A000244, A000244.P17162167222172810417.a, A001555, A001555.P13748076003785863365.a, A254145, A254145.P1687355752389577353.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A254144, A254144.P2458627174334544638.a, A001019, A001019.P4632907595368420400.a]

end A254146

/-! ## A254146.P14045260347607741257

`A254147(n)-(A001555(n)+Δ[A002452(n)])`
-/

namespace A254146.P14045260347607741257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254147 n - (A001555 n + (f1 (n + 1) - f1 n))

end

end A254146.P14045260347607741257

namespace A254146

/-- `A254147(n)-(A001555(n)+Δ[A002452(n)])` -/
def P14045260347607741257.Spec : Prop :=
  ∀ n, P14045260347607741257.a n = A254146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14045260347607741257.correct : P14045260347607741257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254146] [A254146.P14045260347607741257.f1, A254146.P14045260347607741257.a, A254146.P6523098754647194470.a] [A001555, A001555.P13748076003785863365.a, A002452, A002452.P5938841596421156250.a, A254145, A254145.P1687355752389577353.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A254144, A254144.P2458627174334544638.a, A001019, A001019.P4632907595368420400.a]

end A254146

/-!
# A254147: a(n) = 1*9^n + 2*8^n + 3*7^n + 4*6^n + 5*5^n + 6*4^n + 7*3^n + 8*2^n + 9*1^n.

The programs for A254147, the canonical program `A254147.P9685819170958152587` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254147 has offset 0).

The definition of A254147 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254147.P9685819170958152587

`A254146(n)+A001556(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A254147

/-- `A254146(n)+A001556(n)` -/
def P9685819170958152587.Spec : Prop :=
  ∀ n, P9685819170958152587.a n = A254147 n

theorem P9685819170958152587.correct : P9685819170958152587.Spec := by
  intro n
  simp only [A254147]

end A254147

/-! ## A254147.P9571194021873847477

`A001019(n)+A254146(n)+A001555(n)`
-/

namespace A254147.P9571194021873847477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n + (A254146 n + A001555 n)

end

end A254147.P9571194021873847477

namespace A254147

/-- `A001019(n)+A254146(n)+A001555(n)` -/
def P9571194021873847477.Spec : Prop :=
  ∀ n, P9571194021873847477.a n = A254147 n

/-- Found by the tactic `unfold_references`. -/
theorem P9571194021873847477.correct : P9571194021873847477.Spec := by
  intro n
  simp only [A254147, Nat.add_sub_cancel, A254147.P9571194021873847477.a, A254147.P9685819170958152587.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254147

/-! ## A254147.P6980954604505089295

`A001555(n)+A254145(n)+A001556(n)`
-/

namespace A254147.P6980954604505089295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001555 n + (A254145 n + A001556 n)

end

end A254147.P6980954604505089295

namespace A254147

/-- `A001555(n)+A254145(n)+A001556(n)` -/
def P6980954604505089295.Spec : Prop :=
  ∀ n, P6980954604505089295.a n = A254147 n

/-- Found by the tactic `unfold_references`. -/
theorem P6980954604505089295.correct : P6980954604505089295.Spec := by
  intro n
  simp only [A254147, Nat.add_sub_cancel, A254147.P6980954604505089295.a, A254147.P9685819170958152587.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A254145, A254145.P1687355752389577353.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254147

/-! ## A254147.P1893512532966680166

`A254148(n)-A001557(n)`
-/

namespace A254147.P1893512532966680166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254148 n - A001557 n

end

end A254147.P1893512532966680166

namespace A254147

/-- `A254148(n)-A001557(n)` -/
def P1893512532966680166.Spec : Prop :=
  ∀ n, P1893512532966680166.a n = A254147 n

/-- Found by the tactic `unfold_references`. -/
theorem P1893512532966680166.correct : P1893512532966680166.Spec := by
  intro n
  simp only [A254147, Nat.add_sub_cancel, A254147.P1893512532966680166.a, A254147.P9685819170958152587.a, A001556, A001556.P2048726826330034795.a, A001557, A001557.P6866617434651115240.a, A254146, A254146.P6523098754647194470.a, A254148, A254148.P9928434026570908053.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A011557, A011557.P11220211478167790856.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254147

/-! ## A254147.P13311165802517750346

`A254148(n)-(A011557(n)+A001556(n))`
-/

namespace A254147.P13311165802517750346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254148 n - (A011557 n + A001556 n)

end

end A254147.P13311165802517750346

namespace A254147

/-- `A254148(n)-(A011557(n)+A001556(n))` -/
def P13311165802517750346.Spec : Prop :=
  ∀ n, P13311165802517750346.a n = A254147 n

/-- Found by the tactic `unfold_references`. -/
theorem P13311165802517750346.correct : P13311165802517750346.Spec := by
  intro n
  simp only [A254147, Nat.add_sub_cancel, A254147.P13311165802517750346.a, A254147.P9685819170958152587.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A254148, A254148.P9928434026570908053.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001557, A001557.P6866617434651115240.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254147

/-!
# A254148: a(n) = 9*2^n + 7*4^n + 3*8^n + 8*3^n + 2*9^n + 6*5^n + 5*6^n + 4*7^n + 10^n + 10.

The programs for A254148, the canonical program `A254148.P9928434026570908053` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254148 has offset 0).

The definition of A254148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254148.P9928434026570908053

`A254147(n)+A001557(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A254148

/-- `A254147(n)+A001557(n)` -/
def P9928434026570908053.Spec : Prop :=
  ∀ n, P9928434026570908053.a n = A254148 n

theorem P9928434026570908053.correct : P9928434026570908053.Spec := by
  intro n
  simp only [A254148]

end A254148

/-! ## A254148.P16059375299270992560

`A001556(n)+A254147(n)+A011557(n)`
-/

namespace A254148.P16059375299270992560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001556 n + (A254147 n + A011557 n)

end

end A254148.P16059375299270992560

namespace A254148

/-- `A001556(n)+A254147(n)+A011557(n)` -/
def P16059375299270992560.Spec : Prop :=
  ∀ n, P16059375299270992560.a n = A254148 n

/-- Found by the tactic `unfold_references`. -/
theorem P16059375299270992560.correct : P16059375299270992560.Spec := by
  intro n
  simp only [A254148, Nat.add_sub_cancel, A254148.P16059375299270992560.a, A254148.P9928434026570908053.a, A001556, A001556.P2048726826330034795.a, A001557, A001557.P6866617434651115240.a, A011557, A011557.P11220211478167790856.a, A254147, A254147.P9685819170958152587.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254148

/-! ## A254148.P2220476704229463553

`A001555(n)+A254147(n)+A221904(n)`
-/

namespace A254148.P2220476704229463553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001555 n + (A254147 n + A221904 n)

end

end A254148.P2220476704229463553

namespace A254148

/-- `A001555(n)+A254147(n)+A221904(n)` -/
def P2220476704229463553.Spec : Prop :=
  ∀ n, P2220476704229463553.a n = A254148 n

/-- Found by the tactic `unfold_references`. -/
theorem P2220476704229463553.correct : P2220476704229463553.Spec := by
  intro n
  simp only [A254148, Nat.add_sub_cancel, A254148.P2220476704229463553.a, A254148.P9928434026570908053.a, A001555, A001555.P13748076003785863365.a, A001557, A001557.P6866617434651115240.a, A221904, A221904.P15507213717070487276.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001019, A001019.P4632907595368420400.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254148

/-! ## A254148.P4309147272260421965

`A001556(n)+A254147(n)+Δ[A098406(n)]`
-/

namespace A254148.P4309147272260421965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098406 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001556 n + (A254147 n + (f1 (n + 1) - f1 n))

end

end A254148.P4309147272260421965

namespace A254148

/-- `A001556(n)+A254147(n)+Δ[A098406(n)]` -/
def P4309147272260421965.Spec : Prop :=
  ∀ n, P4309147272260421965.a n = A254148 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4309147272260421965.correct : P4309147272260421965.Spec := by
  sequence_tactic Tactics.window7_closers_references [A254148] [A254148.P4309147272260421965.f1, A254148.P4309147272260421965.a, A254148.P9928434026570908053.a] [A001556, A001556.P2048726826330034795.a, A001557, A001557.P6866617434651115240.a, A098406, A098406.P16729558480417905386.a, A254147, A254147.P9685819170958152587.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a]

end A254148

/-! ## A254148.P2267512185337058432

`A001556(n)+A254147(n)+Δ[A173735(n)]`
-/

namespace A254148.P2267512185337058432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001556 n + (A254147 n + (f1 (n + 1) - f1 n))

end

end A254148.P2267512185337058432

namespace A254148

/-- `A001556(n)+A254147(n)+Δ[A173735(n)]` -/
def P2267512185337058432.Spec : Prop :=
  ∀ n, P2267512185337058432.a n = A254148 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2267512185337058432.correct : P2267512185337058432.Spec := by
  sequence_tactic Tactics.window7_closers_references [A254148] [A254148.P2267512185337058432.f1, A254148.P2267512185337058432.a, A254148.P9928434026570908053.a] [A001556, A001556.P2048726826330034795.a, A001557, A001557.P6866617434651115240.a, A173735, A173735.P15068889902444485158.a, A254147, A254147.P9685819170958152587.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a]

end A254148

/-! ## A254148.P10391491225055562912

`10^n+A254147(n)+A254147(n)-A254146(n)`
-/

namespace A254148.P10391491225055562912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A254147 n + (A254147 n - A254146 n))

end

end A254148.P10391491225055562912

namespace A254148

/-- `10^n+A254147(n)+A254147(n)-A254146(n)` -/
def P10391491225055562912.Spec : Prop :=
  ∀ n, P10391491225055562912.a n = A254148 n

/-- Found by the tactic `unfold_references`. -/
theorem P10391491225055562912.correct : P10391491225055562912.Spec := by
  intro n
  simp only [A254148, Nat.add_sub_cancel, A254148.P10391491225055562912.a, A254148.P9928434026570908053.a, A001557, A001557.P6866617434651115240.a, A254146, A254146.P6523098754647194470.a, A254147, A254147.P9685819170958152587.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254148

/-! ## A254148.P15085275997284693000

`10^n+A254147(n)+A001555(n)+A000244(n)²`
-/

namespace A254148.P15085275997284693000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A254147 n + (A001555 n + A000244 n ^ 2))

end

end A254148.P15085275997284693000

namespace A254148

/-- `10^n+A254147(n)+A001555(n)+A000244(n)²` -/
def P15085275997284693000.Spec : Prop :=
  ∀ n, P15085275997284693000.a n = A254148 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15085275997284693000.correct : P15085275997284693000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254148] [A254148.P15085275997284693000.a, A254148.P9928434026570908053.a] [A000244, A000244.P17162167222172810417.a, A001555, A001555.P13748076003785863365.a, A001557, A001557.P6866617434651115240.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001019, A001019.P4632907595368420400.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a]

end A254148

/-! ## A254148.P8735909027208170697

`10^n+A254147(n)+A001555(n)+Δ[A002452(n)]`
-/

namespace A254148.P8735909027208170697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A254147 n + (A001555 n + (f1 (n + 1) - f1 n)))

end

end A254148.P8735909027208170697

namespace A254148

/-- `10^n+A254147(n)+A001555(n)+Δ[A002452(n)]` -/
def P8735909027208170697.Spec : Prop :=
  ∀ n, P8735909027208170697.a n = A254148 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8735909027208170697.correct : P8735909027208170697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254148] [A254148.P8735909027208170697.f1, A254148.P8735909027208170697.a, A254148.P9928434026570908053.a] [A001555, A001555.P13748076003785863365.a, A001557, A001557.P6866617434651115240.a, A002452, A002452.P5938841596421156250.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001019, A001019.P4632907595368420400.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a]

end A254148

/-! ## A254148.P14741107270088242580

`10^n+A254147(n)+A001550(n)+A074580(n)+A074561(n)`
-/

namespace A254148.P14741107270088242580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A254147 n + (A001550 n + (A074580 n + A074561 n)))

end

end A254148.P14741107270088242580

namespace A254148

/-- `10^n+A254147(n)+A001550(n)+A074580(n)+A074561(n)` -/
def P14741107270088242580.Spec : Prop :=
  ∀ n, P14741107270088242580.a n = A254148 n

/-- Found by the tactic `unfold_references`. -/
theorem P14741107270088242580.correct : P14741107270088242580.Spec := by
  intro n
  simp only [A254148, Nat.add_sub_cancel, A254148.P14741107270088242580.a, A254148.P9928434026570908053.a, A001550, A001550.P5500954164040164324.a, A001557, A001557.P6866617434651115240.a, A074561, A074561.P7977343402559612284.a, A074580, A074580.P17802850478880268909.a, A254147, A254147.P9685819170958152587.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254146, A254146.P6523098754647194470.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A254145, A254145.P1687355752389577353.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A254148

/-! ## A254148.P7171920897006971634

`A308477(A000217(n+10)+11)+A254147(n)`
-/

namespace A254148.P7171920897006971634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (A000217 (n + 10) + 11).toNat + A254147 n

end

end A254148.P7171920897006971634

namespace A254148

/-- `A308477(A000217(n+10)+11)+A254147(n)` -/
def P7171920897006971634.Spec : Prop :=
  ∀ n, P7171920897006971634.a n = A254148 n

end A254148

/-!
# A254150: Number of independent sets in the generalized Aztec diamond E(L_5,L_{2n-1}).

The programs for A254150, the canonical program `A254150.P16947848985667611477` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254150 has offset 0).

The definition of A254150 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A254150.P16947848985667611477

`ogf((1-4x+x^2)/(1-12x+24x^2-5x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254150

/-- `ogf((1-4x+x^2)/(1-12x+24x^2-5x^3))` -/
def P16947848985667611477.Spec : Prop :=
  ∀ n, P16947848985667611477.a n = A254150 n

theorem P16947848985667611477.correct : P16947848985667611477.Spec := by
  intro n
  simp only [A254150]

end A254150

/-! ## A254150.P9577032327706945656

`A331406(∑[n+3]+6)`
-/

namespace A254150.P9577032327706945656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331406 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A254150.P9577032327706945656

namespace A254150

/-- `A331406(∑[n+3]+6)` -/
def P9577032327706945656.Spec : Prop :=
  ∀ n, P9577032327706945656.a n = A254150 n

end A254150

/-!
# A254151: Number of independent sets in the generalized Aztec diamond E(L_7,L_{2n-1}).

The programs for A254151, there is no canonical definition to state claims against.
-/

/-! ## A254151.P18363788781308729177

`ogf((1-14x+36x^2-28x^3+4x^4)/(1-30x+202x^2-396x^3+248x^4-32x^5))`
-/

namespace A254151.P18363788781308729177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -14, 36, -28, 4] [1, -30, 202, -396, 248, -32] n

end

end A254151.P18363788781308729177

/-! ## A254151.P2582545519555538599

`A331406(A155212(n)+12)`
-/

namespace A254151.P2582545519555538599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331406 (A155212 n + 12).toNat

end

end A254151.P2582545519555538599

/-!
# A254152: Number of independent sets in the generalized Aztec diamond E(L_9,L_{2n-1}).

The programs for A254152, there is no canonical definition to state claims against.
-/

/-! ## A254152.P10451232099287658135

`A331406(A167499(n+4))`
-/

namespace A254152.P10451232099287658135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331406 (A167499 (n + 4)).toNat

end

end A254152.P10451232099287658135

/-!
# A254157: a(n) = binomial(3*n,n)^n.

The programs for A254157, the canonical program `A254157.P17019422232450659401` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A254157 has offset 0).

The definition of A254157 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(3*n, n)^n` (program `A254157.P17019422232450659401`, by `A254157.P17019422232450659401.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A254157.P17019422232450659401

`C(3*n, n)^n`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A254157

/-- `C(3*n, n)^n` -/
def P17019422232450659401.Spec : Prop :=
  ∀ n, (P17019422232450659401.a n : ℤ) = A254157 n

theorem P17019422232450659401.correct : P17019422232450659401.Spec := by
  intro n
  simp only [A254157]

end A254157

/-! ## A254157.P11587067935412575169

`A005809(n)^n`
-/

namespace A254157.P11587067935412575169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005809 n ^ n

end

end A254157.P11587067935412575169

namespace A254157

/-- `A005809(n)^n` -/
def P11587067935412575169.Spec : Prop :=
  ∀ n, P11587067935412575169.a n = A254157 n

/-- Found by the tactic `unfold_references`. -/
theorem P11587067935412575169.correct : P11587067935412575169.Spec := by
  intro n
  simp only [A254157, Nat.add_sub_cancel, A254157.P11587067935412575169.a, A254157.P17019422232450659401.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A254157

/-! ## A254157.P13644393309491244045

`sqrt(A188662(n))^n`
-/

namespace A254157.P13644393309491244045
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A188662 n : ℝ) ^ n

end

end A254157.P13644393309491244045

namespace A254157

/-- `sqrt(A188662(n))^n` -/
def P13644393309491244045.Spec : Prop :=
  ∀ n, P13644393309491244045.a n = (A254157 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13644393309491244045.correct : P13644393309491244045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A254157] [A254157.P13644393309491244045.a, A254157.P17019422232450659401.a] [A188662, A188662.P10029233221612168784.a]

end A254157

/-! ## A254157.P3177850276294358166

`A119301(∑[n])^n`
-/

namespace A254157.P3177850276294358166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119301 (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A254157.P3177850276294358166

namespace A254157

/-- `A119301(∑[n])^n` -/
def P3177850276294358166.Spec : Prop :=
  ∀ n, P3177850276294358166.a n = A254157 n

end A254157

/-! ## A254157.P7020273066853376405

`A264772(∑[n])^n`
-/

namespace A254157.P7020273066853376405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264772 (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A254157.P7020273066853376405

namespace A254157

/-- `A264772(∑[n])^n` -/
def P7020273066853376405.Spec : Prop :=
  ∀ n, P7020273066853376405.a n = A254157 n

end A254157

/-!
# A254160: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254160, there is no canonical definition to state claims against.
-/

/-! ## A254160.P3705777116291616303

`A254168(∑[4*n]+1)`
-/

namespace A254160.P3705777116291616303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254160.P3705777116291616303

/-!
# A254161: Number of (n+2)X(1+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254161, there is no canonical definition to state claims against.
-/

/-! ## A254161.P4017086886073483589

`A254168(∑[n]+1)`
-/

namespace A254161.P4017086886073483589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254161.P4017086886073483589

/-! ## A254161.P1297993126099967904

`record[A254168(n+1)/A022166(n)]`
-/

namespace A254161.P1297993126099967904
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254168 (n + 1) : ℚ) / (A022166 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254161.P1297993126099967904

/-! ## A254161.P1829682289571807655

`record[root(A254168(n+1), A143453(n))]`
-/

namespace A254161.P1829682289571807655
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A254168 (n + 1) : ℝ) ^ (1 / (A143453 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254161.P1829682289571807655

/-! ## A254161.P5450232024912314070

`record[gcd(A002262(n), A254168(n+1))]`
-/

namespace A254161.P5450232024912314070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A254168 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254161.P5450232024912314070

/-! ## A254161.P2873795663592626269

`A254457(∑[n]+1)`
-/

namespace A254161.P2873795663592626269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254457 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254161.P2873795663592626269

/-!
# A254162: Number of (n+2)X(2+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254162, there is no canonical definition to state claims against.
-/

/-! ## A254162.P16220810259975887061

`A254168(∑[n+2])`
-/

namespace A254162.P16220810259975887061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A254162.P16220810259975887061

/-! ## A254162.P16901612376610102898

`record[A254168(abs(A201163(n)))]`
-/

namespace A254162.P16901612376610102898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254162.P16901612376610102898

/-! ## A254162.P7420644558885203747

`record[A254168(Δ[A003453(n+5)])]`
-/

namespace A254162.P7420644558885203747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254162.P7420644558885203747

/-! ## A254162.P3999261095167366003

`record[gcd(A002262(n+3), A254168(n+2))]`
-/

namespace A254162.P3999261095167366003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 (n + 3)) (A254168 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254162.P3999261095167366003

/-! ## A254162.P9460419965427575413

`record[A254168(A198453(n+1))]`
-/

namespace A254162.P9460419965427575413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A198453 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254162.P9460419965427575413

/-!
# A254163: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254163, there is no canonical definition to state claims against.
-/

/-! ## A254163.P5378580949465227841

`A254168(∑[n+3]+1)`
-/

namespace A254163.P5378580949465227841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254163.P5378580949465227841

/-! ## A254163.P2329938362293159185

`record[A254168(A198464(n+1))]`
-/

namespace A254163.P2329938362293159185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254163.P2329938362293159185

/-!
# A254164: Number of (n+2)X(4+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254164, there is no canonical definition to state claims against.
-/

/-! ## A254164.P13734018260255856447

`A254168(A141214(n+1))`
-/

namespace A254164.P13734018260255856447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A141214 (n + 1)).toNat

end

end A254164.P13734018260255856447

/-!
# A254165: Number of (n+2)X(5+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254165, there is no canonical definition to state claims against.
-/

/-! ## A254165.P2719688449825467446

`A254168(Δ[A264443(n)])`
-/

namespace A254165.P2719688449825467446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (f1 (n + 1) - f1 n).toNat

end

end A254165.P2719688449825467446

/-!
# A254166: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254166, there is no canonical definition to state claims against.
-/

/-! ## A254166.P13146270953855034089

`A254168(A052905(n+3))`
-/

namespace A254166.P13146270953855034089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A052905 (n + 3)).toNat

end

end A254166.P13146270953855034089

/-!
# A254167: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254167, there is no canonical definition to state claims against.
-/

/-! ## A254167.P7741015536715341793

`A254168(A055999(n+4))`
-/

namespace A254167.P7741015536715341793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A055999 (n + 4)).toNat

end

end A254167.P7741015536715341793

/-!
# A254169: Number of (2+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254169, there is no canonical definition to state claims against.
-/

/-! ## A254169.P13383582119297595153

`A254168(∑[n+1]+2)`
-/

namespace A254169.P13383582119297595153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A254169.P13383582119297595153

/-! ## A254169.P12058015436043614053

`record[A254168(A257506(n+1)+2)]`
-/

namespace A254169.P12058015436043614053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A257506 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254169.P12058015436043614053

/-! ## A254169.P4503706579528190536

`record[root(A254168(n+2), A143453(n))]`
-/

namespace A254169.P4503706579528190536
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A254168 (n + 2) : ℝ) ^ (1 / (A143453 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254169.P4503706579528190536

/-! ## A254169.P16993990310259424798

`record[gcd(A002262(n), A254168(n+2))]`
-/

namespace A254169.P16993990310259424798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A254168 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254169.P16993990310259424798

/-!
# A254170: Number of (3+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254170, there is no canonical definition to state claims against.
-/

/-! ## A254170.P6519087370420853103

`A254168(∑[n+2]+4)`
-/

namespace A254170.P6519087370420853103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A254170.P6519087370420853103

/-!
# A254171: Number of (4+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254171, there is no canonical definition to state claims against.
-/

/-! ## A254171.P1503642233573046549

`A254168(A141214(n)+7)`
-/

namespace A254171.P1503642233573046549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A141214 n + 7).toNat

end

end A254171.P1503642233573046549

/-!
# A254172: Number of (5+2) X (n+2) 0..1 arrays with every 3 X 3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254172, there is no canonical definition to state claims against.
-/

/-! ## A254172.P6728834967115554330

`A254168(A167499(n+3))`
-/

namespace A254172.P6728834967115554330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A167499 (n + 3)).toNat

end

end A254172.P6728834967115554330

/-!
# A254173: Number of (6+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254173, there is no canonical definition to state claims against.
-/

/-! ## A254173.P4614026620552172042

`A254168(A166136(n+4))`
-/

namespace A254173.P4614026620552172042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (A166136 (n + 4)).toNat

end

end A254173.P4614026620552172042

/-!
# A254174: Number of (7+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum minus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254174, there is no canonical definition to state claims against.
-/

/-! ## A254174.P17582494148594293949

`A254168(eq[8, A131818(n+1)])`
-/

namespace A254174.P17582494148594293949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254168 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A254174.P17582494148594293949

/-!
# A254182: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254182, there is no canonical definition to state claims against.
-/

/-! ## A254182.P18140599125346321437

`A254189(∑[4*n]+1)`
-/

namespace A254182.P18140599125346321437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254182.P18140599125346321437

/-!
# A254183: Number of (n+2)X(2+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254183, there is no canonical definition to state claims against.
-/

/-! ## A254183.P15996853674688985788

`A254189(∑[n+2])`
-/

namespace A254183.P15996853674688985788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A254183.P15996853674688985788

/-! ## A254183.P2794645817508790295

`record[A254189(Δ[A003453(n+5)])]`
-/

namespace A254183.P2794645817508790295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254183.P2794645817508790295

/-! ## A254183.P17275492756756148413

`record[A254189(A000096(A109785(n)))]`
-/

namespace A254183.P17275492756756148413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A000096 (A109785 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254183.P17275492756756148413

/-! ## A254183.P1614497594621460562

`record[A254189(A000096(A008479(n+1)))]`
-/

namespace A254183.P1614497594621460562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A000096 (A008479 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254183.P1614497594621460562

/-! ## A254183.P10067016416136327516

`record[A254189(A000096(A209279(n+1)))]`
-/

namespace A254183.P10067016416136327516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A000096 (A209279 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254183.P10067016416136327516

/-!
# A254184: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254184, there is no canonical definition to state claims against.
-/

/-! ## A254184.P9286513734576553432

`A254189(∑[n+3]+1)`
-/

namespace A254184.P9286513734576553432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254184.P9286513734576553432

/-!
# A254185: Number of (n+2)X(4+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254185, there is no canonical definition to state claims against.
-/

/-! ## A254185.P7842063800762695860

`A254189(A141214(n+1))`
-/

namespace A254185.P7842063800762695860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A141214 (n + 1)).toNat

end

end A254185.P7842063800762695860

/-!
# A254186: Number of (n+2)X(5+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254186, there is no canonical definition to state claims against.
-/

/-! ## A254186.P8955741007616779846

`A254189(Δ[A264443(n)])`
-/

namespace A254186.P8955741007616779846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (f1 (n + 1) - f1 n).toNat

end

end A254186.P8955741007616779846

/-!
# A254187: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254187, there is no canonical definition to state claims against.
-/

/-! ## A254187.P14353653788225606060

`A254189(A052905(n+3))`
-/

namespace A254187.P14353653788225606060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A052905 (n + 3)).toNat

end

end A254187.P14353653788225606060

/-!
# A254188: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254188, there is no canonical definition to state claims against.
-/

/-! ## A254188.P17250083912411195700

`A254189(A055999(n+4))`
-/

namespace A254188.P17250083912411195700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A055999 (n + 4)).toNat

end

end A254188.P17250083912411195700

/-!
# A254190: Number of (2+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254190, there is no canonical definition to state claims against.
-/

/-! ## A254190.P5515029627452063984

`A254189(∑[n+1]+2)`
-/

namespace A254190.P5515029627452063984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A254190.P5515029627452063984

/-! ## A254190.P1962656599963367099

`record[A010054(n)*A254189(n+2)]`
-/

namespace A254190.P1962656599963367099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A254189 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254190.P1962656599963367099

/-! ## A254190.P14131842094378212358

`record[root(A254189(n+2), A059268(n))]`
-/

namespace A254190.P14131842094378212358
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A254189 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254190.P14131842094378212358

/-! ## A254190.P3595473652361295866

`record[gcd(A002262(n), A254189(n+2))]`
-/

namespace A254190.P3595473652361295866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A254189 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A254190.P3595473652361295866

/-!
# A254191: Number of (3+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254191, there is no canonical definition to state claims against.
-/

/-! ## A254191.P4715444030435949957

`A254189(∑[n+2]+4)`
-/

namespace A254191.P4715444030435949957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A254191.P4715444030435949957

/-!
# A254192: Number of (4+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254192, there is no canonical definition to state claims against.
-/

/-! ## A254192.P17108523886147781439

`A254189(A141214(n)+7)`
-/

namespace A254192.P17108523886147781439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A141214 n + 7).toNat

end

end A254192.P17108523886147781439

/-!
# A254193: Number of (5+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254193, there is no canonical definition to state claims against.
-/

/-! ## A254193.P5432407459536907503

`A254189(A167499(n+3))`
-/

namespace A254193.P5432407459536907503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A167499 (n + 3)).toNat

end

end A254193.P5432407459536907503

/-!
# A254194: Number of (6+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254194, there is no canonical definition to state claims against.
-/

/-! ## A254194.P7351137435040031828

`A254189(A166136(n+4))`
-/

namespace A254194.P7351137435040031828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A166136 (n + 4)).toNat

end

end A254194.P7351137435040031828

/-!
# A254195: Number of (7+2)X(n+2) 0..1 arrays with every 3X3 subblock diagonal maximum plus antidiagonal median nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A254195, there is no canonical definition to state claims against.
-/

/-! ## A254195.P1514725057901675003

`A254189(A056119(n)+28)`
-/

namespace A254195.P1514725057901675003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254189 (A056119 n + 28).toNat

end

end A254195.P1514725057901675003

/-!
# A254197: Number of length n 1..(1+2) arrays with no leading or trailing partial sum equal to a prime.

The programs for A254197, there is no canonical definition to state claims against.
-/

/-! ## A254197.P5177949860082608374

`A254204(∑[n+1])`
-/

namespace A254197.P5177949860082608374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254204 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A254197.P5177949860082608374

/-! ## A254197.P12063003738088108040

`A268643(A346737(n))`
-/

namespace A254197.P12063003738088108040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (A346737 n).toNat

end

end A254197.P12063003738088108040

/-! ## A254197.P13476698372526103554

`A172303(A039566(n+1))`
-/

namespace A254197.P13476698372526103554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172303 (A039566 (n + 1)).toNat

end

end A254197.P13476698372526103554

/-! ## A254197.P5323656747986841316

`A191261(A038643(n+1))`
-/

namespace A254197.P5323656747986841316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191261 (A038643 (n + 1)).toNat

end

end A254197.P5323656747986841316

/-! ## A254197.P871438579544914476

`A228716(A217923(n+1))`
-/

namespace A254197.P871438579544914476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228716 (A217923 (n + 1)).toNat

end

end A254197.P871438579544914476

/-!
# A254198: Number of length n 1..(2+2) arrays with no leading or trailing partial sum equal to a prime.

The programs for A254198, there is no canonical definition to state claims against.
-/

/-! ## A254198.P7123752204938244878

`A254204(∑[n+2])`
-/

namespace A254198.P7123752204938244878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254204 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A254198.P7123752204938244878

/-!
# A254199: Number of length n 1..(3+2) arrays with no leading or trailing partial sum equal to a prime.

The programs for A254199, there is no canonical definition to state claims against.
-/

/-! ## A254199.P9898450959046499207

`A254204(∑[n+3]+1)`
-/

namespace A254199.P9898450959046499207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254204 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A254199.P9898450959046499207

