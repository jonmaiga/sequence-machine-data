import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_ring
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A375700: Expansion of e.g.f. 1 / (1 + x^3 * log(1 - x))^(1/3).

The programs for A375700, there is no canonical definition to state claims against.
-/

/-! ## A375700.P4356468534186697829

`A004396(A375701(n))`
-/

namespace A375700.P4356468534186697829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A375701 n).toNat

end

end A375700.P4356468534186697829

/-! ## A375700.P8451475509924961911

`A008611(A351504(n)+1)`
-/

namespace A375700.P8451475509924961911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A351504 n + 1).toNat

end

end A375700.P8451475509924961911

/-! ## A375700.P13898993381914004668

`A004523(A375701(n)+1)`
-/

namespace A375700.P13898993381914004668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A375701 n + 1).toNat

end

end A375700.P13898993381914004668

/-!
# A375701: Expansion of e.g.f. 1 / sqrt(1 + x^3 * log(1 - x)).

The programs for A375701, there is no canonical definition to state claims against.
-/

/-! ## A375701.P361224084169850642

`A004525(A351504(n))`
-/

namespace A375701.P361224084169850642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A351504 n).toNat

end

end A375701.P361224084169850642

/-! ## A375701.P8880956450772421214

`A026741(A370995(n))`
-/

namespace A375701.P8880956450772421214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A370995 n).toNat

end

end A375701.P8880956450772421214

/-! ## A375701.P17784925435586958924

`A032766(A375700(n))`
-/

namespace A375701.P17784925435586958924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (A375700 n).toNat

end

end A375701.P17784925435586958924

/-!
# A375702: Length of the n-th maximal run of adjacent (increasing by one at a time) non-perfect-powers.

The programs for A375702, the canonical program `A375702.P8739948725421908413` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375702 has offset 1).

The definition of A375702 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375702.P8739948725421908413

`runs[A007916(n+1)-n]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A375702

/-- `runs[A007916(n+1)-n]` -/
def P8739948725421908413.Spec : Prop :=
  ∀ n, (P8739948725421908413.a n : ℤ) = A375702 (n + 1)

theorem P8739948725421908413.correct : P8739948725421908413.Spec := by
  intro n
  simp only [A375702, Nat.add_sub_cancel]

end A375702

/-! ## A375702.P5592967058675084591

`A069584(A375704(n+1))`
-/

namespace A375702.P5592967058675084591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (A375704 (n + 1)).toNat

end

end A375702.P5592967058675084591

namespace A375702

/-- `A069584(A375704(n+1))` -/
def P5592967058675084591.Spec : Prop :=
  ∀ n, P5592967058675084591.a n = A375702 (n + 1)

end A375702

/-! ## A375702.P12018393582402839601

`A074984(A375703(n+1))`
-/

namespace A375702.P12018393582402839601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (A375703 (n + 1)).toNat

end

end A375702.P12018393582402839601

namespace A375702

/-- `A074984(A375703(n+1))` -/
def P12018393582402839601.Spec : Prop :=
  ∀ n, P12018393582402839601.a n = A375702 (n + 1)

end A375702

/-!
# A375703: Minimum of the n-th maximal run of adjacent (increasing by one at a time) non-perfect-powers.

The programs for A375703, there is no canonical definition to state claims against.
-/

/-! ## A375703.P12709101105765407737

`A045542(n+1)%(∑[n]+1)²+2`
-/

namespace A375703.P12709101105765407737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045542 (n + 1)) (((∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2 : ℕ) : ℤ) + 2

end

end A375703.P12709101105765407737

/-! ## A375703.P16195030524973476033

`∪[A001597(n+4), (n+1)²]+1`
-/

namespace A375703.P16195030524973476033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n + 1

end

end A375703.P16195030524973476033

/-! ## A375703.P10111390401386424483

`A001597(n+2-C(n, n²))+1`
-/

namespace A375703.P10111390401386424483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 2 - Nat.choose n (n ^ 2)) + 1

end

end A375703.P10111390401386424483

/-! ## A375703.P6610193528124351956

`A001597(A326178(n+1))+1`
-/

namespace A375703.P6610193528124351956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (A326178 (n + 1)).toNat + 1

end

end A375703.P6610193528124351956

/-! ## A375703.P4530280488278555559

`A001597(floor(sqrt(A028884(n))))+1`
-/

namespace A375703.P4530280488278555559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (Int.sqrt (A028884 n)).toNat + 1

end

end A375703.P4530280488278555559

/-! ## A375703.P14646301173694588752

`record[A052410(A001597(n+1)+1)]`
-/

namespace A375703.P14646301173694588752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A001597 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375703.P14646301173694588752

/-! ## A375703.P1936189701014013623

`comp[n+1-A303709(n+1)]+1`
-/

namespace A375703.P1936189701014013623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A303709 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A375703.P1936189701014013623

/-! ## A375703.P13254764252660990299

`eq[1, A069584(n+1)]+1`
-/

namespace A375703.P13254764252660990299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375703.P13254764252660990299

/-! ## A375703.P17295748329969369674

`record[A081676((n+1)*gcd(2, ∏{p}[n, #]))+1]`
-/

namespace A375703.P17295748329969369674
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 ((n + 1) * Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f2 n), p)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375703.P17295748329969369674

/-! ## A375703.P17078661735064352334

`A081676(A375704(n+1))+1`
-/

namespace A375703.P17078661735064352334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (A375704 (n + 1)).toNat + 1

end

end A375703.P17078661735064352334

/-!
# A375704: Maximum of the n-th maximal run of adjacent (increasing by one at a time) non-perfect-powers.

The programs for A375704, there is no canonical definition to state claims against.
-/

/-! ## A375704.P7912036177061136525

`A045542(n+2-C(n, n²))`
-/

namespace A375704.P7912036177061136525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 2 - Nat.choose n (n ^ 2))

end

end A375704.P7912036177061136525

/-! ## A375704.P10964180347973791898

`A001597(n+3)-ceil((n+3)/a(n-1))` with `a(0)=3`
-/

namespace A375704.P10964180347973791898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A001597 (n + 3) - ⌈(n + 3 : ℚ) / (a (n - 1) : ℚ)⌉

end

end A375704.P10964180347973791898

/-! ## A375704.P8273374745179640918

`filter[A045542(n+1), A347523(#)]`
-/

namespace A375704.P8273374745179640918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A375704.P8273374745179640918

/-! ## A375704.P5709531629834287934

`eq[1, A074984(n+1)]+1`
-/

namespace A375704.P5709531629834287934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375704.P5709531629834287934

/-! ## A375704.P3032376393089681417

`A007916(A375714(n+1))`
-/

namespace A375704.P3032376393089681417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (A375714 (n + 1)).toNat

end

end A375704.P3032376393089681417

/-! ## A375704.P68709148520259099

`filter[A045542(n+1), A132350(#)]`
-/

namespace A375704.P68709148520259099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A132350 (f1 j).toNat = 1) n)

end

end A375704.P68709148520259099

/-! ## A375704.P5808933437611718055

`filter[A045542(n+1), A267579(#)]`
-/

namespace A375704.P5808933437611718055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267579 (f1 j).toNat = 1) n)

end

end A375704.P5808933437611718055

/-! ## A375704.P8323990665982919561

`eq[A010057(n), A074984(n+1)]`
-/

namespace A375704.P8323990665982919561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375704.P8323990665982919561

/-! ## A375704.P3276190522269019717

`eq[A069584(n+1), A099890(n)]`
-/

namespace A375704.P3276190522269019717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099890 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375704.P3276190522269019717

/-! ## A375704.P12538143034365823603

`eq[A069584(n+1), A099895(n)]`
-/

namespace A375704.P12538143034365823603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375704.P12538143034365823603

/-! ## A375704.P17282188714271999388

`eq[A074984(n+1), A099895(n)]`
-/

namespace A375704.P17282188714271999388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375704.P17282188714271999388

/-! ## A375704.P8044180933012860651

`∩[A045542(n+1), A057716(n)]`
-/

namespace A375704.P8044180933012860651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P8044180933012860651

/-! ## A375704.P1034067541133083496

`∩[A007412(n+1), A045542(n+1)]`
-/

namespace A375704.P1034067541133083496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P1034067541133083496

/-! ## A375704.P9856206981192743653

`∩[A007916(n+1), A045542(n+1)]`
-/

namespace A375704.P9856206981192743653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P9856206981192743653

/-! ## A375704.P1461660591572432912

`∩[A045542(n+1), A085971(n+1)]`
-/

namespace A375704.P1461660591572432912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085971 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P1461660591572432912

/-! ## A375704.P10009940700704820663

`∩[A045542(n+1), A094784(n+1)]`
-/

namespace A375704.P10009940700704820663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P10009940700704820663

/-! ## A375704.P2741350681994261675

`∩[A045542(n+1), A136492(n+1)]`
-/

namespace A375704.P2741350681994261675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136492 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P2741350681994261675

/-! ## A375704.P7441851519232506276

`∩[A045542(n+1), A138591(n+1)]`
-/

namespace A375704.P7441851519232506276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P7441851519232506276

/-! ## A375704.P11042950060583408022

`∩[A045542(n+1), A175082(n+1)]`
-/

namespace A375704.P11042950060583408022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P11042950060583408022

/-! ## A375704.P6806487817487544527

`∩[A045542(n+1), A259444(n+1)]`
-/

namespace A375704.P6806487817487544527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375704.P6806487817487544527

/-!
# A375706: First differences of non-perfect-powers.

The programs for A375706, the canonical program `A375706.P12414521071869908907` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375706 has offset 1).

The definition of A375706 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007916, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A375706.P12414521071869908907

`A007916(n+2)-A007916(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A375706

/-- `A007916(n+2)-A007916(n+1)` -/
def P12414521071869908907.Spec : Prop :=
  ∀ n, P12414521071869908907.a n = A375706 (n + 1)

theorem P12414521071869908907.correct : P12414521071869908907.Spec := by
  intro n
  simp only [A375706, Nat.add_sub_cancel]

end A375706

/-! ## A375706.P15642234136176378388

`Δ[record[A052410(n+2)]]`
-/

namespace A375706.P15642234136176378388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P15642234136176378388

namespace A375706

/-- `Δ[record[A052410(n+2)]]` -/
def P15642234136176378388.Spec : Prop :=
  ∀ n, P15642234136176378388.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P5084243407043964095

`Δ[eq[1, A052409(n+1)]]`
-/

namespace A375706.P5084243407043964095
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375706.P5084243407043964095

namespace A375706

/-- `Δ[eq[1, A052409(n+1)]]` -/
def P5084243407043964095.Spec : Prop :=
  ∀ n, P5084243407043964095.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P4542274267068065113

`Δ[lt[A089723(n+2), 2]]`
-/

namespace A375706.P4542274267068065113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089723 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375706.P4542274267068065113

namespace A375706

/-- `Δ[lt[A089723(n+2), 2]]` -/
def P4542274267068065113.Spec : Prop :=
  ∀ n, P4542274267068065113.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P2472997382600105003

`Δ[lt[A295920(n+2), 2]]`
-/

namespace A375706.P2472997382600105003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295920 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375706.P2472997382600105003

namespace A375706

/-- `Δ[lt[A295920(n+2), 2]]` -/
def P2472997382600105003.Spec : Prop :=
  ∀ n, P2472997382600105003.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P5161315156756264978

`Δ[lt[A295924(n+2), 2]]`
-/

namespace A375706.P5161315156756264978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295924 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375706.P5161315156756264978

namespace A375706

/-- `Δ[lt[A295924(n+2), 2]]` -/
def P5161315156756264978.Spec : Prop :=
  ∀ n, P5161315156756264978.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P6377032933840834881

`A376562(n)+a(n-1)` with `a(0)=1`
-/

namespace A375706.P6377032933840834881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A376562 n + a (n - 1)

end

end A375706.P6377032933840834881

namespace A375706

/-- `A376562(n)+a(n-1)` -/
def P6377032933840834881.Spec : Prop :=
  ∀ n, P6377032933840834881.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P16998329516740944633

`Δ[A007916(1+n)]`
-/

namespace A375706.P16998329516740944633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P16998329516740944633

namespace A375706

/-- `Δ[A007916(1+n)]` -/
def P16998329516740944633.Spec : Prop :=
  ∀ n, P16998329516740944633.a n = A375706 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16998329516740944633.correct : P16998329516740944633.Spec := by
  sequence_tactic Tactics.unfold_ring [A375706] [A375706.P16998329516740944633.f1, A375706.P16998329516740944633.a, A375706.P12414521071869908907.a] []

end A375706

/-! ## A375706.P3072947404951520327

`Δ[sqrt(A153158(n+1))]`
-/

namespace A375706.P3072947404951520327
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A153158 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P3072947404951520327

namespace A375706

/-- `Δ[sqrt(A153158(n+1))]` -/
def P3072947404951520327.Spec : Prop :=
  ∀ n, P3072947404951520327.a n = (A375706 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3072947404951520327.correct : P3072947404951520327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375706] [A375706.P3072947404951520327.f1, A375706.P3072947404951520327.a, A375706.P12414521071869908907.a] [A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A153158, A153158.P10760581293550198804.a]

end A375706

/-! ## A375706.P5091858055322858507

`Δ[A175082(2+n)]`
-/

namespace A375706.P5091858055322858507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175082 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P5091858055322858507

namespace A375706

/-- `Δ[A175082(2+n)]` -/
def P5091858055322858507.Spec : Prop :=
  ∀ n, P5091858055322858507.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P7753453847942561867

`A175082(n+3)-A175082(n+2)`
-/

namespace A375706.P7753453847942561867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175082 (n + 3) - A175082 (n + 2)

end

end A375706.P7753453847942561867

namespace A375706

/-- `A175082(n+3)-A175082(n+2)` -/
def P7753453847942561867.Spec : Prop :=
  ∀ n, P7753453847942561867.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P7545572159216200854

`runs[∑[A175083(n+2)]]`
-/

namespace A375706.P7545572159216200854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175083 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375706.P7545572159216200854

namespace A375706

/-- `runs[∑[A175083(n+2)]]` -/
def P7545572159216200854.Spec : Prop :=
  ∀ n, (P7545572159216200854.a n : ℤ) = A375706 (n + 1)

end A375706

/-! ## A375706.P9358870617281447840

`Δ[fp[A289023(n+2)]]`
-/

namespace A375706.P9358870617281447840
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289023 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375706.P9358870617281447840

namespace A375706

/-- `Δ[fp[A289023(n+2)]]` -/
def P9358870617281447840.Spec : Prop :=
  ∀ n, P9358870617281447840.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P4485931504164896998

`runs[A132351(n+2)]`
-/

namespace A375706.P4485931504164896998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132351 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375706.P4485931504164896998

namespace A375706

/-- `runs[A132351(n+2)]` -/
def P4485931504164896998.Spec : Prop :=
  ∀ n, (P4485931504164896998.a n : ℤ) = A375706 (n + 1)

end A375706

/-! ## A375706.P411780842579631140

`runs[A378363(n+2)]`
-/

namespace A375706.P411780842579631140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378363 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375706.P411780842579631140

namespace A375706

/-- `runs[A378363(n+2)]` -/
def P411780842579631140.Spec : Prop :=
  ∀ n, (P411780842579631140.a n : ℤ) = A375706 (n + 1)

end A375706

/-! ## A375706.P13388320560990993818

`runs[A378358(n+3)]`
-/

namespace A375706.P13388320560990993818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378358 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375706.P13388320560990993818

namespace A375706

/-- `runs[A378358(n+3)]` -/
def P13388320560990993818.Spec : Prop :=
  ∀ n, (P13388320560990993818.a n : ℤ) = A375706 (n + 1)

end A375706

/-! ## A375706.P6139572124398220924

`Δ[record[A175781(n+2)]]`
-/

namespace A375706.P6139572124398220924
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175781 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P6139572124398220924

namespace A375706

/-- `Δ[record[A175781(n+2)]]` -/
def P6139572124398220924.Spec : Prop :=
  ∀ n, P6139572124398220924.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P8369807645411571639

`Δ[record[A304491(n+2)]]`
-/

namespace A375706.P8369807645411571639
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304491 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P8369807645411571639

namespace A375706

/-- `Δ[record[A304491(n+2)]]` -/
def P8369807645411571639.Spec : Prop :=
  ∀ n, P8369807645411571639.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P213579474645641382

`Δ[record[A327501(n+2)]]`
-/

namespace A375706.P213579474645641382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327501 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375706.P213579474645641382

namespace A375706

/-- `Δ[record[A327501(n+2)]]` -/
def P213579474645641382.Spec : Prop :=
  ∀ n, P213579474645641382.a n = A375706 (n + 1)

end A375706

/-! ## A375706.P9911168920469860649

`runs[∑[A069584(n+2)]]`
-/

namespace A375706.P9911168920469860649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375706.P9911168920469860649

namespace A375706

/-- `runs[∑[A069584(n+2)]]` -/
def P9911168920469860649.Spec : Prop :=
  ∀ n, (P9911168920469860649.a n : ℤ) = A375706 (n + 1)

end A375706

/-!
# A375707: First differences minus 1 of nonsquarefree numbers.

The programs for A375707, the canonical program `A375707.P9259180855303311650` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375707 has offset 1).

The definition of A375707 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375707.P9259180855303311650

`A078147(1+n)-1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A375707

/-- `A078147(1+n)-1` -/
def P9259180855303311650.Spec : Prop :=
  ∀ n, P9259180855303311650.a n = A375707 (n + 1)

theorem P9259180855303311650.correct : P9259180855303311650.Spec := by
  intro n
  simp only [A375707, Nat.add_sub_cancel]

end A375707

/-! ## A375707.P11012568641547691140

`11%A078147(n+1)`
-/

namespace A375707.P11012568641547691140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 11 (A078147 (n + 1))

end

end A375707.P11012568641547691140

namespace A375707

/-- `11%A078147(n+1)` -/
def P11012568641547691140.Spec : Prop :=
  ∀ n, P11012568641547691140.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P14543171737048452798

`Δ[A013929(1+n)]-1`
-/

namespace A375707.P14543171737048452798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A375707.P14543171737048452798

namespace A375707

/-- `Δ[A013929(1+n)]-1` -/
def P14543171737048452798.Spec : Prop :=
  ∀ n, P14543171737048452798.a n = A375707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14543171737048452798.correct : P14543171737048452798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375707] [A375707.P14543171737048452798.f1, A375707.P14543171737048452798.a, A375707.P9259180855303311650.a] [A013929, A013929.P16481699796765016237.f1, A013929.P16481699796765016237.f2, A013929.P16481699796765016237.a, A078147, A078147.P6737435720449306481.a, A005361, A005361.P7238185687981551187.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A375707

/-! ## A375707.P224457701603746763

`Δ[lt[0, A105570(n)]]-1`
-/

namespace A375707.P224457701603746763
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P224457701603746763

namespace A375707

/-- `Δ[lt[0, A105570(n)]]-1` -/
def P224457701603746763.Spec : Prop :=
  ∀ n, P224457701603746763.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P6336820963893452172

`A376593(n)+a(n-1)` with `a(0)=3`
-/

namespace A375707.P6336820963893452172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A376593 n + a (n - 1)

end

end A375707.P6336820963893452172

namespace A375707

/-- `A376593(n)+a(n-1)` -/
def P6336820963893452172.Spec : Prop :=
  ∀ n, P6336820963893452172.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P17420599029458040256

`Δ[record[A105570(n+4)]]-1`
-/

namespace A375707.P17420599029458040256
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A375707.P17420599029458040256

namespace A375707

/-- `Δ[record[A105570(n+4)]]-1` -/
def P17420599029458040256.Spec : Prop :=
  ∀ n, P17420599029458040256.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P2667695655070159396

`Δ[lt[1, A051903(n+1)]]-1`
-/

namespace A375707.P2667695655070159396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P2667695655070159396

namespace A375707

/-- `Δ[lt[1, A051903(n+1)]]-1` -/
def P2667695655070159396.Spec : Prop :=
  ∀ n, P2667695655070159396.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P1529850491331552741

`Δ[lt[1, A353841(n+1)]]-1`
-/

namespace A375707.P1529850491331552741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353841 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P1529850491331552741

namespace A375707

/-- `Δ[lt[1, A353841(n+1)]]-1` -/
def P1529850491331552741.Spec : Prop :=
  ∀ n, P1529850491331552741.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P2427262713210547711

`Δ[lt[A007947(n+1), n]-n]`
-/

namespace A375707.P2427262713210547711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375707.P2427262713210547711

namespace A375707

/-- `Δ[lt[A007947(n+1), n]-n]` -/
def P2427262713210547711.Spec : Prop :=
  ∀ n, P2427262713210547711.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P4187862001824202972

`Δ[lt[1, n*A087049(n)]-n]`
-/

namespace A375707.P4187862001824202972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A087049 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375707.P4187862001824202972

namespace A375707

/-- `Δ[lt[1, n*A087049(n)]-n]` -/
def P4187862001824202972.Spec : Prop :=
  ∀ n, P4187862001824202972.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P11280461370726218142

`∑[A376593(abs(1-n)+1)]+1`
-/

namespace A375707.P11280461370726218142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376593 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A375707.P11280461370726218142

namespace A375707

/-- `∑[A376593(abs(1-n)+1)]+1` -/
def P11280461370726218142.Spec : Prop :=
  ∀ n, P11280461370726218142.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P17822235226929323478

`Δ[comp[A005117(n+1)-1]]-1`
-/

namespace A375707.P17822235226929323478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P17822235226929323478

namespace A375707

/-- `Δ[comp[A005117(n+1)-1]]-1` -/
def P17822235226929323478.Spec : Prop :=
  ∀ n, P17822235226929323478.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P11912484126970277784

`Δ[comp[C(A007913(n+1), n)]]-1`
-/

namespace A375707.P11912484126970277784
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007913 (n + 1)).toNat n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P11912484126970277784

namespace A375707

/-- `Δ[comp[C(A007913(n+1), n)]]-1` -/
def P11912484126970277784.Spec : Prop :=
  ∀ n, P11912484126970277784.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P2433028423065221079

`Δ[comp[C(A083346(n+1), n)]]-1`
-/

namespace A375707.P2433028423065221079
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A083346 (n + 1)).toNat n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A375707.P2433028423065221079

namespace A375707

/-- `Δ[comp[C(A083346(n+1), n)]]-1` -/
def P2433028423065221079.Spec : Prop :=
  ∀ n, P2433028423065221079.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P7283235517538631863

`A002113(Δ[A013929(n+1)])`
-/

namespace A375707.P7283235517538631863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (f1 (n + 1) - f1 n).toNat

end

end A375707.P7283235517538631863

namespace A375707

/-- `A002113(Δ[A013929(n+1)])` -/
def P7283235517538631863.Spec : Prop :=
  ∀ n, P7283235517538631863.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P10860863142046223929

`A002837(Δ[A013929(n+1)])`
-/

namespace A375707.P10860863142046223929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (f1 (n + 1) - f1 n).toNat

end

end A375707.P10860863142046223929

namespace A375707

/-- `A002837(Δ[A013929(n+1)])` -/
def P10860863142046223929.Spec : Prop :=
  ∀ n, P10860863142046223929.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P4408745489735096793

`A004742(Δ[A013929(n+1)])`
-/

namespace A375707.P4408745489735096793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004742 (f1 (n + 1) - f1 n).toNat

end

end A375707.P4408745489735096793

namespace A375707

/-- `A004742(Δ[A013929(n+1)])` -/
def P4408745489735096793.Spec : Prop :=
  ∀ n, P4408745489735096793.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P18315836450933693784

`A009994(Δ[A013929(n+1)])`
-/

namespace A375707.P18315836450933693784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (f1 (n + 1) - f1 n).toNat

end

end A375707.P18315836450933693784

namespace A375707

/-- `A009994(Δ[A013929(n+1)])` -/
def P18315836450933693784.Spec : Prop :=
  ∀ n, P18315836450933693784.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P6287800987164814139

`A029963(Δ[A013929(n+1)])`
-/

namespace A375707.P6287800987164814139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029963 (f1 (n + 1) - f1 n).toNat

end

end A375707.P6287800987164814139

namespace A375707

/-- `A029963(Δ[A013929(n+1)])` -/
def P6287800987164814139.Spec : Prop :=
  ∀ n, P6287800987164814139.a n = A375707 (n + 1)

end A375707

/-! ## A375707.P18095503495545272350

`A062934(Δ[A013929(n+1)])`
-/

namespace A375707.P18095503495545272350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062934 (f1 (n + 1) - f1 n).toNat

end

end A375707.P18095503495545272350

namespace A375707

/-- `A062934(Δ[A013929(n+1)])` -/
def P18095503495545272350.Spec : Prop :=
  ∀ n, P18095503495545272350.a n = A375707 (n + 1)

end A375707

/-!
# A375708: First differences of non-prime-powers (exclusive, so 1 is not a prime-power).

The programs for A375708, the canonical program `A375708.P8231475400569183047` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375708 has offset 1).

The definition of A375708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375708.P4251725253145003460

`Δ[fp[A305974(n+1)]]`
-/

namespace A375708.P4251725253145003460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305974 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375708.P4251725253145003460

namespace A375708

/-- `Δ[fp[A305974(n+1)]]` -/
def P4251725253145003460.Spec : Prop :=
  ∀ n, P4251725253145003460.a n = A375708 (n + 1)

end A375708

/-! ## A375708.P8474825143718208180

`Δ[fp[A401924(n+1)]]`
-/

namespace A375708.P8474825143718208180
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401924 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375708.P8474825143718208180

namespace A375708

/-- `Δ[fp[A401924(n+1)]]` -/
def P8474825143718208180.Spec : Prop :=
  ∀ n, P8474825143718208180.a n = A375708 (n + 1)

end A375708

/-! ## A375708.P8231475400569183047

`A024619(n+1)-A361102(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A375708

/-- `A024619(n+1)-A361102(n+1)` -/
def P8231475400569183047.Spec : Prop :=
  ∀ n, P8231475400569183047.a n = A375708 (n + 1)

theorem P8231475400569183047.correct : P8231475400569183047.Spec := by
  intro n
  simp only [A375708, Nat.add_sub_cancel]

end A375708

/-! ## A375708.P11450895298415593085

`Δ[A361102(1+n)]`
-/

namespace A375708.P11450895298415593085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375708.P11450895298415593085

namespace A375708

/-- `Δ[A361102(1+n)]` -/
def P11450895298415593085.Spec : Prop :=
  ∀ n, P11450895298415593085.a n = A375708 (n + 1)

end A375708

/-! ## A375708.P14237947799960097957

`A361102(n+2)-A361102(n+1)`
-/

namespace A375708.P14237947799960097957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 2) - A361102 (n + 1)

end

end A375708.P14237947799960097957

namespace A375708

/-- `A361102(n+2)-A361102(n+1)` -/
def P14237947799960097957.Spec : Prop :=
  ∀ n, P14237947799960097957.a n = A375708 (n + 1)

end A375708

/-! ## A375708.P17215168817896432384

`runs[A085970(n+1)]`
-/

namespace A375708.P17215168817896432384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085970 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P17215168817896432384

namespace A375708

/-- `runs[A085970(n+1)]` -/
def P17215168817896432384.Spec : Prop :=
  ∀ n, (P17215168817896432384.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P5357248009903827456

`runs[A355538(n+1)]`
-/

namespace A375708.P5357248009903827456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355538 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P5357248009903827456

namespace A375708

/-- `runs[A355538(n+1)]` -/
def P5357248009903827456.Spec : Prop :=
  ∀ n, (P5357248009903827456.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P1448570895063280224

`runs[A356068(n+1)]`
-/

namespace A375708.P1448570895063280224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356068 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P1448570895063280224

namespace A375708

/-- `runs[A356068(n+1)]` -/
def P1448570895063280224.Spec : Prop :=
  ∀ n, (P1448570895063280224.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P13958413930184815352

`runs[A378367(n+1)]`
-/

namespace A375708.P13958413930184815352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378367 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P13958413930184815352

namespace A375708

/-- `runs[A378367(n+1)]` -/
def P13958413930184815352.Spec : Prop :=
  ∀ n, (P13958413930184815352.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P8475011290066296881

`runs[∑[A035321(n+1)]]`
-/

namespace A375708.P8475011290066296881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035321 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P8475011290066296881

namespace A375708

/-- `runs[∑[A035321(n+1)]]` -/
def P8475011290066296881.Spec : Prop :=
  ∀ n, (P8475011290066296881.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P18176308420462808408

`runs[∑[A046665(n+1)]]`
-/

namespace A375708.P18176308420462808408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046665 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P18176308420462808408

namespace A375708

/-- `runs[∑[A046665(n+1)]]` -/
def P18176308420462808408.Spec : Prop :=
  ∀ n, (P18176308420462808408.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P11638871276820859563

`runs[∑[A049087(n+1)]]`
-/

namespace A375708.P11638871276820859563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049087 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P11638871276820859563

namespace A375708

/-- `runs[∑[A049087(n+1)]]` -/
def P11638871276820859563.Spec : Prop :=
  ∀ n, (P11638871276820859563.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P7308118061827681570

`runs[∑[A066620(n+1)]]`
-/

namespace A375708.P7308118061827681570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P7308118061827681570

namespace A375708

/-- `runs[∑[A066620(n+1)]]` -/
def P7308118061827681570.Spec : Prop :=
  ∀ n, (P7308118061827681570.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P5065109054997344990

`runs[∑[A069859(n+1)]]`
-/

namespace A375708.P5065109054997344990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P5065109054997344990

namespace A375708

/-- `runs[∑[A069859(n+1)]]` -/
def P5065109054997344990.Spec : Prop :=
  ∀ n, (P5065109054997344990.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P14148347878301339614

`runs[∑[A074591(n+1)]]`
-/

namespace A375708.P14148347878301339614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P14148347878301339614

namespace A375708

/-- `runs[∑[A074591(n+1)]]` -/
def P14148347878301339614.Spec : Prop :=
  ∀ n, (P14148347878301339614.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P3255055171806485872

`runs[∑[A076413(n+1)]]`
-/

namespace A375708.P3255055171806485872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076413 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P3255055171806485872

namespace A375708

/-- `runs[∑[A076413(n+1)]]` -/
def P3255055171806485872.Spec : Prop :=
  ∀ n, (P3255055171806485872.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P4384140229273411965

`runs[∑[A079169(n+1)]]`
-/

namespace A375708.P4384140229273411965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079169 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P4384140229273411965

namespace A375708

/-- `runs[∑[A079169(n+1)]]` -/
def P4384140229273411965.Spec : Prop :=
  ∀ n, (P4384140229273411965.a n : ℤ) = A375708 (n + 1)

end A375708

/-! ## A375708.P4150035138055366393

`runs[∑[A079275(n+1)]]`
-/

namespace A375708.P4150035138055366393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079275 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375708.P4150035138055366393

namespace A375708

/-- `runs[∑[A079275(n+1)]]` -/
def P4150035138055366393.Spec : Prop :=
  ∀ n, (P4150035138055366393.a n : ℤ) = A375708 (n + 1)

end A375708

/-!
# A375709: Numbers k such that A013929(k+1) = A013929(k) + 1. In other words, the k-th nonsquarefree number is 1 less than the next nonsquarefree number.

The programs for A375709, there is no canonical definition to state claims against.
-/

/-! ## A375709.P13516466823367397809

`∑[A373409(1+n)]`
-/

namespace A375709.P13516466823367397809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373409 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375709.P13516466823367397809

/-! ## A375709.P6192702106079607585

`comp[A243348(1+n)]`
-/

namespace A375709.P6192702106079607585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243348 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375709.P6192702106079607585

/-! ## A375709.P11510933357633931249

`eq[1, runs[A013940(1+n)]]`
-/

namespace A375709.P11510933357633931249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013940 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375709.P11510933357633931249

/-! ## A375709.P9490290456359843324

`eq[1, runs[A057627(n+1)]]`
-/

namespace A375709.P9490290456359843324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375709.P9490290456359843324

/-! ## A375709.P6997386130555991428

`eq[1, runs[A120327(n+1)]]`
-/

namespace A375709.P6997386130555991428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375709.P6997386130555991428

/-! ## A375709.P8884280743009432068

`eq[1, runs[A132345(n+1)]]`
-/

namespace A375709.P8884280743009432068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132345 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375709.P8884280743009432068

/-! ## A375709.P17428425844000607752

`eq[0, A375707(n+1)]+1`
-/

namespace A375709.P17428425844000607752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375709.P17428425844000607752

/-! ## A375709.P16600454640437245617

`eq[1, A078147(n+1)]+1`
-/

namespace A375709.P16600454640437245617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375709.P16600454640437245617

/-! ## A375709.P6013438263367079360

`comp[A005117(n+1)-(n+1)]`
-/

namespace A375709.P6013438263367079360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) - (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375709.P6013438263367079360

/-! ## A375709.P14300537829258087140

`A057627(A068781(n+1))`
-/

namespace A375709.P14300537829258087140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A068781 (n + 1)).toNat

end

end A375709.P14300537829258087140

/-!
# A375710: Numbers k such that A013929(k+1) - A013929(k) = 2. In other words, the k-th nonsquarefree number is 2 less than the next nonsquarefree number.

The programs for A375710, there is no canonical definition to state claims against.
-/

/-! ## A375710.P7058169233275717820

`eq[2, runs[A132345(n+1)]]`
-/

namespace A375710.P7058169233275717820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132345 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375710.P7058169233275717820

/-! ## A375710.P3117094142247724625

`eq[1, A375707(1+n)]+1`
-/

namespace A375710.P3117094142247724625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375710.P3117094142247724625

/-! ## A375710.P9381534649212466198

`eq[2, A078147(1+n)]+1`
-/

namespace A375710.P9381534649212466198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375710.P9381534649212466198

/-! ## A375710.P18149348429894202771

`eq[2, Δ[A013929(n+1)]]+1`
-/

namespace A375710.P18149348429894202771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375710.P18149348429894202771

/-! ## A375710.P6736725342119952951

`lt[24, 12*a(A078147(n)-1)]` with `a(0)=0, a(1)=3`
-/

namespace A375710.P6736725342119952951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  12 * f2 (A078147 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375710.P6736725342119952951

/-! ## A375710.P15571260757761968826

`eq[4, A376593(n-1)+a(n-1)]` with `a(0)=3, a(1)=6`
-/

namespace A375710.P15571260757761968826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 6] fun n f2 =>
  A376593 (n - 1) + f2 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375710.P15571260757761968826

/-! ## A375710.P6966838228841827963

`A057627(A073247(n+1))`
-/

namespace A375710.P6966838228841827963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A073247 (n + 1)).toNat

end

end A375710.P6966838228841827963

/-! ## A375710.P17290112241902983730

`eq[2, A078147(A028310(n))]`
-/

namespace A375710.P17290112241902983730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375710.P17290112241902983730

/-! ## A375710.P7250799328373163393

`eq[2, A078147(A233583(n+1))]`
-/

namespace A375710.P7250799328373163393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375710.P7250799328373163393

/-!
# A375711: Numbers k such that A013929(k+1) - A013929(k) = 3. In other words, the k-th nonsquarefree number is 3 less than the next nonsquarefree number.

The programs for A375711, there is no canonical definition to state claims against.
-/

/-! ## A375711.P5499042953101595931

`eq[2, A375707(n+1)]+1`
-/

namespace A375711.P5499042953101595931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375711.P5499042953101595931

/-! ## A375711.P12970936714643459079

`eq[3, A078147(n+1)]+1`
-/

namespace A375711.P12970936714643459079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375711.P12970936714643459079

/-! ## A375711.P10487674763614564426

`A057627(A073248(1+n))`
-/

namespace A375711.P10487674763614564426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A073248 (1 + n)).toNat

end

end A375711.P10487674763614564426

/-! ## A375711.P13279905262039668293

`eq[3, A078147(A028310(n))]`
-/

namespace A375711.P13279905262039668293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375711.P13279905262039668293

/-! ## A375711.P15947735513764027499

`eq[3, A078147(A233583(n+1))]`
-/

namespace A375711.P15947735513764027499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375711.P15947735513764027499

/-!
# A375712: Numbers k such that A013929(k+1) - A013929(k) = 4. In other words, the k-th nonsquarefree number is 4 less than the next nonsquarefree number.

The programs for A375712, there is no canonical definition to state claims against.
-/

/-! ## A375712.P3885026767568661963

`eq[4, runs[A013940(1+n)]]`
-/

namespace A375712.P3885026767568661963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013940 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375712.P3885026767568661963

/-! ## A375712.P16121034129603747083

`lt[3, runs[A057627(1+n)]]`
-/

namespace A375712.P16121034129603747083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375712.P16121034129603747083

/-! ## A375712.P14147472096711538610

`lt[3, runs[A132189(n+1)]]`
-/

namespace A375712.P14147472096711538610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132189 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375712.P14147472096711538610

/-! ## A375712.P17726805655071895760

`lt[3, runs[A132345(n+1)]]`
-/

namespace A375712.P17726805655071895760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132345 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375712.P17726805655071895760

/-! ## A375712.P7970505788385588008

`lt[3, runs[A365677(n+1)]]`
-/

namespace A375712.P7970505788385588008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365677 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375712.P7970505788385588008

/-! ## A375712.P5220530832821547348

`lt[2, A375707(n+1)]+1`
-/

namespace A375712.P5220530832821547348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A375712.P5220530832821547348

/-! ## A375712.P18204210577282038156

`lt[3, A078147(n+1)]+1`
-/

namespace A375712.P18204210577282038156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A375712.P18204210577282038156

/-! ## A375712.P13861828730820366723

`A057627(A007675(n+2))`
-/

namespace A375712.P13861828730820366723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A007675 (n + 2)).toNat

end

end A375712.P13861828730820366723

/-! ## A375712.P1234354468659892492

`A284584(A228649(n+2)-2)`
-/

namespace A375712.P1234354468659892492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284584 (A228649 (n + 2) - 2).toNat

end

end A375712.P1234354468659892492

/-!
# A375713: Indices of consecutive non-prime-powers (A361102) differing by 1. Numbers k such that the k-th and (k+1)-th non-prime-powers differ by just one.

The programs for A375713, there is no canonical definition to state claims against.
-/

/-! ## A375713.P7881945531451820420

`∑[A373672(1+n)]`
-/

namespace A375713.P7881945531451820420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373672 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375713.P7881945531451820420

/-! ## A375713.P5571143389900017031

`A376163(1+n)+1`
-/

namespace A375713.P5571143389900017031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376163 (1 + n) + 1

end

end A375713.P5571143389900017031

/-! ## A375713.P1473994240971881808

`eq[1, A375708(1+n)]+1`
-/

namespace A375713.P1473994240971881808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375708 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375713.P1473994240971881808

/-! ## A375713.P10478966235415487109

`eq[1, A375735(n+1)]+2`
-/

namespace A375713.P10478966235415487109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375735 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A375713.P10478966235415487109

/-! ## A375713.P9419931961123299344

`lt[A375708(n+1), 2]+1`
-/

namespace A375713.P9419931961123299344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375708 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A375713.P9419931961123299344

/-! ## A375713.P7577769592102249438

`comp[∑[A093555(1+n)]]+1`
-/

namespace A375713.P7577769592102249438
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093555 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A375713.P7577769592102249438

/-! ## A375713.P17607316342608812770

`comp[record[A008475(n+1)]-n]`
-/

namespace A375713.P17607316342608812770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375713.P17607316342608812770

/-! ## A375713.P16344021694710567270

`comp[comp[A337687(n+1)]-n]`
-/

namespace A375713.P16344021694710567270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337687 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375713.P16344021694710567270

/-! ## A375713.P5640183092899391361

`comp[A181062(n+1)-n]+1`
-/

namespace A375713.P5640183092899391361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 1) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A375713.P5640183092899391361

/-! ## A375713.P567008189908159677

`comp[∑[A057820(n+1)-1]]+1`
-/

namespace A375713.P567008189908159677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A375713.P567008189908159677

/-!
# A375714: Positions of non-successions of consecutive non-perfect-powers. Numbers k such that the k-th non-perfect-power is at least two fewer than the next.

The programs for A375714, the canonical program `A375714.P9486053223284926811` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375714 has offset 1).

The definition of A375714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375714.P9486053223284926811

`∑[A375702(1+n)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A375714

/-- `∑[A375702(1+n)]` -/
def P9486053223284926811.Spec : Prop :=
  ∀ n, P9486053223284926811.a n = A375714 (n + 1)

theorem P9486053223284926811.correct : P9486053223284926811.Spec := by
  intro n
  simp only [A375714, Nat.add_sub_cancel]

end A375714

/-! ## A375714.P5459003823288324075

`A375702(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A375714.P5459003823288324075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A375702 (n + 1) + a (n - 1)

end

end A375714.P5459003823288324075

namespace A375714

/-- `A375702(n+1)+a(n-1)` -/
def P5459003823288324075.Spec : Prop :=
  ∀ n, P5459003823288324075.a n = A375714 (n + 1)

end A375714

/-! ## A375714.P11275274808503206352

`∑[runs[A007916(n+1)-n]]`
-/

namespace A375714.P11275274808503206352
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375714.P11275274808503206352

namespace A375714

/-- `∑[runs[A007916(n+1)-n]]` -/
def P11275274808503206352.Spec : Prop :=
  ∀ n, (P11275274808503206352.a n : ℤ) = A375714 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11275274808503206352.correct : P11275274808503206352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375714] [A375714.P11275274808503206352.f2, A375714.P11275274808503206352.f1, A375714.P11275274808503206352.a, A375714.P9486053223284926811.f1, A375714.P9486053223284926811.a] [A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A375702, A375702.P8739948725421908413.f1, A375702.P8739948725421908413.a]

end A375714

/-! ## A375714.P8353402250987784380

`A278029(A375704(n+1))`
-/

namespace A375714.P8353402250987784380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278029 (A375704 (n + 1)).toNat

end

end A375714.P8353402250987784380

namespace A375714

/-- `A278029(A375704(n+1))` -/
def P8353402250987784380.Spec : Prop :=
  ∀ n, P8353402250987784380.a n = A375714 (n + 1)

end A375714

/-! ## A375714.P8826615306929491132

`∑[A074984(A375703(n+1))]`
-/

namespace A375714.P8826615306929491132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (A375703 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375714.P8826615306929491132

namespace A375714

/-- `∑[A074984(A375703(n+1))]` -/
def P8826615306929491132.Spec : Prop :=
  ∀ n, P8826615306929491132.a n = A375714 (n + 1)

end A375714

/-!
# A375718: Expansion of e.g.f. 1 / sqrt(1 - x^3 * (exp(x) - 1)).

The programs for A375718, there is no canonical definition to state claims against.
-/

/-! ## A375718.P8739823522139838134

`A004525(A292891(n))`
-/

namespace A375718.P8739823522139838134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A292891 n).toNat

end

end A375718.P8739823522139838134

/-!
# A375726: a(n) = a(n-1) + 3*a(n-2) + a(n-3) with a(0) = 1, a(1) = 3, a(2) = 6.

The programs for A375726, the canonical program `A375726.P4119834171023144462` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375726 has offset 0).

The definition of A375726 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)+a(n-3)` (program `A375726.P4119834171023144462`, by `A375726.P4119834171023144462.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375726.P5620604028901915124

`ogf((1+2x)/(1-x-3x^2-x^3))`
-/

namespace A375726.P5620604028901915124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -1, -3, -1] n

end

end A375726.P5620604028901915124

namespace A375726

/-- `ogf((1+2x)/(1-x-3x^2-x^3))` -/
def P5620604028901915124.Spec : Prop :=
  ∀ n, P5620604028901915124.a n = A375726 n

/-- Found by the tactic `generating_function`. -/
theorem P5620604028901915124.correct : P5620604028901915124.Spec := by
  sequence_tactic Tactics.generating_function [A375726] [A375726.P5620604028901915124.a, A375726.P4119834171023144462.a] [] {numerator := [1, 2], denominator := [1, -1, -3, -1], expansion := "program", seeds := 3, shifts := [1, 2, 3], features := []}

end A375726

/-! ## A375726.P15455624634452063523

`2*a(n-1)+a(n-2)-(-1)^n` with `a(0)=1, a(1)=3`
-/

namespace A375726.P15455624634452063523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 1) + a (n - 2) - (-1) ^ n

end

end A375726.P15455624634452063523

namespace A375726

/-- `2*a(n-1)+a(n-2)-(-1)^n` -/
def P15455624634452063523.Spec : Prop :=
  ∀ n, P15455624634452063523.a n = A375726 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15455624634452063523.correct : P15455624634452063523.Spec := by
  sequence_tactic Tactics.keepers_merged [A375726] [A375726.P15455624634452063523.a, A375726.P4119834171023144462.a] []

end A375726

/-! ## A375726.P4119834171023144462

`a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=6`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A375726

/-- `a(n-1)+3*a(n-2)+a(n-3)` -/
def P4119834171023144462.Spec : Prop :=
  ∀ n, (P4119834171023144462.a n : ℤ) = A375726 n

theorem P4119834171023144462.correct : P4119834171023144462.Spec := by
  intro n
  simp only [A375726]

end A375726

/-! ## A375726.P17947396266415083165

`A098790(n)+A000035(n)`
-/

namespace A375726.P17947396266415083165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098790 n + A000035 n

end

end A375726.P17947396266415083165

namespace A375726

/-- `A098790(n)+A000035(n)` -/
def P17947396266415083165.Spec : Prop :=
  ∀ n, P17947396266415083165.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17947396266415083165.correct : P17947396266415083165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P17947396266415083165.a, A375726.P4119834171023144462.a] [A000035, A000035.P2023072528413494694.a, A098790, A098790.P1980326544701463307.a]

end A375726

/-! ## A375726.P677077383285302693

`∑[A002203(n)-A111954(n)]`
-/

namespace A375726.P677077383285302693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n - A111954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375726.P677077383285302693

namespace A375726

/-- `∑[A002203(n)-A111954(n)]` -/
def P677077383285302693.Spec : Prop :=
  ∀ n, P677077383285302693.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P677077383285302693.correct : P677077383285302693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P677077383285302693.f1, A375726.P677077383285302693.a, A375726.P4119834171023144462.a] [A002203, A002203.P17775519618444720850.a, A111954, A111954.P2161245122123074090.a, A000129, A000129.P3563729298025900801.a]

end A375726

/-! ## A375726.P6649994245570677454

`A097076(n)+A000129(n+1)`
-/

namespace A375726.P6649994245570677454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097076 n + A000129 (n + 1)

end

end A375726.P6649994245570677454

namespace A375726

/-- `A097076(n)+A000129(n+1)` -/
def P6649994245570677454.Spec : Prop :=
  ∀ n, P6649994245570677454.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6649994245570677454.correct : P6649994245570677454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P6649994245570677454.a, A375726.P4119834171023144462.a] [A000129, A000129.P3563729298025900801.a, A097076, A097076.P14805023492765033289.a]

end A375726

/-! ## A375726.P15029671514722564951

`A097075(n+1)+A001333(n)`
-/

namespace A375726.P15029671514722564951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097075 (n + 1) + A001333 n

end

end A375726.P15029671514722564951

namespace A375726

/-- `A097075(n+1)+A001333(n)` -/
def P15029671514722564951.Spec : Prop :=
  ∀ n, P15029671514722564951.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15029671514722564951.correct : P15029671514722564951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P15029671514722564951.a, A375726.P4119834171023144462.a] [A001333, A001333.P7655660048620087713.a, A097075, A097075.P6915232925121740084.a]

end A375726

/-! ## A375726.P9308482213084808655

`A215928(n+1)+A097076(n)`
-/

namespace A375726.P9308482213084808655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 1) + A097076 n

end

end A375726.P9308482213084808655

namespace A375726

/-- `A215928(n+1)+A097076(n)` -/
def P9308482213084808655.Spec : Prop :=
  ∀ n, P9308482213084808655.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9308482213084808655.correct : P9308482213084808655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P9308482213084808655.a, A375726.P4119834171023144462.a] [A097076, A097076.P14805023492765033289.a, A215928, A215928.P9292469542158918024.a]

end A375726

/-! ## A375726.P16036360855866609977

`A228797(n+1)-A111352(n)`
-/

namespace A375726.P16036360855866609977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228797 (n + 1) - A111352 n

end

end A375726.P16036360855866609977

namespace A375726

/-- `A228797(n+1)-A111352(n)` -/
def P16036360855866609977.Spec : Prop :=
  ∀ n, P16036360855866609977.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16036360855866609977.correct : P16036360855866609977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P16036360855866609977.a, A375726.P4119834171023144462.a] [A111352, A111352.P15962110113704081257.a, A228797, A228797.P7229525731169083612.a]

end A375726

/-! ## A375726.P121105435621537375

`A097076(n+1)+2*A097076(n)`
-/

namespace A375726.P121105435621537375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097076 (n + 1) + 2 * A097076 n

end

end A375726.P121105435621537375

namespace A375726

/-- `A097076(n+1)+2*A097076(n)` -/
def P121105435621537375.Spec : Prop :=
  ∀ n, P121105435621537375.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P121105435621537375.correct : P121105435621537375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P121105435621537375.a, A375726.P4119834171023144462.a] [A097076, A097076.P14805023492765033289.a]

end A375726

/-! ## A375726.P6284164236694761526

`A097076(n)+A113225(n)+A105635(n)`
-/

namespace A375726.P6284164236694761526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097076 n + (A113225 n + A105635 n)

end

end A375726.P6284164236694761526

namespace A375726

/-- `A097076(n)+A113225(n)+A105635(n)` -/
def P6284164236694761526.Spec : Prop :=
  ∀ n, P6284164236694761526.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6284164236694761526.correct : P6284164236694761526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P6284164236694761526.a, A375726.P4119834171023144462.a] [A097076, A097076.P14805023492765033289.a, A105635, A105635.P1354362728701359914.a, A113225, A113225.P9197875293737969191.a]

end A375726

/-! ## A375726.P2567627465075843119

`A097075(n+1)+A097076(n)+A097075(n)`
-/

namespace A375726.P2567627465075843119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097075 (n + 1) + (A097076 n + A097075 n)

end

end A375726.P2567627465075843119

namespace A375726

/-- `A097075(n+1)+A097076(n)+A097075(n)` -/
def P2567627465075843119.Spec : Prop :=
  ∀ n, P2567627465075843119.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2567627465075843119.correct : P2567627465075843119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P2567627465075843119.a, A375726.P4119834171023144462.a] [A097075, A097075.P6915232925121740084.a, A097076, A097076.P14805023492765033289.a]

end A375726

/-! ## A375726.P5528719299940048462

`A113727(n+1)+A113727(n)-A000129(n)`
-/

namespace A375726.P5528719299940048462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113727 (n + 1) + (A113727 n - A000129 n)

end

end A375726.P5528719299940048462

namespace A375726

/-- `A113727(n+1)+A113727(n)-A000129(n)` -/
def P5528719299940048462.Spec : Prop :=
  ∀ n, P5528719299940048462.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5528719299940048462.correct : P5528719299940048462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P5528719299940048462.a, A375726.P4119834171023144462.a] [A000129, A000129.P3563729298025900801.a, A113727, A113727.P3530867246785022383.a]

end A375726

/-! ## A375726.P7066953219627820383

`A000129(n+1)+A097075(n+1)-A000129(n)`
-/

namespace A375726.P7066953219627820383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A097075 (n + 1) - A000129 n)

end

end A375726.P7066953219627820383

namespace A375726

/-- `A000129(n+1)+A097075(n+1)-A000129(n)` -/
def P7066953219627820383.Spec : Prop :=
  ∀ n, P7066953219627820383.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7066953219627820383.correct : P7066953219627820383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P7066953219627820383.a, A375726.P4119834171023144462.a] [A000129, A000129.P3563729298025900801.a, A097075, A097075.P6915232925121740084.a]

end A375726

/-! ## A375726.P8655346310471712696

`A048654(n)-a(n-1)` with `a(0)=1`
-/

namespace A375726.P8655346310471712696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A048654 n - a (n - 1)

end

end A375726.P8655346310471712696

namespace A375726

/-- `A048654(n)-a(n-1)` -/
def P8655346310471712696.Spec : Prop :=
  ∀ n, P8655346310471712696.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8655346310471712696.correct : P8655346310471712696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P8655346310471712696.a, A375726.P4119834171023144462.a] [A048654, A048654.P7288807868170625605.a]

end A375726

/-! ## A375726.P1418523094484308071

`A098586(n)-A113224(n)`
-/

namespace A375726.P1418523094484308071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098586 n - A113224 n

end

end A375726.P1418523094484308071

namespace A375726

/-- `A098586(n)-A113224(n)` -/
def P1418523094484308071.Spec : Prop :=
  ∀ n, P1418523094484308071.a n = A375726 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1418523094484308071.correct : P1418523094484308071.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A375726] [A375726.P1418523094484308071.a, A375726.P4119834171023144462.a] [A098586, A098586.P14380985845312138446.a, A113224, A113224.P17804576340316238589.a, A000035, A000035.P2023072528413494694.a, A001333, A001333.P7655660048620087713.a]

end A375726

/-! ## A375726.P5348052137137106144

`A111955(n+1)-A097076(n)`
-/

namespace A375726.P5348052137137106144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111955 (n + 1) - A097076 n

end

end A375726.P5348052137137106144

namespace A375726

/-- `A111955(n+1)-A097076(n)` -/
def P5348052137137106144.Spec : Prop :=
  ∀ n, P5348052137137106144.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5348052137137106144.correct : P5348052137137106144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P5348052137137106144.a, A375726.P4119834171023144462.a] [A097076, A097076.P14805023492765033289.a, A111955, A111955.P17725153685513830976.a, A078343, A078343.P1646667795740139049.a]

end A375726

/-! ## A375726.P10478392887664521612

`A113224(n+1)-A033539(n+2)`
-/

namespace A375726.P10478392887664521612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113224 (n + 1) - A033539 (n + 2)

end

end A375726.P10478392887664521612

namespace A375726

/-- `A113224(n+1)-A033539(n+2)` -/
def P10478392887664521612.Spec : Prop :=
  ∀ n, P10478392887664521612.a n = A375726 n

end A375726

/-! ## A375726.P204292429769620829

`A048739(n+1)-A080039(n+1)`
-/

namespace A375726.P204292429769620829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048739 (n + 1) - A080039 (n + 1)

end

end A375726.P204292429769620829

namespace A375726

/-- `A048739(n+1)-A080039(n+1)` -/
def P204292429769620829.Spec : Prop :=
  ∀ n, P204292429769620829.a n = A375726 n

end A375726

/-! ## A375726.P16224138597146611030

`A166868(n)-(A166867(n)+A000129(n))`
-/

namespace A375726.P16224138597146611030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166868 n - (A166867 n + A000129 n)

end

end A375726.P16224138597146611030

namespace A375726

/-- `A166868(n)-(A166867(n)+A000129(n))` -/
def P16224138597146611030.Spec : Prop :=
  ∀ n, P16224138597146611030.a n = A375726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16224138597146611030.correct : P16224138597146611030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375726] [A375726.P16224138597146611030.a, A375726.P4119834171023144462.a] [A000129, A000129.P3563729298025900801.a, A166867, A166867.P15018927768711477870.a, A166868, A166868.P9864211694528415010.a]

end A375726

/-!
# A375728: Least number k such that the concatenation of n consecutive numbers from k to k+n-1 is divisible by their sum.

The programs for A375728, there is no canonical definition to state claims against.
-/

/-! ## A375728.P3722619519345608343

`A001207(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=1, a(5)=5`
-/

namespace A375728.P3722619519345608343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 1, 5] fun n a =>
  A001207 (a (n - 1)).toNat

end

end A375728.P3722619519345608343

/-! ## A375728.P2985773127965561449

`A068091(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=1, a(5)=5`
-/

namespace A375728.P2985773127965561449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 1, 5] fun n a =>
  A068091 (a (n - 1)).toNat

end

end A375728.P2985773127965561449

/-! ## A375728.P13455179198853548170

`A167012(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=1, a(5)=5`
-/

namespace A375728.P13455179198853548170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 1, 5] fun n a =>
  A167012 (a (n - 1)).toNat

end

end A375728.P13455179198853548170

/-!
# A375730: a(n) = n^n + n*n + n+n + 1.

The programs for A375730, the canonical program `A375730.P3280158583342801557` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375730 has offset 0).

The definition of A375730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^n+n*n+n+n+1` (program `A375730.P3280158583342801557`, by `A375730.P3280158583342801557.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375730.P9044090580760041022

`n^n+(n+1)²`
-/

namespace A375730.P9044090580760041022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ n + (n + 1) ^ 2

end

end A375730.P9044090580760041022

namespace A375730

/-- `n^n+(n+1)²` -/
def P9044090580760041022.Spec : Prop :=
  ∀ n, (P9044090580760041022.a n : ℤ) = A375730 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9044090580760041022.correct : P9044090580760041022.Spec := by
  sequence_tactic Tactics.unfold_ring [A375730] [A375730.P9044090580760041022.a, A375730.P3280158583342801557.a] []

end A375730

/-! ## A375730.P3280158583342801557

`n^n+n*n+n+n+1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A375730

/-- `n^n+n*n+n+n+1` -/
def P3280158583342801557.Spec : Prop :=
  ∀ n, (P3280158583342801557.a n : ℤ) = A375730 n

theorem P3280158583342801557.correct : P3280158583342801557.Spec := by
  intro n
  simp only [A375730]

end A375730

/-! ## A375730.P10112583423887410434

`∑[a(n-1)+2]+n^n` with `a(0)=1`
-/

namespace A375730.P10112583423887410434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ n

end

end A375730.P10112583423887410434

namespace A375730

/-- `∑[a(n-1)+2]+n^n` -/
def P10112583423887410434.Spec : Prop :=
  ∀ n, (P10112583423887410434.a n : ℤ) = A375730 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10112583423887410434.correct : P10112583423887410434.Spec := by
  sequence_tactic Tactics.keepers_merged [A375730] [A375730.P10112583423887410434.f1, A375730.P10112583423887410434.a, A375730.P3280158583342801557.a] []

end A375730

/-! ## A375730.P8634650698063331656

`record[A245732(n)+A060734(n+1)]`
-/

namespace A375730.P8634650698063331656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245732 n + A060734 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375730.P8634650698063331656

namespace A375730

/-- `record[A245732(n)+A060734(n+1)]` -/
def P8634650698063331656.Spec : Prop :=
  ∀ n, P8634650698063331656.a n = A375730 n

end A375730

/-! ## A375730.P13216598104289693553

`record[A362856(n)+A128077(n+1)]`
-/

namespace A375730.P13216598104289693553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362856 n + A128077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375730.P13216598104289693553

namespace A375730

/-- `record[A362856(n)+A128077(n+1)]` -/
def P13216598104289693553.Spec : Prop :=
  ∀ n, P13216598104289693553.a n = A375730 n

end A375730

/-!
# A375731: a(n) is the number of partitions of n having a square number of parts whose sum of squares is a square.

The programs for A375731, there is no canonical definition to state claims against.
-/

/-! ## A375731.P13920671646756148256

`A126305(A122454(n))`
-/

namespace A375731.P13920671646756148256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126305 (A122454 n).toNat

end

end A375731.P13920671646756148256

/-! ## A375731.P1244857150618753151

`A359306(∑[A129103(floor(n/4))])`
-/

namespace A375731.P1244857150618753151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129103 ⌊(n : ℚ) / 4⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359306 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A375731.P1244857150618753151

/-! ## A375731.P87925255034838390

`A279060(A049964(n+1))+A112765(n+1)`
-/

namespace A375731.P87925255034838390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279060 (A049964 (n + 1)).toNat + A112765 (n + 1)

end

end A375731.P87925255034838390

/-! ## A375731.P4901483679239476192

`gcd(A264990(A038086(n+1)), A372167(n+3))`
-/

namespace A375731.P4901483679239476192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A264990 (A038086 (n + 1)).toNat) (A372167 (n + 3))

end

end A375731.P4901483679239476192

/-!
# A375734: Indices of consecutive prime-powers (exclusive) differing by 1. Positions of 1's in A057820.

The programs for A375734, there is no canonical definition to state claims against.
-/

/-! ## A375734.P9170876820982797279

`∑[A373671(1+n)]`
-/

namespace A375734.P9170876820982797279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373671 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375734.P9170876820982797279

/-! ## A375734.P5669996793788445926

`A373671(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A375734.P5669996793788445926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A373671 (n + 1) + a (n - 1)

end

end A375734.P5669996793788445926

/-! ## A375734.P15877778862530660784

`eq[1, A275120(n+1)]`
-/

namespace A375734.P15877778862530660784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A375734.P15877778862530660784

/-! ## A375734.P390129092155166519

`eq[1, A057820(n+2)]+1`
-/

namespace A375734.P390129092155166519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375734.P390129092155166519

/-! ## A375734.P12248837481538677866

`eq[A022932(n), A057820(n+1)]`
-/

namespace A375734.P12248837481538677866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022932 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375734.P12248837481538677866

/-!
# A375735: First differences of non-prime-powers (inclusive).

The programs for A375735, the canonical program `A375735.P10748845840763269792` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375735 has offset 1).

The definition of A375735 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375735.P10748845840763269792

`Δ[lt[1, A001221(n+1)]]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A375735

/-- `Δ[lt[1, A001221(n+1)]]` -/
def P10748845840763269792.Spec : Prop :=
  ∀ n, P10748845840763269792.a n = A375735 (n + 1)

theorem P10748845840763269792.correct : P10748845840763269792.Spec := by
  intro n
  simp only [A375735, Nat.add_sub_cancel]

end A375735

/-! ## A375735.P13779684227049563402

`Δ[lt[1, A259936(n+1)]]`
-/

namespace A375735.P13779684227049563402
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259936 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P13779684227049563402

namespace A375735

/-- `Δ[lt[1, A259936(n+1)]]` -/
def P13779684227049563402.Spec : Prop :=
  ∀ n, P13779684227049563402.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P10273425847146175489

`A376599(n)+a(n-1)` with `a(0)=4`
-/

namespace A375735.P10273425847146175489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A376599 n + a (n - 1)

end

end A375735.P10273425847146175489

namespace A375735

/-- `A376599(n)+a(n-1)` -/
def P10273425847146175489.Spec : Prop :=
  ∀ n, P10273425847146175489.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P1858343621797932062

`A375708(2+n)`
-/

namespace A375735.P1858343621797932062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375708 (2 + n)

end

end A375735.P1858343621797932062

namespace A375735

/-- `A375708(2+n)` -/
def P1858343621797932062.Spec : Prop :=
  ∀ n, P1858343621797932062.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P10377558263748500100

`Δ[A024619(1+n)]`
-/

namespace A375735.P10377558263748500100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375735.P10377558263748500100

namespace A375735

/-- `Δ[A024619(1+n)]` -/
def P10377558263748500100.Spec : Prop :=
  ∀ n, P10377558263748500100.a n = A375735 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10377558263748500100.correct : P10377558263748500100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375735] [A375735.P10377558263748500100.f1, A375735.P10377558263748500100.a, A375735.P10748845840763269792.f2, A375735.P10748845840763269792.f3, A375735.P10748845840763269792.f1, A375735.P10748845840763269792.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A024619, A024619.P9899417178094494776.f1, A024619.P9899417178094494776.f2, A024619.P9899417178094494776.a]

end A375735

/-! ## A375735.P506057365430140178

`Δ[A080765(1+n)]`
-/

namespace A375735.P506057365430140178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375735.P506057365430140178

namespace A375735

/-- `Δ[A080765(1+n)]` -/
def P506057365430140178.Spec : Prop :=
  ∀ n, P506057365430140178.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P240558887995933004

`A024619(n+2)-A024619(n+1)`
-/

namespace A375735.P240558887995933004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 2) - A024619 (n + 1)

end

end A375735.P240558887995933004

namespace A375735

/-- `A024619(n+2)-A024619(n+1)` -/
def P240558887995933004.Spec : Prop :=
  ∀ n, P240558887995933004.a n = A375735 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P240558887995933004.correct : P240558887995933004.Spec := by
  sequence_tactic Tactics.unfold_references [A375735] [A375735.P240558887995933004.a, A375735.P10748845840763269792.f2, A375735.P10748845840763269792.f3, A375735.P10748845840763269792.f1, A375735.P10748845840763269792.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A024619, A024619.P9899417178094494776.f1, A024619.P9899417178094494776.f2, A024619.P9899417178094494776.a] {features := []}

end A375735

/-! ## A375735.P8823306659332132653

`A080765(n+2)-A080765(n+1)`
-/

namespace A375735.P8823306659332132653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 2) - A080765 (n + 1)

end

end A375735.P8823306659332132653

namespace A375735

/-- `A080765(n+2)-A080765(n+1)` -/
def P8823306659332132653.Spec : Prop :=
  ∀ n, P8823306659332132653.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P17828465447941962987

`Δ[A361102(2+n)]`
-/

namespace A375735.P17828465447941962987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375735.P17828465447941962987

namespace A375735

/-- `Δ[A361102(2+n)]` -/
def P17828465447941962987.Spec : Prop :=
  ∀ n, P17828465447941962987.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P1282560771996416236

`A361102(n+3)-A361102(n+2)`
-/

namespace A375735.P1282560771996416236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 3) - A361102 (n + 2)

end

end A375735.P1282560771996416236

namespace A375735

/-- `A361102(n+3)-A361102(n+2)` -/
def P1282560771996416236.Spec : Prop :=
  ∀ n, P1282560771996416236.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P10702044360097756776

`Δ[A387335(n+4)]`
-/

namespace A375735.P10702044360097756776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387335 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375735.P10702044360097756776

namespace A375735

/-- `Δ[A387335(n+4)]` -/
def P10702044360097756776.Spec : Prop :=
  ∀ n, P10702044360097756776.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P11189816119729085640

`Δ[fp[A085970(n+1)]]`
-/

namespace A375735.P11189816119729085640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085970 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P11189816119729085640

namespace A375735

/-- `Δ[fp[A085970(n+1)]]` -/
def P11189816119729085640.Spec : Prop :=
  ∀ n, P11189816119729085640.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P9745048641138486094

`Δ[lt[1, A007875(n+1)]]`
-/

namespace A375735.P9745048641138486094
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007875 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P9745048641138486094

namespace A375735

/-- `Δ[lt[1, A007875(n+1)]]` -/
def P9745048641138486094.Spec : Prop :=
  ∀ n, P9745048641138486094.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P1725270323388777952

`Δ[eq[1, A014963(n+2)]]`
-/

namespace A375735.P1725270323388777952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P1725270323388777952

namespace A375735

/-- `Δ[eq[1, A014963(n+2)]]` -/
def P1725270323388777952.Spec : Prop :=
  ∀ n, P1725270323388777952.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P15512578181670356129

`Δ[lt[2, A034444(n+1)]]`
-/

namespace A375735.P15512578181670356129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P15512578181670356129

namespace A375735

/-- `Δ[lt[2, A034444(n+1)]]` -/
def P15512578181670356129.Spec : Prop :=
  ∀ n, P15512578181670356129.a n = A375735 (n + 1)

end A375735

/-! ## A375735.P17313788098617099963

`Δ[lt[A100994(n+2), 2]]`
-/

namespace A375735.P17313788098617099963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375735.P17313788098617099963

namespace A375735

/-- `Δ[lt[A100994(n+2), 2]]` -/
def P17313788098617099963.Spec : Prop :=
  ∀ n, P17313788098617099963.a n = A375735 (n + 1)

end A375735

/-!
# A375736: Length of the n-th maximal anti-run of adjacent (increasing by more than one at a time) non-perfect-powers.

The programs for A375736, the canonical program `A375736.P2717895297295824351` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375736 has offset 1).

The definition of A375736 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375736.P2717895297295824351

`Δ[comp[A375714(1+n)]]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A375736

/-- `Δ[comp[A375714(1+n)]]` -/
def P2717895297295824351.Spec : Prop :=
  ∀ n, P2717895297295824351.a n = A375736 (n + 1)

theorem P2717895297295824351.correct : P2717895297295824351.Spec := by
  intro n
  simp only [A375736, Nat.add_sub_cancel]

end A375736

/-! ## A375736.P5042485139939757701

`Δ[comp[∑[A375702(1+n)]]]`
-/

namespace A375736.P5042485139939757701
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375702 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P5042485139939757701

namespace A375736

/-- `Δ[comp[∑[A375702(1+n)]]]` -/
def P5042485139939757701.Spec : Prop :=
  ∀ n, P5042485139939757701.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P12282685393651750941

`Δ[comp[∑[A053289(n+1)-1]]]`
-/

namespace A375736.P12282685393651750941
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053289 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P12282685393651750941

namespace A375736

/-- `Δ[comp[∑[A053289(n+1)-1]]]` -/
def P12282685393651750941.Spec : Prop :=
  ∀ n, P12282685393651750941.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P10970193625627037924

`Δ[comp[A045542(n+1)-(n+1)]]`
-/

namespace A375736.P10970193625627037924
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1) - (n + 1 : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P10970193625627037924

namespace A375736

/-- `Δ[comp[A045542(n+1)-(n+1)]]` -/
def P10970193625627037924.Spec : Prop :=
  ∀ n, P10970193625627037924.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P8787551380542547050

`Δ[∪[A004006(n), A375740(n+1)]]`
-/

namespace A375736.P8787551380542547050
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375740 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P8787551380542547050

namespace A375736

/-- `Δ[∪[A004006(n), A375740(n+1)]]` -/
def P8787551380542547050.Spec : Prop :=
  ∀ n, P8787551380542547050.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P7402338143858668341

`Δ[comp[A001597(n+1)-A065033(2*n)]]`
-/

namespace A375736.P7402338143858668341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1) - A065033 (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P7402338143858668341

namespace A375736

/-- `Δ[comp[A001597(n+1)-A065033(2*n)]]` -/
def P7402338143858668341.Spec : Prop :=
  ∀ n, P7402338143858668341.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P7797491052074499567

`Δ[∪[A052443(2*n+1), A375740(n+1)]]`
-/

namespace A375736.P7797491052074499567
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052443 (2 * n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375740 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A375736.P7797491052074499567

namespace A375736

/-- `Δ[∪[A052443(2*n+1), A375740(n+1)]]` -/
def P7797491052074499567.Spec : Prop :=
  ∀ n, P7797491052074499567.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P3749172600377040169

`ceil(sqrt(Δ[A375738(n+1)]))`
-/

namespace A375736.P3749172600377040169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (n + 1) - f1 n : ℝ)⌉

end

end A375736.P3749172600377040169

namespace A375736

/-- `ceil(sqrt(Δ[A375738(n+1)]))` -/
def P3749172600377040169.Spec : Prop :=
  ∀ n, P3749172600377040169.a n = A375736 (n + 1)

end A375736

/-! ## A375736.P8464066556177532876

`runs[fp[A375740(n+1)]]`
-/

namespace A375736.P8464066556177532876
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375740 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A375736.P8464066556177532876

namespace A375736

/-- `runs[fp[A375740(n+1)]]` -/
def P8464066556177532876.Spec : Prop :=
  ∀ n, (P8464066556177532876.a n : ℤ) = A375736 (n + 1)

end A375736

/-!
# A375738: Minimum of the n-th maximal anti-run of adjacent (increasing by more than one at a time) non-perfect-powers.

The programs for A375738, the canonical program `A375738.P10726202314907270695` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375738 has offset 1).

The definition of A375738 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375738.P10726202314907270695

`record[A052410(A052410(1+n)+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375738

/-- `record[A052410(A052410(1+n)+1)]` -/
def P10726202314907270695.Spec : Prop :=
  ∀ n, P10726202314907270695.a n = A375738 (n + 1)

theorem P10726202314907270695.correct : P10726202314907270695.Spec := by
  intro n
  simp only [A375738, Nat.add_sub_cancel]

end A375738

/-! ## A375738.P7735117288581906908

`∩[A175082(n+1)+1, A175082(n+1)]`
-/

namespace A375738.P7735117288581906908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175082 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375738.P7735117288581906908

namespace A375738

/-- `∩[A175082(n+1)+1, A175082(n+1)]` -/
def P7735117288581906908.Spec : Prop :=
  ∀ n, (P7735117288581906908.a n : ℤ) = A375738 (n + 1)

end A375738

/-! ## A375738.P4541860863466661125

`eq[n+1, A112537(n+1)]+2`
-/

namespace A375738.P4541860863466661125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112537 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A375738.P4541860863466661125

namespace A375738

/-- `eq[n+1, A112537(n+1)]+2` -/
def P4541860863466661125.Spec : Prop :=
  ∀ n, (P4541860863466661125.a n : ℤ) = A375738 (n + 1)

end A375738

/-! ## A375738.P701464789439522555

`lt[1, A074984(C(3, n+2)+n)]+1`
-/

namespace A375738.P701464789439522555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (Nat.choose 3 (n + 2) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A375738.P701464789439522555

namespace A375738

/-- `lt[1, A074984(C(3, n+2)+n)]+1` -/
def P701464789439522555.Spec : Prop :=
  ∀ n, (P701464789439522555.a n : ℤ) = A375738 (n + 1)

end A375738

/-! ## A375738.P15963589842712082491

`record[A175781(A175781(1+n)+1)]`
-/

namespace A375738.P15963589842712082491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175781 (A175781 (1 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375738.P15963589842712082491

namespace A375738

/-- `record[A175781(A175781(1+n)+1)]` -/
def P15963589842712082491.Spec : Prop :=
  ∀ n, P15963589842712082491.a n = A375738 (n + 1)

end A375738

/-! ## A375738.P12966221051761156137

`record[A304491(A304491(1+n)+1)]`
-/

namespace A375738.P12966221051761156137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304491 (A304491 (1 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375738.P12966221051761156137

namespace A375738

/-- `record[A304491(A304491(1+n)+1)]` -/
def P12966221051761156137.Spec : Prop :=
  ∀ n, P12966221051761156137.a n = A375738 (n + 1)

end A375738

/-! ## A375738.P9381976391278579481

`record[A327501(A327501(n+1)+1)]`
-/

namespace A375738.P9381976391278579481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327501 (A327501 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375738.P9381976391278579481

namespace A375738

/-- `record[A327501(A327501(n+1)+1)]` -/
def P9381976391278579481.Spec : Prop :=
  ∀ n, P9381976391278579481.a n = A375738 (n + 1)

end A375738

/-! ## A375738.P7641291545686859735

`eq[A346403(n+1), A346403(n+2)]+2`
-/

namespace A375738.P7641291545686859735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346403 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A375738.P7641291545686859735

namespace A375738

/-- `eq[A346403(n+1), A346403(n+2)]+2` -/
def P7641291545686859735.Spec : Prop :=
  ∀ n, (P7641291545686859735.a n : ℤ) = A375738 (n + 1)

end A375738

/-! ## A375738.P351564437859189735

`record[A052410(A025478(n+1)+1)]`
-/

namespace A375738.P351564437859189735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A025478 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375738.P351564437859189735

namespace A375738

/-- `record[A052410(A025478(n+1)+1)]` -/
def P351564437859189735.Spec : Prop :=
  ∀ n, P351564437859189735.a n = A375738 (n + 1)

end A375738

/-!
# A375739: Maximum of the n-th maximal anti-run of adjacent (increasing by more than one at a time) non-perfect-powers.

The programs for A375739, the canonical program `A375739.P5125429011540190333` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375739 has offset 1).

The definition of A375739 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375739.P5125429011540190333

`A375738(n+2)-1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A375739

/-- `A375738(n+2)-1` -/
def P5125429011540190333.Spec : Prop :=
  ∀ n, P5125429011540190333.a n = A375739 (n + 1)

theorem P5125429011540190333.correct : P5125429011540190333.Spec := by
  intro n
  simp only [A375739, Nat.add_sub_cancel]

end A375739

/-! ## A375739.P4671794381050476990

`A007916(A375740(n+1))`
-/

namespace A375739.P4671794381050476990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (A375740 (n + 1)).toNat

end

end A375739.P4671794381050476990

namespace A375739

/-- `A007916(A375740(n+1))` -/
def P4671794381050476990.Spec : Prop :=
  ∀ n, P4671794381050476990.a n = A375739 (n + 1)

end A375739

/-! ## A375739.P913465103226463331

`lt[1, A069584(1+n)]`
-/

namespace A375739.P913465103226463331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069584 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A375739.P913465103226463331

namespace A375739

/-- `lt[1, A069584(1+n)]` -/
def P913465103226463331.Spec : Prop :=
  ∀ n, (P913465103226463331.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P3295556312096999523

`lt[1, A074984(1+n)]+1`
-/

namespace A375739.P3295556312096999523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A375739.P3295556312096999523

namespace A375739

/-- `lt[1, A074984(1+n)]+1` -/
def P3295556312096999523.Spec : Prop :=
  ∀ n, (P3295556312096999523.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P13260438259668339734

`lt[1, n/A081676(n+1)]`
-/

namespace A375739.P13260438259668339734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A081676 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A375739.P13260438259668339734

namespace A375739

/-- `lt[1, n/A081676(n+1)]` -/
def P13260438259668339734.Spec : Prop :=
  ∀ n, (P13260438259668339734.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P4712767516078902560

`lt[1, n-A081676(1+n)+1]`
-/

namespace A375739.P4712767516078902560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A081676 (1 + n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A375739.P4712767516078902560

namespace A375739

/-- `lt[1, n-A081676(1+n)+1]` -/
def P4712767516078902560.Spec : Prop :=
  ∀ n, (P4712767516078902560.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P15223628988482233301

`comp[row(C(A074984(n+1), 2))+n]+1`
-/

namespace A375739.P15223628988482233301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A074984 (n + 1)).toNat 2) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A375739.P15223628988482233301

namespace A375739

/-- `comp[row(C(A074984(n+1), 2))+n]+1` -/
def P15223628988482233301.Spec : Prop :=
  ∀ n, (P15223628988482233301.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P840546889764833527

`A023443(A375738(n+2))`
-/

namespace A375739.P840546889764833527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A375738 (n + 2)).toNat

end

end A375739.P840546889764833527

namespace A375739

/-- `A023443(A375738(n+2))` -/
def P840546889764833527.Spec : Prop :=
  ∀ n, P840546889764833527.a n = A375739 (n + 1)

end A375739

/-! ## A375739.P6855503605257170069

`comp[A081676(n+1)-A112526(n+1)]`
-/

namespace A375739.P6855503605257170069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (n + 1) - A112526 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375739.P6855503605257170069

namespace A375739

/-- `comp[A081676(n+1)-A112526(n+1)]` -/
def P6855503605257170069.Spec : Prop :=
  ∀ n, (P6855503605257170069.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P15616760664680585362

`comp[eq[1, A069584(n+1)!%2]]`
-/

namespace A375739.P15616760664680585362
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A069584 (n + 1)).toNat % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A375739.P15616760664680585362

namespace A375739

/-- `comp[eq[1, A069584(n+1)!%2]]` -/
def P15616760664680585362.Spec : Prop :=
  ∀ n, (P15616760664680585362.a n : ℤ) = A375739 (n + 1)

end A375739

/-! ## A375739.P13719010185582470887

`record[A360964(∑[n+2])]`
-/

namespace A375739.P13719010185582470887
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360964 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375739.P13719010185582470887

namespace A375739

/-- `record[A360964(∑[n+2])]` -/
def P13719010185582470887.Spec : Prop :=
  ∀ n, P13719010185582470887.a n = A375739 (n + 1)

end A375739

/-!
# A375740: Numbers k such that A007916(k+1) - A007916(k) = 1. In other words, the k-th non-perfect-power is 1 less than the next.

The programs for A375740, the canonical program `A375740.P573577487383928965` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375740 has offset 1).

The definition of A375740 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375740.P15877739633700335716

`∑[A375736(1+n)]`
-/

namespace A375740.P15877739633700335716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375736 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375740.P15877739633700335716

namespace A375740

/-- `∑[A375736(1+n)]` -/
def P15877739633700335716.Spec : Prop :=
  ∀ n, P15877739633700335716.a n = A375740 (n + 1)

end A375740

/-! ## A375740.P14765349269352540272

`comp[∑[A076412(n)-1]]`
-/

namespace A375740.P14765349269352540272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375740.P14765349269352540272

namespace A375740

/-- `comp[∑[A076412(n)-1]]` -/
def P14765349269352540272.Spec : Prop :=
  ∀ n, (P14765349269352540272.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P573577487383928965

`eq[1, A375706(1+n)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A375740

/-- `eq[1, A375706(1+n)]+1` -/
def P573577487383928965.Spec : Prop :=
  ∀ n, (P573577487383928965.a n : ℤ) = A375740 (n + 1)

theorem P573577487383928965.correct : P573577487383928965.Spec := by
  intro n
  simp only [A375740, Nat.add_sub_cancel]

end A375740

/-! ## A375740.P17156468776521973819

`lt[A375706(n+1), 2]+1`
-/

namespace A375740.P17156468776521973819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375706 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A375740.P17156468776521973819

namespace A375740

/-- `lt[A375706(n+1), 2]+1` -/
def P17156468776521973819.Spec : Prop :=
  ∀ n, (P17156468776521973819.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P1408504501857523635

`comp[comp[A052410(n+2)]-n]`
-/

namespace A375740.P1408504501857523635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (n + 2)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375740.P1408504501857523635

namespace A375740

/-- `comp[comp[A052410(n+2)]-n]` -/
def P1408504501857523635.Spec : Prop :=
  ∀ n, (P1408504501857523635.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P6817978678237876457

`comp[A375714(n+1)-1]+1`
-/

namespace A375740.P6817978678237876457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375714 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A375740.P6817978678237876457

namespace A375740

/-- `comp[A375714(n+1)-1]+1` -/
def P6817978678237876457.Spec : Prop :=
  ∀ n, (P6817978678237876457.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P3686575414283278697

`comp[A001597(n+1)-(n+1)]`
-/

namespace A375740.P3686575414283278697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1) - (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375740.P3686575414283278697

namespace A375740

/-- `comp[A001597(n+1)-(n+1)]` -/
def P3686575414283278697.Spec : Prop :=
  ∀ n, (P3686575414283278697.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P11250893017299376582

`comp[comp[A007916(n+1)]-n]`
-/

namespace A375740.P11250893017299376582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A375740.P11250893017299376582

namespace A375740

/-- `comp[comp[A007916(n+1)]-n]` -/
def P11250893017299376582.Spec : Prop :=
  ∀ n, (P11250893017299376582.a n : ℤ) = A375740 (n + 1)

end A375740

/-! ## A375740.P7163615491354143631

`A278029(A375739(n+1))`
-/

namespace A375740.P7163615491354143631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278029 (A375739 (n + 1)).toNat

end

end A375740.P7163615491354143631

namespace A375740

/-- `A278029(A375739(n+1))` -/
def P7163615491354143631.Spec : Prop :=
  ∀ n, P7163615491354143631.a n = A375740 (n + 1)

end A375740

/-!
# A375743: Decimal expansion of 30547/21600.

The programs for A375743, the canonical program `A375743.P6219411709704954307` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375743 has offset 1).

The definition of A375743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375743.P6219411709704954307

`ogf((1+4x+x^2+3x^3-2x^4-2x^6+7x^7+5x^8)/(1-x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A375743

/-- `ogf((1+4x+x^2+3x^3-2x^4-2x^6+7x^7+5x^8)/(1-x^3))` -/
def P6219411709704954307.Spec : Prop :=
  ∀ n, P6219411709704954307.a n = A375743 (n + 1)

theorem P6219411709704954307.correct : P6219411709704954307.Spec := by
  intro n
  simp only [A375743, Nat.add_sub_cancel]

end A375743

/-!
# A375744: Numbers that are the sum of 4 but no fewer nonzero squares and admit a representation with 4 distinct squares.

The programs for A375744, there is no canonical definition to state claims against.
-/

/-! ## A375744.P6081611281885573804

`lt[A005875(n), A025443(n)]`
-/

namespace A375744.P6081611281885573804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005875 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375744.P6081611281885573804

/-! ## A375744.P8840105914813833034

`filter[A001944(1+n), A072401(#)]`
-/

namespace A375744.P8840105914813833034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001944 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A072401 (f1 j).toNat = 1) n)

end

end A375744.P8840105914813833034

/-! ## A375744.P2102325578033949792

`filter[A004433(1+n), A072401(#)]`
-/

namespace A375744.P2102325578033949792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004433 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A072401 (f1 j).toNat = 1) n)

end

end A375744.P2102325578033949792

/-! ## A375744.P6899883640007112519

`∩[A001944(n+1), A004215(n+1)]`
-/

namespace A375744.P6899883640007112519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004215 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375744.P6899883640007112519

/-! ## A375744.P74126165049378072

`∩[A004215(n+1), A004433(n+1)]`
-/

namespace A375744.P74126165049378072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375744.P74126165049378072

/-! ## A375744.P4597594599961022323

`∩[A001944(n+1), A214328(n+1)]`
-/

namespace A375744.P4597594599961022323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375744.P4597594599961022323

/-! ## A375744.P16088538875275880379

`∩[A004433(n+1), A214328(n+1)]`
-/

namespace A375744.P16088538875275880379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375744.P16088538875275880379

/-!
# A375749: a(n) is the side y of smallest possible length in triangles with integer sides corresponding to x=A375748(n).

The programs for A375749, there is no canonical definition to state claims against.
-/

/-! ## A375749.P3904779919274198637

`A184967(A045583(2*n+1))-A025480(A066438(3*n+1))`
-/

namespace A375749.P3904779919274198637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (A045583 (2 * n + 1)).toNat - A025480 (A066438 (3 * n + 1)).toNat

end

end A375749.P3904779919274198637

/-! ## A375749.P16513645646861107142

`A184967(A045583(2*n+1))-A025480(A357554(3*n+1))`
-/

namespace A375749.P16513645646861107142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (A045583 (2 * n + 1)).toNat - A025480 (A357554 (3 * n + 1)).toNat

end

end A375749.P16513645646861107142

/-! ## A375749.P249587406161682515

`A184967(A045583(2*n+1))-A025480(A094918(3*n+5))`
-/

namespace A375749.P249587406161682515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (A045583 (2 * n + 1)).toNat - A025480 (A094918 (3 * n + 5)).toNat

end

end A375749.P249587406161682515

/-!
# A375750: Numbers k such that 4*k+1 is the hypotenuse of a primitive Pythagorean triangle with an odd short leg.

The programs for A375750, there is no canonical definition to state claims against.
-/

/-! ## A375750.P2348306721292373731

`lt[A000040(n+1)², A363931(n+1)]`
-/

namespace A375750.P2348306721292373731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375750.P2348306721292373731

/-! ## A375750.P10297403731820516232

`lt[A000961(A001844(n)), A363931(n+1)]`
-/

namespace A375750.P10297403731820516232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A001844 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375750.P10297403731820516232

/-! ## A375750.P2941395318270539078

`lt[A227196(A361600(n)), A227196(n+1)]`
-/

namespace A375750.P2941395318270539078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227196 (A361600 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227196 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375750.P2941395318270539078

/-! ## A375750.P14731838014745565623

`lt[A000108(A111800(n+1)), A363931(n+1)]`
-/

namespace A375750.P14731838014745565623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A111800 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375750.P14731838014745565623

/-! ## A375750.P783599544968615664

`lt[A361120(A188211(n+1)), A001462(n+1)]`
-/

namespace A375750.P783599544968615664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361120 (A188211 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375750.P783599544968615664

/-!
# A375751: a(n) is the difference between F=A000045(n) and the largest prime not exceeding F.

The programs for A375751, there is no canonical definition to state claims against.
-/

/-! ## A375751.P1041962126613970838

`A000045(n+3)-A138184(n+3)`
-/

namespace A375751.P1041962126613970838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) - A138184 (n + 3)

end

end A375751.P1041962126613970838

/-! ## A375751.P6312252986643641684

`A020695(n)-A138184(n+3)`
-/

namespace A375751.P6312252986643641684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A138184 (n + 3)

end

end A375751.P6312252986643641684

/-! ## A375751.P15853161369498717426

`A094443(A000217(n))%A138184(n+3)`
-/

namespace A375751.P15853161369498717426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094443 (A000217 n).toNat) (A138184 (n + 3))

end

end A375751.P15853161369498717426

/-! ## A375751.P736342881276142152

`A020695(n)-A151799(A020695(n)+1)`
-/

namespace A375751.P736342881276142152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A151799 (A020695 n + 1).toNat

end

end A375751.P736342881276142152

/-! ## A375751.P14429193417777331169

`A020695(n)-A151799(A018910(n)-1)`
-/

namespace A375751.P14429193417777331169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A151799 (A018910 n - 1).toNat

end

end A375751.P14429193417777331169

/-!
# A375752: a(n) is the difference between T=n*(n+1)/2 and the largest prime not exceeding T.

The programs for A375752, there is no canonical definition to state claims against.
-/

/-! ## A375752.P17714161242326919861

`A000217(n+2)-A065384(n+2)`
-/

namespace A375752.P17714161242326919861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2) - A065384 (n + 2)

end

end A375752.P17714161242326919861

/-! ## A375752.P10148392858327659041

`1+∑[2+n]-A065384(n+2)`
-/

namespace A375752.P10148392858327659041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A065384 (n + 2))

end

end A375752.P10148392858327659041

/-! ## A375752.P6182018685636756322

`A249742(A006093(n+2))-A065384(n+2)`
-/

namespace A375752.P6182018685636756322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249742 (A006093 (n + 2)).toNat - A065384 (n + 2)

end

end A375752.P6182018685636756322

/-! ## A375752.P10768040944588820735

`A175851(∑[2+n]+1)-1`
-/

namespace A375752.P10768040944588820735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1

end

end A375752.P10768040944588820735

/-! ## A375752.P17941129154305793996

`A057427(n)*A175851(∑[n+2])`
-/

namespace A375752.P17941129154305793996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A175851 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A375752.P17941129154305793996

/-! ## A375752.P12592728662224115538

`A175851(∑[n+2])%A301674(n)`
-/

namespace A375752.P12592728662224115538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175851 (∑ j ∈ Finset.range (n + 1), f1 j)) (A301674 n)

end

end A375752.P12592728662224115538

/-! ## A375752.P324591394840715863

`A064722(C(n+3, 2))`
-/

namespace A375752.P324591394840715863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064722 (Nat.choose (n + 3) 2)

end

end A375752.P324591394840715863

/-! ## A375752.P7095459594322746740

`A049711(A000217(n+2))-A000007(n)`
-/

namespace A375752.P7095459594322746740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049711 (A000217 (n + 2)).toNat - A000007 n

end

end A375752.P7095459594322746740

/-!
# A375755: Lexicographically earliest sequence of distinct positive integers such that two consecutive terms have different initial digits.

The programs for A375755, there is no canonical definition to state claims against.
-/

/-! ## A375755.P9789328800824166745

`fo[A375756(n+1)-1]+1`
-/

namespace A375755.P9789328800824166745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375756 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375755.P9789328800824166745

/-!
# A375756: Inverse permutation to A375755.

The programs for A375756, there is no canonical definition to state claims against.
-/

/-! ## A375756.P6713959960595146914

`fo[A375755(n+1)-1]+1`
-/

namespace A375756.P6713959960595146914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375755 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375756.P6713959960595146914

/-!
# A375758: Lexicographically earliest sequence of distinct positive integers such that for any n > 0, the initial digit of n divides a(n).

The programs for A375758, there is no canonical definition to state claims against.
-/

/-! ## A375758.P2279781459575240148

`fo[A375759(n+1)-1]+1`
-/

namespace A375758.P2279781459575240148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375759 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375758.P2279781459575240148

/-! ## A375758.P2064349942474967197

`lt[gcd(1+n, ∑[n]), 20]+1`
-/

namespace A375758.P2064349942474967197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (1 + n) (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n + 1

end

end A375758.P2064349942474967197

/-! ## A375758.P6970556082296095383

`lt[n/(n%2+1), 19]+1`
-/

namespace A375758.P6970556082296095383
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A375758.P6970556082296095383

/-! ## A375758.P15423256452588606437

`lt[-6, a(n-2)-1]` with `a(0)=-11, a(1)=4, a(2)=13`
-/

namespace A375758.P15423256452588606437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -6

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-11, 4, 13] fun n f2 =>
  f2 (n - 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A375758.P15423256452588606437

/-! ## A375758.P12368239626238627182

`lt[A302604(n+1), 9]+1`
-/

namespace A375758.P12368239626238627182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302604 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A375758.P12368239626238627182

/-!
# A375759: Inverse permutation to A375758.

The programs for A375759, there is no canonical definition to state claims against.
-/

/-! ## A375759.P14770231677508123762

`fo[A375758(n+1)-1]+1`
-/

namespace A375759.P14770231677508123762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375758 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375759.P14770231677508123762

/-!
# A375760: Array read by rows: T(n,k) is the first prime with exactly n occurrences of decimal digit k.

The programs for A375760, there is no canonical definition to state claims against.
-/

/-! ## A375760.P10742789131160022546

`A020639(∑[A079121(n)+1])`
-/

namespace A375760.P10742789131160022546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079121 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A375760.P10742789131160022546

/-! ## A375760.P10872392577979546950

`A127708(A344598(n+1)+1)+2`
-/

namespace A375760.P10872392577979546950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127708 (A344598 (n + 1) + 1).toNat + 2

end

end A375760.P10872392577979546950

/-! ## A375760.P15995916105426949139

`A128773(A327564(2*n+5))+1`
-/

namespace A375760.P15995916105426949139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128773 (A327564 (2 * n + 5)).toNat + 1

end

end A375760.P15995916105426949139

/-! ## A375760.P10707379094124753308

`A058959(n^A046660(2*n+5))`
-/

namespace A375760.P10707379094124753308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058959 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A046660 (2 * n + 5) : ℤ))).toNat

end

end A375760.P10707379094124753308

/-! ## A375760.P17052731311048623989

`A074399(n^val(A077385(n+1), 2))`
-/

namespace A375760.P17052731311048623989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074399 (n ^ SequenceMachineLib.valuation (A077385 (n + 1)).toNat 2)

end

end A375760.P17052731311048623989

/-!
# A375761: Infinite triangle T(n, k), n > 0, k = 1..n, read and filled in the greedy way by rows with distinct positive integers such that for any n > 1, k = 2..n, T(n, k) = T(n-1, k-1) * T(n, k-1).

The programs for A375761, there is no canonical definition to state claims against.
-/

/-! ## A375761.P8115097668131620555

`A064319(comp[∑[n]]^A055642(n))`
-/

namespace A375761.P8115097668131620555
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064319 (SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) ^ (A055642 n : ℤ))).toNat

end

end A375761.P8115097668131620555

/-!
# A375764: a(n) is the sum of distinct sums of all subsets with two or more elements of {1, 2, ..., n}.

The programs for A375764, the canonical program `A375764.P8193599775084148134` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375764 has offset 0).

The definition of A375764 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375764.P8193599775084148134

`ogf((3x^2+3x^3-8x^4+7x^5-2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A375764

/-- `ogf((3x^2+3x^3-8x^4+7x^5-2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8193599775084148134.Spec : Prop :=
  ∀ n, P8193599775084148134.a n = A375764 n

theorem P8193599775084148134.correct : P8193599775084148134.Spec := by
  intro n
  simp only [A375764]

end A375764

/-! ## A375764.P2502290423317848105

`a(n-1)+(n^3+n)/2` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A375764.P2502290423317848105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 3] fun n a =>
  a (n - 1) + (n ^ 3 + n : ℚ) / 2

end

end A375764.P2502290423317848105

namespace A375764

/-- `a(n-1)+(n^3+n)/2` -/
def P2502290423317848105.Spec : Prop :=
  ∀ n, P2502290423317848105.a n = (A375764 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2502290423317848105.correct : P2502290423317848105.Spec := by
  sequence_tactic Tactics.generating_function [A375764] [A375764.P2502290423317848105.a, A375764.P8193599775084148134.a] [] {numerator := [0, 0, 3, 3, -8, 7, -2], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", seeds := 3, shifts := [1], features := []}

end A375764

/-! ## A375764.P1948126829962016897

`(n-1)*∑[n]+a(n-1)+n` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A375764.P1948126829962016897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3] fun n a =>
  ((n : ℤ) - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (a (n - 1) + (n : ℤ))

end

end A375764.P1948126829962016897

namespace A375764

/-- `(n-1)*∑[n]+a(n-1)+n` -/
def P1948126829962016897.Spec : Prop :=
  ∀ n, P1948126829962016897.a n = A375764 n

/-- Found by the tactic `generating_function`. -/
theorem P1948126829962016897.correct : P1948126829962016897.Spec := by
  sequence_tactic Tactics.generating_function [A375764] [A375764.P1948126829962016897.f1, A375764.P1948126829962016897.a, A375764.P8193599775084148134.a] [] {numerator := [0, 0, 3, 3, -8, 7, -2], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", seeds := 3, shifts := [1], features := ["sum"]}

end A375764

/-! ## A375764.P16128991355689325878

`A006003(n)+a(n-1)` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A375764.P16128991355689325878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3] fun n a =>
  A006003 n + a (n - 1)

end

end A375764.P16128991355689325878

namespace A375764

/-- `A006003(n)+a(n-1)` -/
def P16128991355689325878.Spec : Prop :=
  ∀ n, P16128991355689325878.a n = A375764 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16128991355689325878.correct : P16128991355689325878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375764] [A375764.P16128991355689325878.a, A375764.P8193599775084148134.a] [A006003, A006003.P11212673743670392388.a]

end A375764

/-! ## A375764.P12757479380124309844

`A152041(n)%(C(n+1, 2)²+1)`
-/

namespace A375764.P12757479380124309844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152041 n) (Nat.choose (n + 1) 2 ^ 2 + 1 : ℤ)

end

end A375764.P12757479380124309844

namespace A375764

/-- `A152041(n)%(C(n+1, 2)²+1)` -/
def P12757479380124309844.Spec : Prop :=
  ∀ n, P12757479380124309844.a n = A375764 n

end A375764

/-! ## A375764.P93112573069146352

`A152041(n)%A154323(n)`
-/

namespace A375764.P93112573069146352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152041 n) (A154323 n)

end

end A375764.P93112573069146352

namespace A375764

/-- `A152041(n)%A154323(n)` -/
def P93112573069146352.Spec : Prop :=
  ∀ n, P93112573069146352.a n = A375764 n

end A375764

/-! ## A375764.P4952722621853315150

`A002817(n)-A211010(A004273(n))`
-/

namespace A375764.P4952722621853315150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002817 n - A211010 (A004273 n).toNat

end

end A375764.P4952722621853315150

namespace A375764

/-- `A002817(n)-A211010(A004273(n))` -/
def P4952722621853315150.Spec : Prop :=
  ∀ n, P4952722621853315150.a n = A375764 n

end A375764

/-! ## A375764.P13853234520230643311

`A000217(A000217(n))-3%A007931(n+1)`
-/

namespace A375764.P13853234520230643311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000217 n).toNat - Int.tmod 3 (A007931 (n + 1))

end

end A375764.P13853234520230643311

namespace A375764

/-- `A000217(A000217(n))-3%A007931(n+1)` -/
def P13853234520230643311.Spec : Prop :=
  ∀ n, P13853234520230643311.a n = A375764 n

end A375764

/-! ## A375764.P9589417779626051186

`A000096(abs(1-(char[1]+∑[n])))-2`
-/

namespace A375764.P9589417779626051186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 |1 - (((if ∃ j, f1 j = n then 1 else 0) + ∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)|.toNat - 2

end

end A375764.P9589417779626051186

namespace A375764

/-- `A000096(abs(1-(char[1]+∑[n])))-2` -/
def P9589417779626051186.Spec : Prop :=
  ∀ n, P9589417779626051186.a n = A375764 n

end A375764

/-! ## A375764.P4345225686981827414

`A055998(A289207(∑[n]))`
-/

namespace A375764.P4345225686981827414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 (A289207 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A375764.P4345225686981827414

namespace A375764

/-- `A055998(A289207(∑[n]))` -/
def P4345225686981827414.Spec : Prop :=
  ∀ n, P4345225686981827414.a n = A375764 n

end A375764

/-! ## A375764.P1176044650588049243

`A034856(A212342(n))-1`
-/

namespace A375764.P1176044650588049243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034856 (A212342 n).toNat - 1

end

end A375764.P1176044650588049243

namespace A375764

/-- `A034856(A212342(n))-1` -/
def P1176044650588049243.Spec : Prop :=
  ∀ n, P1176044650588049243.a n = A375764 n

end A375764

/-! ## A375764.P1341464200880004743

`A000124(A000217(n))-A151798(n)`
-/

namespace A375764.P1341464200880004743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A000217 n).toNat - A151798 n

end

end A375764.P1341464200880004743

namespace A375764

/-- `A000124(A000217(n))-A151798(n)` -/
def P1341464200880004743.Spec : Prop :=
  ∀ n, P1341464200880004743.a n = A375764 n

end A375764

/-!
# A375766: The maximum exponent in the prime factorization of the numbers whose exponents in their prime factorization are all Fibonacci numbers.

The programs for A375766, the canonical program `A375766.P13293560451162268866` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375766 has offset 1).

The definition of A375766 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A115063, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A375766.P13293560451162268866

`A051903(A115063(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A375766

/-- `A051903(A115063(n+1))` -/
def P13293560451162268866.Spec : Prop :=
  ∀ n, P13293560451162268866.a n = A375766 (n + 1)

theorem P13293560451162268866.correct : P13293560451162268866.Spec := by
  intro n
  simp only [A375766, Nat.add_sub_cancel]

end A375766

/-! ## A375766.P17677683661891245749

`A000045(A375767(n+1))`
-/

namespace A375766.P17677683661891245749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A375767 (n + 1)).toNat

end

end A375766.P17677683661891245749

namespace A375766

/-- `A000045(A375767(n+1))` -/
def P17677683661891245749.Spec : Prop :=
  ∀ n, P17677683661891245749.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P4092527425334162065

`A325515(gcd(A002182(n+1), A375769(n+1)))`
-/

namespace A375766.P4092527425334162065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325515 (Int.gcd (A002182 (n + 1)) (A375769 (n + 1)))

end

end A375766.P4092527425334162065

namespace A375766

/-- `A325515(gcd(A002182(n+1), A375769(n+1)))` -/
def P4092527425334162065.Spec : Prop :=
  ∀ n, P4092527425334162065.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P8012989993909531892

`A375768(n+1)%A001875(n)`
-/

namespace A375766.P8012989993909531892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375768 (n + 1)) (A001875 n)

end

end A375766.P8012989993909531892

namespace A375766

/-- `A375768(n+1)%A001875(n)` -/
def P8012989993909531892.Spec : Prop :=
  ∀ n, P8012989993909531892.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P8257123253933508424

`and(A198275(n), A375768(n+1))`
-/

namespace A375766.P8257123253933508424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198275 n) (A375768 (n + 1))

end

end A375766.P8257123253933508424

namespace A375766

/-- `and(A198275(n), A375768(n+1))` -/
def P8257123253933508424.Spec : Prop :=
  ∀ n, P8257123253933508424.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P8170554732489582051

`and(A171389(n), A375768(n+1))`
-/

namespace A375766.P8170554732489582051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171389 n) (A375768 (n + 1))

end

end A375766.P8170554732489582051

namespace A375766

/-- `and(A171389(n), A375768(n+1))` -/
def P8170554732489582051.Spec : Prop :=
  ∀ n, P8170554732489582051.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P8752963164727713826

`and(A198276(n), A375768(n+1))`
-/

namespace A375766.P8752963164727713826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198276 n) (A375768 (n + 1))

end

end A375766.P8752963164727713826

namespace A375766

/-- `and(A198276(n), A375768(n+1))` -/
def P8752963164727713826.Spec : Prop :=
  ∀ n, P8752963164727713826.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P4254020344251927092

`and(A291557(n), A375768(n+1))`
-/

namespace A375766.P4254020344251927092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A291557 n) (A375768 (n + 1))

end

end A375766.P4254020344251927092

namespace A375766

/-- `and(A291557(n), A375768(n+1))` -/
def P4254020344251927092.Spec : Prop :=
  ∀ n, P4254020344251927092.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P10003796121484754210

`and(A171390(n+1), A375768(n+1))`
-/

namespace A375766.P10003796121484754210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171390 (n + 1)) (A375768 (n + 1))

end

end A375766.P10003796121484754210

namespace A375766

/-- `and(A171390(n+1), A375768(n+1))` -/
def P10003796121484754210.Spec : Prop :=
  ∀ n, P10003796121484754210.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P16031927448507893039

`A375768(n+1)%A001792(n)`
-/

namespace A375766.P16031927448507893039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375768 (n + 1)) (A001792 n)

end

end A375766.P16031927448507893039

namespace A375766

/-- `A375768(n+1)%A001792(n)` -/
def P16031927448507893039.Spec : Prop :=
  ∀ n, P16031927448507893039.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P452206487110612630

`and(A127581(n), A375768(n+1))`
-/

namespace A375766.P452206487110612630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127581 n) (A375768 (n + 1))

end

end A375766.P452206487110612630

namespace A375766

/-- `and(A127581(n), A375768(n+1))` -/
def P452206487110612630.Spec : Prop :=
  ∀ n, P452206487110612630.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P3745233383989717549

`and(A127582(n), A375768(n+1))`
-/

namespace A375766.P3745233383989717549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127582 n) (A375768 (n + 1))

end

end A375766.P3745233383989717549

namespace A375766

/-- `and(A127582(n), A375768(n+1))` -/
def P3745233383989717549.Spec : Prop :=
  ∀ n, P3745233383989717549.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P8369822314512666225

`and(A178965(n), A375768(n+1))`
-/

namespace A375766.P8369822314512666225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A178965 n) (A375768 (n + 1))

end

end A375766.P8369822314512666225

namespace A375766

/-- `and(A178965(n), A375768(n+1))` -/
def P8369822314512666225.Spec : Prop :=
  ∀ n, P8369822314512666225.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P14106100024695390408

`and(A201914(n), A375768(n+1))`
-/

namespace A375766.P14106100024695390408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A201914 n) (A375768 (n + 1))

end

end A375766.P14106100024695390408

namespace A375766

/-- `and(A201914(n), A375768(n+1))` -/
def P14106100024695390408.Spec : Prop :=
  ∀ n, P14106100024695390408.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P7628909443891269851

`and(A087323(n), A375768(n+1))`
-/

namespace A375766.P7628909443891269851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087323 n) (A375768 (n + 1))

end

end A375766.P7628909443891269851

namespace A375766

/-- `and(A087323(n), A375768(n+1))` -/
def P7628909443891269851.Spec : Prop :=
  ∀ n, P7628909443891269851.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P10164380221737800582

`and(A304615(n), A375768(n+1))`
-/

namespace A375766.P10164380221737800582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A304615 n) (A375768 (n + 1))

end

end A375766.P10164380221737800582

namespace A375766

/-- `and(A304615(n), A375768(n+1))` -/
def P10164380221737800582.Spec : Prop :=
  ∀ n, P10164380221737800582.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P6204561781567221789

`and(A074494(n+1), A375768(n+1))`
-/

namespace A375766.P6204561781567221789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A074494 (n + 1)) (A375768 (n + 1))

end

end A375766.P6204561781567221789

namespace A375766

/-- `and(A074494(n+1), A375768(n+1))` -/
def P6204561781567221789.Spec : Prop :=
  ∀ n, P6204561781567221789.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P6461586338109283323

`and(A099035(n+1), A375768(n+1))`
-/

namespace A375766.P6461586338109283323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099035 (n + 1)) (A375768 (n + 1))

end

end A375766.P6461586338109283323

namespace A375766

/-- `and(A099035(n+1), A375768(n+1))` -/
def P6461586338109283323.Spec : Prop :=
  ∀ n, P6461586338109283323.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P3892824737931633700

`and(A304516(n+1), A375768(n+1))`
-/

namespace A375766.P3892824737931633700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A304516 (n + 1)) (A375768 (n + 1))

end

end A375766.P3892824737931633700

namespace A375766

/-- `and(A304516(n+1), A375768(n+1))` -/
def P3892824737931633700.Spec : Prop :=
  ∀ n, P3892824737931633700.a n = A375766 (n + 1)

end A375766

/-! ## A375766.P4070556408667844832

`and(A278131(n), A375768(n+1))`
-/

namespace A375766.P4070556408667844832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A278131 n) (A375768 (n + 1))

end

end A375766.P4070556408667844832

namespace A375766

/-- `and(A278131(n), A375768(n+1))` -/
def P4070556408667844832.Spec : Prop :=
  ∀ n, P4070556408667844832.a n = A375766 (n + 1)

end A375766

/-!
# A375767: The indices of the terms of A375766 in the Fibonacci sequence.

The programs for A375767, the canonical program `A375767.P11029837342179991351` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375767 has offset 1).

The definition of A375767 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A130233, A375766, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A375767.P11029837342179991351

`A130233(A375766(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A375767

/-- `A130233(A375766(n+1))` -/
def P11029837342179991351.Spec : Prop :=
  ∀ n, P11029837342179991351.a n = A375767 (n + 1)

theorem P11029837342179991351.correct : P11029837342179991351.Spec := by
  intro n
  simp only [A375767, Nat.add_sub_cancel]

end A375767

/-! ## A375767.P7443741617102450875

`A375429(A115063(1+n))`
-/

namespace A375767.P7443741617102450875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375429 (A115063 (1 + n)).toNat

end

end A375767.P7443741617102450875

namespace A375767

/-- `A375429(A115063(1+n))` -/
def P7443741617102450875.Spec : Prop :=
  ∀ n, P7443741617102450875.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P16051063941822938619

`and(A166118(n+1), A375769(n+1))`
-/

namespace A375767.P16051063941822938619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A166118 (n + 1)) (A375769 (n + 1))

end

end A375767.P16051063941822938619

namespace A375767

/-- `and(A166118(n+1), A375769(n+1))` -/
def P16051063941822938619.Spec : Prop :=
  ∀ n, P16051063941822938619.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P4207924404771150325

`and(A196655(n), A375769(n+1))`
-/

namespace A375767.P4207924404771150325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A196655 n) (A375769 (n + 1))

end

end A375767.P4207924404771150325

namespace A375767

/-- `and(A196655(n), A375769(n+1))` -/
def P4207924404771150325.Spec : Prop :=
  ∀ n, P4207924404771150325.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P6164963056666132380

`and(A248877(n+1), A375769(n+1))`
-/

namespace A375767.P6164963056666132380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A248877 (n + 1)) (A375769 (n + 1))

end

end A375767.P6164963056666132380

namespace A375767

/-- `and(A248877(n+1), A375769(n+1))` -/
def P6164963056666132380.Spec : Prop :=
  ∀ n, P6164963056666132380.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P7240080712414697905

`and(A026917(n), A375769(n+1))`
-/

namespace A375767.P7240080712414697905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026917 n) (A375769 (n + 1))

end

end A375767.P7240080712414697905

namespace A375767

/-- `and(A026917(n), A375769(n+1))` -/
def P7240080712414697905.Spec : Prop :=
  ∀ n, P7240080712414697905.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P12042471798424741371

`and(A118883(n+1), A375769(n+1))`
-/

namespace A375767.P12042471798424741371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A118883 (n + 1)) (A375769 (n + 1))

end

end A375767.P12042471798424741371

namespace A375767

/-- `and(A118883(n+1), A375769(n+1))` -/
def P12042471798424741371.Spec : Prop :=
  ∀ n, P12042471798424741371.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P9880698339199711184

`and(A375769(n+1), A378139(n+1))`
-/

namespace A375767.P9880698339199711184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A375769 (n + 1)) (A378139 (n + 1))

end

end A375767.P9880698339199711184

namespace A375767

/-- `and(A375769(n+1), A378139(n+1))` -/
def P9880698339199711184.Spec : Prop :=
  ∀ n, P9880698339199711184.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P3157826090090762046

`and(A087522(n), A375769(n+1))`
-/

namespace A375767.P3157826090090762046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087522 n) (A375769 (n + 1))

end

end A375767.P3157826090090762046

namespace A375767

/-- `and(A087522(n), A375769(n+1))` -/
def P3157826090090762046.Spec : Prop :=
  ∀ n, P3157826090090762046.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P17336173080731931092

`and(A127581(n), A375769(n+1))`
-/

namespace A375767.P17336173080731931092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127581 n) (A375769 (n + 1))

end

end A375767.P17336173080731931092

namespace A375767

/-- `and(A127581(n), A375769(n+1))` -/
def P17336173080731931092.Spec : Prop :=
  ∀ n, P17336173080731931092.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P17489694224100671361

`and(A127582(n), A375769(n+1))`
-/

namespace A375767.P17489694224100671361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127582 n) (A375769 (n + 1))

end

end A375767.P17489694224100671361

namespace A375767

/-- `and(A127582(n), A375769(n+1))` -/
def P17489694224100671361.Spec : Prop :=
  ∀ n, P17489694224100671361.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P4371365245157345329

`and(A375155(n+1), A375769(n+1))`
-/

namespace A375767.P4371365245157345329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A375155 (n + 1)) (A375769 (n + 1))

end

end A375767.P4371365245157345329

namespace A375767

/-- `and(A375155(n+1), A375769(n+1))` -/
def P4371365245157345329.Spec : Prop :=
  ∀ n, P4371365245157345329.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P2132114541328894874

`and(A087323(n), A375769(n+1))`
-/

namespace A375767.P2132114541328894874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087323 n) (A375769 (n + 1))

end

end A375767.P2132114541328894874

namespace A375767

/-- `and(A087323(n), A375769(n+1))` -/
def P2132114541328894874.Spec : Prop :=
  ∀ n, P2132114541328894874.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P7364180083039415868

`and(A304516(n+1), A375769(n+1))`
-/

namespace A375767.P7364180083039415868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A304516 (n + 1)) (A375769 (n + 1))

end

end A375767.P7364180083039415868

namespace A375767

/-- `and(A304516(n+1), A375769(n+1))` -/
def P7364180083039415868.Spec : Prop :=
  ∀ n, P7364180083039415868.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P2447872772095384695

`and(A334771(n+1), A375769(n+1))`
-/

namespace A375767.P2447872772095384695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A334771 (n + 1)) (A375769 (n + 1))

end

end A375767.P2447872772095384695

namespace A375767

/-- `and(A334771(n+1), A375769(n+1))` -/
def P2447872772095384695.Spec : Prop :=
  ∀ n, P2447872772095384695.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P8775376319338632729

`and(A048500(n), A375769(n+1))`
-/

namespace A375767.P8775376319338632729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048500 n) (A375769 (n + 1))

end

end A375767.P8775376319338632729

namespace A375767

/-- `and(A048500(n), A375769(n+1))` -/
def P8775376319338632729.Spec : Prop :=
  ∀ n, P8775376319338632729.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P8849915528424024525

`and(A003261(n+1), A375769(n+1))`
-/

namespace A375767.P8849915528424024525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003261 (n + 1)) (A375769 (n + 1))

end

end A375767.P8849915528424024525

namespace A375767

/-- `and(A003261(n+1), A375769(n+1))` -/
def P8849915528424024525.Spec : Prop :=
  ∀ n, P8849915528424024525.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P8622486245748758390

`and(A163383(n+1), A375769(n+1))`
-/

namespace A375767.P8622486245748758390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A163383 (n + 1)) (A375769 (n + 1))

end

end A375767.P8622486245748758390

namespace A375767

/-- `and(A163383(n+1), A375769(n+1))` -/
def P8622486245748758390.Spec : Prop :=
  ∀ n, P8622486245748758390.a n = A375767 (n + 1)

end A375767

/-! ## A375767.P18272202413459126205

`and(A193226(n+2), A375769(n+1))`
-/

namespace A375767.P18272202413459126205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A193226 (n + 2)) (A375769 (n + 1))

end

end A375767.P18272202413459126205

namespace A375767

/-- `and(A193226(n+2), A375769(n+1))` -/
def P18272202413459126205.Spec : Prop :=
  ∀ n, P18272202413459126205.a n = A375767 (n + 1)

end A375767

/-!
# A375768: The maximum exponent in the prime factorization of the numbers whose maximum exponent in their prime factorization is a Fibonacci number.

The programs for A375768, the canonical program `A375768.P10640290788176258715` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375768 has offset 1).

The definition of A375768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375768.P12807057091517236619

`A051903(A369939(n+1))`
-/

namespace A375768.P12807057091517236619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A369939 (n + 1)).toNat

end

end A375768.P12807057091517236619

namespace A375768

/-- `A051903(A369939(n+1))` -/
def P12807057091517236619.Spec : Prop :=
  ∀ n, P12807057091517236619.a n = A375768 (n + 1)

end A375768

/-! ## A375768.P10640290788176258715

`filter[A051903(n+1), A010056(#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A375768

/-- `filter[A051903(n+1), A010056(#)]` -/
def P10640290788176258715.Spec : Prop :=
  ∀ n, P10640290788176258715.a n = A375768 (n + 1)

theorem P10640290788176258715.correct : P10640290788176258715.Spec := by
  intro n
  simp only [A375768, Nat.add_sub_cancel]

end A375768

/-!
# A375769: The indices of the terms of A375768 in the Fibonacci sequence.

The programs for A375769, the canonical program `A375769.P9275196494981059329` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375769 has offset 1).

The definition of A375769 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375769.P9275196494981059329

`A130233(A375768(1+n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375769

/-- `A130233(A375768(1+n))` -/
def P9275196494981059329.Spec : Prop :=
  ∀ n, P9275196494981059329.a n = A375769 (n + 1)

theorem P9275196494981059329.correct : P9275196494981059329.Spec := by
  intro n
  simp only [A375769, Nat.add_sub_cancel]

end A375769

/-! ## A375769.P8231360722891984141

`A375429(A369939(n+1))`
-/

namespace A375769.P8231360722891984141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375429 (A369939 (n + 1)).toNat

end

end A375769.P8231360722891984141

namespace A375769

/-- `A375429(A369939(n+1))` -/
def P8231360722891984141.Spec : Prop :=
  ∀ n, P8231360722891984141.a n = A375769 (n + 1)

end A375769

/-!
# A375770: In an n X n grid draw straight walls between cells, starting at a border, such that the resulting figure is connected and has only one-cell wide paths; a(n) is the number of solutions distinct under reflections and rotations.

The programs for A375770, there is no canonical definition to state claims against.
-/

/-! ## A375770.P4312489556316797820

`A192724(n+1)+A009006(n)²!`
-/

namespace A375770.P4312489556316797820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192724 (n + 1) + (Nat.factorial (A009006 n ^ 2).toNat : ℤ)

end

end A375770.P4312489556316797820

/-!
# A375773: Expansion of e.g.f. exp((exp(x) - 1)^5).

The programs for A375773, there is no canonical definition to state claims against.
-/

/-! ## A375773.P1004648419359905203

`A357869(A055999(n+3))`
-/

namespace A375773.P1004648419359905203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357869 (A055999 (n + 3)).toNat

end

end A375773.P1004648419359905203

/-!
# A375775: For n >= 1, a(n) is the largest k >= 1 such that A001359(n) + i*(i + 1) is prime for all i from 1 to k.

The programs for A375775, there is no canonical definition to state claims against.
-/

/-! ## A375775.P18147699556894040559

`A371896(1+n)-1`
-/

namespace A375775.P18147699556894040559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371896 (1 + n) - 1

end

end A375775.P18147699556894040559

/-! ## A375775.P15061704021754615937

`A002837(A371896(n+1))`
-/

namespace A375775.P15061704021754615937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A371896 (n + 1)).toNat

end

end A375775.P15061704021754615937

/-! ## A375775.P9971434287506091360

`A166931(n+1)%A371896(n+1)`
-/

namespace A375775.P9971434287506091360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166931 (n + 1)) (A371896 (n + 1))

end

end A375775.P9971434287506091360

/-! ## A375775.P17057683590372090887

`A127228(n+4)%A371896(n+1)`
-/

namespace A375775.P17057683590372090887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127228 (n + 4)) (A371896 (n + 1))

end

end A375775.P17057683590372090887

/-! ## A375775.P9060616226208254751

`A127229(n+5)%A371896(n+1)`
-/

namespace A375775.P9060616226208254751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A371896 (n + 1))

end

end A375775.P9060616226208254751

/-! ## A375775.P8948072421871715425

`A208936(A029707(n+1))-1`
-/

namespace A375775.P8948072421871715425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208936 (A029707 (n + 1)).toNat - 1

end

end A375775.P8948072421871715425

/-! ## A375775.P3360350996701567300

`A208645(A001359(n+1))-1`
-/

namespace A375775.P3360350996701567300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (A001359 (n + 1)).toNat - 1

end

end A375775.P3360350996701567300

/-! ## A375775.P8878976446361575747

`A208645(A124588(n+2))-1`
-/

namespace A375775.P8878976446361575747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (A124588 (n + 2)).toNat - 1

end

end A375775.P8878976446361575747

/-! ## A375775.P15237433881760477360

`A208645(A181747(n+2))-1`
-/

namespace A375775.P15237433881760477360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (A181747 (n + 2)).toNat - 1

end

end A375775.P15237433881760477360

/-! ## A375775.P5846760820630826697

`A056561(A208645(A001359(n+1)))`
-/

namespace A375775.P5846760820630826697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (A208645 (A001359 (n + 1)).toNat).toNat

end

end A375775.P5846760820630826697

/-!
# A375776: Bitwise conflict-free sequence: Each number n is placed into the first set k that contains no element x where n AND x > 0: a(n) = k.

The programs for A375776, there is no canonical definition to state claims against.
-/

/-! ## A375776.P13091694687960990078

`A279125(n+1)+1`
-/

namespace A375776.P13091694687960990078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279125 (n + 1) + 1

end

end A375776.P13091694687960990078

/-! ## A375776.P17494010653995887873

`A083537(A015908(n+1))+1`
-/

namespace A375776.P17494010653995887873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083537 (A015908 (n + 1)).toNat + 1

end

end A375776.P17494010653995887873

/-! ## A375776.P7234385913901149379

`A227277(((n+1)/2^val(n+1, 2))^A355855(2*n+3))`
-/

namespace A375776.P7234385913901149379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227277 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)) ^ (A355855 (2 * n + 3) : ℤ))).toNat

end

end A375776.P7234385913901149379

/-! ## A375776.P8981915950526733445

`A334112(n+1)+A214247(A185251(n))`
-/

namespace A375776.P8981915950526733445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334112 (n + 1) + A214247 (A185251 n).toNat

end

end A375776.P8981915950526733445

/-! ## A375776.P5185187438967575809

`A363127(A319564(3*n))+A003963(n+1)`
-/

namespace A375776.P5185187438967575809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363127 (A319564 (3 * n)).toNat + A003963 (n + 1)

end

end A375776.P5185187438967575809

/-!
# A375777: Numbers k such that k - rad(k) - 1 is prime, where rad(k) is A007947(k).

The programs for A375777, there is no canonical definition to state claims against.
-/

/-! ## A375777.P14168263793370202727

`A013929(lt[A372176(n), A389710(3*n+1)]+1)`
-/

namespace A375777.P14168263793370202727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372176 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389710 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A375777.P14168263793370202727

/-!
# A375778: Number of multiset permutations of {{1}^n, {2}^n, ..., {n}^n} with no fixed points.

The programs for A375778, there is no canonical definition to state claims against.
-/

/-! ## A375778.P8296745234895317379

`A372307(∑[4*n])`
-/

namespace A375778.P8296745234895317379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372307 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A375778.P8296745234895317379

/-!
# A375779: Noll index series of Zernike polynomials converted to ANSI index.

The programs for A375779, the canonical program `A375779.P16239665562094852958` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375779 has offset 1).

The definition of A375779 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375779.P16239665562094852958

`fo[A176988(n)-1]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375779

/-- `fo[A176988(n)-1]` -/
def P16239665562094852958.Spec : Prop :=
  ∀ n, (P16239665562094852958.a n : ℤ) = A375779 (n + 1)

theorem P16239665562094852958.correct : P16239665562094852958.Spec := by
  intro n
  simp only [A375779, Nat.add_sub_cancel]

end A375779

/-!
# A375782: The 2-adic valuation of the result, starting from n, of Collatz steps x -> (3x+1)/2 while odd.

The programs for A375782, the canonical program `A375782.P12848737483940934003` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375782 has offset 1).

The definition of A375782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375782.P8801765608598199363

`val((3/2)^val(n+2, 2)*(n+2)-1, 2)`
-/

namespace A375782.P8801765608598199363
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (((3 : ℚ) / 2) ^ SequenceMachineLib.valuation (n + 2) 2 * (n + 2 : ℚ) - 1)).toNat 2

end

end A375782.P8801765608598199363

namespace A375782

/-- `val((3/2)^val(n+2, 2)*(n+2)-1, 2)` -/
def P8801765608598199363.Spec : Prop :=
  ∀ n, (P8801765608598199363.a n : ℤ) = A375782 (n + 1)

end A375782

/-! ## A375782.P12848737483940934003

`1+A007814(A085062(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A375782

/-- `1+A007814(A085062(n+1))` -/
def P12848737483940934003.Spec : Prop :=
  ∀ n, P12848737483940934003.a n = A375782 (n + 1)

theorem P12848737483940934003.correct : P12848737483940934003.Spec := by
  intro n
  simp only [A375782, Nat.add_sub_cancel]

end A375782

/-! ## A375782.P12050749230804261226

`val(A085062(1+n), 2)+1`
-/

namespace A375782.P12050749230804261226
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A085062 (1 + n)).toNat 2 + 1

end

end A375782.P12050749230804261226

namespace A375782

/-- `val(A085062(1+n), 2)+1` -/
def P12050749230804261226.Spec : Prop :=
  ∀ n, (P12050749230804261226.a n : ℤ) = A375782 (n + 1)

end A375782

/-! ## A375782.P4839101803348260048

`val(A394497(n+2)-1, 2)`
-/

namespace A375782.P4839101803348260048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A394497 (n + 2) - 1).toNat 2

end

end A375782.P4839101803348260048

namespace A375782

/-- `val(A394497(n+2)-1, 2)` -/
def P4839101803348260048.Spec : Prop :=
  ∀ n, (P4839101803348260048.a n : ℤ) = A375782 (n + 1)

end A375782

/-! ## A375782.P18443051651943485811

`A001511(A085062(1+n))`
-/

namespace A375782.P18443051651943485811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A085062 (1 + n)).toNat

end

end A375782.P18443051651943485811

namespace A375782

/-- `A001511(A085062(1+n))` -/
def P18443051651943485811.Spec : Prop :=
  ∀ n, P18443051651943485811.a n = A375782 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18443051651943485811.correct : P18443051651943485811.Spec := by
  sequence_tactic Tactics.unfold_references [A375782] [A375782.P18443051651943485811.a, A375782.P12848737483940934003.a] [A001511, A001511.P17146462531039486101.a, A007814, A007814.P13537437864234730737.a, A085062, A085062.P13663809512350545089.a, A006519, A006519.P10435570611646570274.a, A085060, A085060.P3128455452568235012.a, A085058, A085058.P14130226451424256143.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a] {features := ["zpow"]}

end A375782

/-! ## A375782.P12245999543277885572

`A285097(A394497(n+2))`
-/

namespace A375782.P12245999543277885572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 (A394497 (n + 2)).toNat

end

end A375782.P12245999543277885572

namespace A375782

/-- `A285097(A394497(n+2))` -/
def P12245999543277885572.Spec : Prop :=
  ∀ n, P12245999543277885572.a n = A375782 (n + 1)

end A375782

/-! ## A375782.P14420314150367696286

`A007814(A394497(n+2)-1)`
-/

namespace A375782.P14420314150367696286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A394497 (n + 2) - 1).toNat

end

end A375782.P14420314150367696286

namespace A375782

/-- `A007814(A394497(n+2)-1)` -/
def P14420314150367696286.Spec : Prop :=
  ∀ n, P14420314150367696286.a n = A375782 (n + 1)

end A375782

/-!
# A375784: Array read by rows: T(n,k) is the first number with n prime factors (counted with multiplicity) and n occurrences of decimal digit k.

The programs for A375784, there is no canonical definition to state claims against.
-/

/-! ## A375784.P17307390348580995399

`A062584(n)+A002448(A034472(n))`
-/

namespace A375784.P17307390348580995399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n + A002448 (A034472 n).toNat

end

end A375784.P17307390348580995399

/-! ## A375784.P10707114008681891554

`A349394(A003946(n))+A062584(n)`
-/

namespace A375784.P10707114008681891554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349394 (A003946 n).toNat + A062584 n

end

end A375784.P10707114008681891554

/-! ## A375784.P16187078386327515038

`A062584(n)+A049084(A331320(n))`
-/

namespace A375784.P16187078386327515038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n + A049084 (A331320 n).toNat

end

end A375784.P16187078386327515038

/-! ## A375784.P13596953566682604586

`A062584(n)+A054973(A072673(n+1))`
-/

namespace A375784.P13596953566682604586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n + A054973 (A072673 (n + 1)).toNat

end

end A375784.P13596953566682604586

/-! ## A375784.P9059968468920488698

`A130210(A391505(n+1))+A062584(n)`
-/

namespace A375784.P9059968468920488698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130210 (A391505 (n + 1)).toNat + A062584 n

end

end A375784.P9059968468920488698

/-!
# A375785: a(n) is the number of distinct integer-sided cuboids having the same surface as a cube with edge length n.

The programs for A375785, there is no canonical definition to state claims against.
-/

/-! ## A375785.P466741115739208600

`A066955(3*(1+n)²)`
-/

namespace A375785.P466741115739208600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066955 (3 * (1 + n) ^ 2)

end

end A375785.P466741115739208600

/-!
# A375787: a(n) is the number of solutions of n*x*y*z = (x + n)*(y + n)*(z + n), 0 < x <= y <= z.

The programs for A375787, there is no canonical definition to state claims against.
-/

/-! ## A375787.P8714538381092411314

`fo[A374059(n)-1]`
-/

namespace A375787.P8714538381092411314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374059 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A375787.P8714538381092411314

/-!
# A375789: First position index for A197123(n) in the decimal expansion of Pi.

The programs for A375789, there is no canonical definition to state claims against.
-/

/-! ## A375789.P13280054356934054911

`Δ[A056239(∑{d}[A203557(n), #]+n+1)]`
-/

namespace A375789.P13280054356934054911
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203557 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (∑ d ∈ Nat.divisors (f2 n).natAbs, d + n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375789.P13280054356934054911

/-!
# A375790: Numbers k such that (sigma(k) - k)^(sigma(k) - k) == k (mod sigma(k)), where sigma = A000203.

The programs for A375790, there is no canonical definition to state claims against.
-/

/-! ## A375790.P257994658577213247

`∩[A053869(n+1), A375488(n+1)]`
-/

namespace A375790.P257994658577213247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375488 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375790.P257994658577213247

/-!
# A375791: a(n) = A375516(n+1) / A375516(n).

The programs for A375791, there is no canonical definition to state claims against.
-/

/-! ## A375791.P11401383108156189488

`A375516(n+1)/A375516(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A375791.P11401383108156189488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A375516 (n + 1) : ℚ) / (A375516 n : ℚ)

end

end A375791.P11401383108156189488

/-! ## A375791.P16941959408486835304

`ratio[(a(n-1)/(n-a(n-1)%n)+1)*a(n-1)]` with `a(0)=1`
-/

namespace A375791.P16941959408486835304
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (f1 (n - 1) / ((n : ℤ) - Int.tmod (SequenceMachineLib.roundAway (f1 (n - 1))) (n : ℤ) : ℚ) + 1) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) / f1 n

end

end A375791.P16941959408486835304

/-! ## A375791.P13386073441608707739

`ratio[A375516(n)]`
-/

namespace A375791.P13386073441608707739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375516 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A375791.P13386073441608707739

/-! ## A375791.P1696626590908730634

`ratio[A374983(n)+1]`
-/

namespace A375791.P1696626590908730634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374983 n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A375791.P1696626590908730634

/-! ## A375791.P15623551549175762603

`A375517(n+1)/A374663(n+1)+1`
-/

namespace A375791.P15623551549175762603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A375517 (n + 1) : ℚ) / (A374663 (n + 1) : ℚ) + 1

end

end A375791.P15623551549175762603

/-!
# A375792: Numbers k such that 2^k == 2 (mod k-th triangular number) and not 2^k == 2 (mod k-th oblong number).

The programs for A375792, there is no canonical definition to state claims against.
-/

/-! ## A375792.P15691628526619927149

`∩[A007520(n+1), A375793(n+1)]`
-/

namespace A375792.P15691628526619927149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375792.P15691628526619927149

/-! ## A375792.P18311286013820408295

`filter[A375793(n+1), A354028(#)]`
-/

namespace A375792.P18311286013820408295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354028 (f1 j).toNat = 1) n)

end

end A375792.P18311286013820408295

/-!
# A375793: Numbers m such that 2^m == 2 (mod m-th triangular number).

The programs for A375793, there is no canonical definition to state claims against.
-/

/-! ## A375793.P1624158383117148285

`∪[A216822(1+n), A375792(n+1)]`
-/

namespace A375793.P1624158383117148285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216822 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375792 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A375793.P1624158383117148285

/-! ## A375793.P15723616058560823132

`eq[A270096(n+1), A298422(n+1)]`
-/

namespace A375793.P15723616058560823132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298422 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375793.P15723616058560823132

/-! ## A375793.P17557640847840905424

`eq[A276976(n+1), A298422(n+1)]`
-/

namespace A375793.P17557640847840905424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276976 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298422 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375793.P17557640847840905424

/-! ## A375793.P13882268141347611331

`eq[A103314(n), A270096(n+1)]`
-/

namespace A375793.P13882268141347611331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103314 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270096 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375793.P13882268141347611331

/-! ## A375793.P14317673213751432164

`eq[A103314(n), A276976(n+1)]`
-/

namespace A375793.P14317673213751432164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103314 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276976 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A375793.P14317673213751432164

/-!
# A375794: Numbers k such that 2^k == 2 (mod ((k - 1)*k/2)) and not 2^k == 2 (mod ((k - 1)*k)).

The programs for A375794, there is no canonical definition to state claims against.
-/

/-! ## A375794.P17028354254928601141

`eq[2, A116420(n)]+2`
-/

namespace A375794.P17028354254928601141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116420 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A375794.P17028354254928601141

/-! ## A375794.P12292727857551158088

`∩[A165887(n+1), A363750(n+1)]`
-/

namespace A375794.P12292727857551158088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165887 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375794.P12292727857551158088

/-! ## A375794.P6063480434629226366

`∩[A078598(n+1), A371421(n+1)]`
-/

namespace A375794.P6063480434629226366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078598 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375794.P6063480434629226366

/-!
# A375795: Expansion of e.g.f. 1/(1 - (exp(x^2) - 1)/x).

The programs for A375795, there is no canonical definition to state claims against.
-/

/-! ## A375795.P8745525514796302003

`n*A220844(a(n-1))` with `a(0)=1`
-/

namespace A375795.P8745525514796302003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A220844 (a (n - 1)).toNat

end

end A375795.P8745525514796302003

/-! ## A375795.P5822553696233424979

`A128716(A148386(n))`
-/

namespace A375795.P5822553696233424979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128716 (A148386 n).toNat

end

end A375795.P5822553696233424979

/-!
# A375797: Table T(n, k) read by upward antidiagonals. The sequences in each column k is a triangle read by rows (blocks), where each row is a permutation of the numbers of its constituents. Row number n in column k has length n*k = A003991(n,k); see Comments.

The programs for A375797, there is no canonical definition to state claims against.
-/

/-! ## A375797.P5725052217316446244

`A251722(n+1)+A086073(A128066(n+1))`
-/

namespace A375797.P5725052217316446244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251722 (n + 1) + A086073 (A128066 (n + 1)).toNat

end

end A375797.P5725052217316446244

/-! ## A375797.P1048529534768007502

`or(A001878(A026633(n+1)), A004736(n+1))`
-/

namespace A375797.P1048529534768007502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001878 (A026633 (n + 1)).toNat) (A004736 (n + 1))

end

end A375797.P1048529534768007502

/-! ## A375797.P3745527410769515897

`or(A004736(n+1), A290260(A063432(2*n+5)))`
-/

namespace A375797.P3745527410769515897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A004736 (n + 1)) (A290260 (A063432 (2 * n + 5)).toNat)

end

end A375797.P3745527410769515897

/-!
# A375798: Expansion of e.g.f. 1/(1 + (log(1 - x^2))/x).

The programs for A375798, there is no canonical definition to state claims against.
-/

/-! ## A375798.P16578358888810003456

`n*A226164(a(n-1)²)` with `a(0)=1`
-/

namespace A375798.P16578358888810003456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A226164 (a (n - 1) ^ 2).toNat

end

end A375798.P16578358888810003456

/-! ## A375798.P9323096793173224705

`n*A277727(a(n-1)+1)` with `a(0)=1, a(1)=1`
-/

namespace A375798.P9323096793173224705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) * A277727 (a (n - 1) + 1).toNat

end

end A375798.P9323096793173224705

