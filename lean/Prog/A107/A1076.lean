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
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A107600: Column 5 of array illustrated in A089574 and related to A034261.

The programs for A107600, the canonical program `A107600.P8654421294223497024` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107600 has offset 9).

The definition of A107600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107600.P8654421294223497024

`ogf((1+11x-4x^2-7x^3+5x^4-x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A107600

/-- `ogf((1+11x-4x^2-7x^3+5x^4-x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8654421294223497024.Spec : Prop :=
  ∀ n, P8654421294223497024.a n = A107600 (n + 9)

theorem P8654421294223497024.correct : P8654421294223497024.Spec := by
  intro n
  simp only [A107600, Nat.add_sub_cancel]

end A107600

/-! ## A107600.P1471497821940099394

`∑[n*∑[∑[∑[n+3]+1]]+1]`
-/

namespace A107600.P1471497821940099394
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107600.P1471497821940099394

namespace A107600

/-- `∑[n*∑[∑[∑[n+3]+1]]+1]` -/
def P1471497821940099394.Spec : Prop :=
  ∀ n, (P1471497821940099394.a n : ℤ) = A107600 (n + 9)

/-- Found by the tactic `generating_function`. -/
theorem P1471497821940099394.correct : P1471497821940099394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A107600, Nat.add_sub_cancel, A107600.P1471497821940099394.f4, A107600.P1471497821940099394.f3, A107600.P1471497821940099394.f2, A107600.P1471497821940099394.f1, A107600.P1471497821940099394.a, A107600.P8654421294223497024.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A107600

/-!
# A107602: In the natural numbers, swap digits in pairs (even-odd).

The programs for A107602, there is no canonical definition to state claims against.
-/

/-! ## A107602.P2216949738267950087

`gcd(A210709(n)%5, A272215(n+1))`
-/

namespace A107602.P2216949738267950087
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.tmod (A210709 n) 5) (A272215 (n + 1))

end

end A107602.P2216949738267950087

/-! ## A107602.P1024870743215678703

`gcd(A000217(A210709(n)), A272215(n+1))`
-/

namespace A107602.P1024870743215678703
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000217 (A210709 n).toNat) (A272215 (n + 1))

end

end A107602.P1024870743215678703

/-!
# A107604: Irregular triangle read by rows of the positions of 2's in the triangle generated by the morphism 1->12, 2->1.

The programs for A107604, the canonical program `A107604.P9513017067681874761` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107604 has offset 2).

The definition of A107604 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A107604.P11688181083763068915

`filter[A002260(n+1), A114986(#)+1]`
-/

namespace A107604.P11688181083763068915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A114986 (f1 j).toNat + 1 = 1) n)

end

end A107604.P11688181083763068915

namespace A107604

/-- `filter[A002260(n+1), A114986(#)+1]` -/
def P11688181083763068915.Spec : Prop :=
  ∀ n, P11688181083763068915.a n = A107604 (n + 2)

end A107604

/-! ## A107604.P9513017067681874761

`A002260(eq[2, A076662(A002260(n+1))])`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107604

/-- `A002260(eq[2, A076662(A002260(n+1))])` -/
def P9513017067681874761.Spec : Prop :=
  ∀ n, P9513017067681874761.a n = A107604 (n + 2)

theorem P9513017067681874761.correct : P9513017067681874761.Spec := by
  intro n
  simp only [A107604, Nat.add_sub_cancel]

end A107604

/-! ## A107604.P15278579245004437617

`A128227(eq[1, A001468(A128227(n))])`
-/

namespace A107604.P15278579245004437617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (A128227 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A107604.P15278579245004437617

namespace A107604

/-- `A128227(eq[1, A001468(A128227(n))])` -/
def P15278579245004437617.Spec : Prop :=
  ∀ n, P15278579245004437617.a n = A107604 (n + 2)

end A107604

/-! ## A107604.P2471554266577119364

`A002262(eq[1, A001468(A144328(n+1))])`
-/

namespace A107604.P2471554266577119364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (A144328 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A107604.P2471554266577119364

namespace A107604

/-- `A002262(eq[1, A001468(A144328(n+1))])` -/
def P2471554266577119364.Spec : Prop :=
  ∀ n, P2471554266577119364.a n = A107604 (n + 2)

end A107604

/-! ## A107604.P12545536574287104776

`filter[A002260(n+1), A134566(#)]`
-/

namespace A107604.P12545536574287104776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A134566 (f1 j).toNat = 1) n)

end

end A107604.P12545536574287104776

namespace A107604

/-- `filter[A002260(n+1), A134566(#)]` -/
def P12545536574287104776.Spec : Prop :=
  ∀ n, P12545536574287104776.a n = A107604 (n + 2)

end A107604

/-!
# A107605: Numbers n such that prime(n) + n is a perfect power.

The programs for A107605, there is no canonical definition to state claims against.
-/

/-! ## A107605.P6097174061251644991

`lt[1, A052409(A008578(n+1)+n)]`
-/

namespace A107605.P6097174061251644991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A008578 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A107605.P6097174061251644991

/-! ## A107605.P14993636181426962351

`lt[A052410(A008578(n+1)+n), n]`
-/

namespace A107605.P14993636181426962351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A008578 (n + 1) + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A107605.P14993636181426962351

/-! ## A107605.P15638753752116981471

`A060646(A107606(n+1))-1`
-/

namespace A107605.P15638753752116981471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060646 (A107606 (n + 1)).toNat - 1

end

end A107605.P15638753752116981471

/-! ## A107605.P10578725643212525232

`A165634(A107606(n+1)-1)`
-/

namespace A107605.P10578725643212525232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165634 (A107606 (n + 1) - 1).toNat

end

end A107605.P10578725643212525232

/-!
# A107606: Perfect powers which have the form prime(n) + n for some n.

The programs for A107606, there is no canonical definition to state claims against.
-/

/-! ## A107606.P11123276057006972145

`A000040(A107605(n+1))+A107605(n+1)`
-/

namespace A107606.P11123276057006972145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A107605 (n + 1)).toNat + A107605 (n + 1)

end

end A107606.P11123276057006972145

/-! ## A107606.P3787389061173532506

`A014688(A107605(n+1))`
-/

namespace A107606.P3787389061173532506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (A107605 (n + 1)).toNat

end

end A107606.P3787389061173532506

/-! ## A107606.P1449033939535659708

`∩[A001597(n+1), A014688(n+1)]`
-/

namespace A107606.P1449033939535659708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107606.P1449033939535659708

/-! ## A107606.P16930459355342379730

`∩[A014688(n+1), abs(A157985(n+1))]`
-/

namespace A107606.P16930459355342379730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (n + 1)|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107606.P16930459355342379730

/-!
# A107608: Perfect powers which have the form prime(n) - n for some n.

The programs for A107608, there is no canonical definition to state claims against.
-/

/-! ## A107608.P2438669778524249018

`A000040(A107607(n+1))-A107607(n+1)`
-/

namespace A107608.P2438669778524249018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A107607 (n + 1)).toNat - A107607 (n + 1)

end

end A107608.P2438669778524249018

/-! ## A107608.P1208534537528898131

`A014689(A107607(n+1))`
-/

namespace A107608.P1208534537528898131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (A107607 (n + 1)).toNat

end

end A107608.P1208534537528898131

/-! ## A107608.P4256032212222466134

`filter[A014689(n+1), A075802(#)]`
-/

namespace A107608.P4256032212222466134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A107608.P4256032212222466134

/-!
# A107609: a(n) = round(n / pi(n)) = round(n / A000720(n)) where round(x) rounds half to even.

The programs for A107609, there is no canonical definition to state claims against.
-/

/-! ## A107609.P7168219715931269529

`A055642(A329866(n+3)-A231551(n))`
-/

namespace A107609.P7168219715931269529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A329866 (n + 3) - A231551 n).toNat

end

end A107609.P7168219715931269529

/-! ## A107609.P8638301278634928371

`ceil(A242037(n+2)/A299255(n))+1`
-/

namespace A107609.P8638301278634928371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A242037 (n + 2) : ℚ) / (A299255 n : ℚ)⌉ + 1

end

end A107609.P8638301278634928371

/-! ## A107609.P14342855173120981739

`A000031(ceil(A242037(n+2)/A299255(n)))`
-/

namespace A107609.P14342855173120981739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 ⌈(A242037 (n + 2) : ℚ) / (A299255 n : ℚ)⌉.toNat

end

end A107609.P14342855173120981739

/-! ## A107609.P15432340757414513714

`A000040(ceil(A242037(n+2)/A299255(n)))`
-/

namespace A107609.P15432340757414513714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ⌈(A242037 (n + 2) : ℚ) / (A299255 n : ℚ)⌉.toNat

end

end A107609.P15432340757414513714

/-! ## A107609.P10625327292870340063

`A400728(A294621(n))`
-/

namespace A107609.P10625327292870340063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400728 (A294621 n).toNat

end

end A107609.P10625327292870340063

/-!
# A107610: Least number k such that round(k/pi(k)) = n where round(x) rounds half to even.

The programs for A107610, there is no canonical definition to state claims against.
-/

/-! ## A107610.P7142089252056459023

`A249025(∑[A003593(n+1)²])`
-/

namespace A107610.P7142089252056459023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003593 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249025 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A107610.P7142089252056459023

/-!
# A107612: Primes with digital product = 2.

The programs for A107612, there is no canonical definition to state claims against.
-/

/-! ## A107612.P16758092197734033502

`∩[A046703(n+1), A199986(n+1)]`
-/

namespace A107612.P16758092197734033502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107612.P16758092197734033502

/-! ## A107612.P3354583132494040724

`∩[A020450(n+1), A028842(n+1)]`
-/

namespace A107612.P3354583132494040724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107612.P3354583132494040724

/-! ## A107612.P8303428581151013979

`∩[A020450(n+1), A046703(n+1)]`
-/

namespace A107612.P8303428581151013979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107612.P8303428581151013979

/-! ## A107612.P9355907048113008741

`∩[A020450(n+1), A199986(n+1)]`
-/

namespace A107612.P9355907048113008741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107612.P9355907048113008741

/-! ## A107612.P5515335620724438263

`∩[A046703(n+1), A213969(n+1)]`
-/

namespace A107612.P5515335620724438263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107612.P5515335620724438263

/-!
# A107614: Consider the least number n such that n divided by pi(n) rounded is greater than any previous n; a(n) is the denominator of n/pi(n).

The programs for A107614, there is no canonical definition to state claims against.
-/

/-! ## A107614.P14511346433248203186

`A000720(A107610(n+2))`
-/

namespace A107614.P14511346433248203186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A107610 (n + 2)).toNat

end

end A107614.P14511346433248203186

/-! ## A107614.P11378487436430401379

`A056172(2*A107610(n+2))`
-/

namespace A107614.P11378487436430401379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A107610 (n + 2)).toNat

end

end A107614.P11378487436430401379

/-! ## A107614.P15517605131653449666

`A230980(A107610(n+2)-n)`
-/

namespace A107614.P15517605131653449666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A107610 (n + 2) - (n : ℤ)).toNat

end

end A107614.P15517605131653449666

/-!
# A107615: Coefficient list length of Poincaré-like polynomials made from A047845, indices of 4*n+1 nonprimes as the m(i) exponents.

The programs for A107615, there is no canonical definition to state claims against.
-/

/-! ## A107615.P16971761601614810316

`∑[ceil(A091113(A028310(n))/2)]`
-/

namespace A107615.P16971761601614810316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A091113 (A028310 n).toNat : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107615.P16971761601614810316

/-! ## A107615.P13910483087349297357

`∑[eq[0, A061358(A053438(n+1))]]+1`
-/

namespace A107615.P13910483087349297357
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (A053438 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A107615.P13910483087349297357

/-! ## A107615.P12733426262711223753

`∑[A008619(A091113(A028310(n)))]`
-/

namespace A107615.P12733426262711223753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A091113 (A028310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107615.P12733426262711223753

/-! ## A107615.P4808555008751124642

`A034684(A049606(n))+A000384(n)`
-/

namespace A107615.P4808555008751124642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034684 (A049606 n).toNat + A000384 n

end

end A107615.P4808555008751124642

/-! ## A107615.P13146694207856671656

`A066446(ceil(4^n/2))+A008611(2*n)`
-/

namespace A107615.P13146694207856671656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 ⌈(4 ^ n : ℚ) / 2⌉.toNat + A008611 (2 * n)

end

end A107615.P13146694207856671656

/-!
# A107616: Triangle read by rows, generated from arithmetic sequences.

The programs for A107616, there is no canonical definition to state claims against.
-/

/-! ## A107616.P9231786858946689514

`A184395(A079474(n+1))`
-/

namespace A107616.P9231786858946689514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184395 (A079474 (n + 1)).toNat

end

end A107616.P9231786858946689514

/-! ## A107616.P10599608631421003175

`A055208(A043276(2^n))`
-/

namespace A107616.P10599608631421003175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055208 (A043276 (2 ^ n)).toNat

end

end A107616.P10599608631421003175

/-! ## A107616.P13734145768163900579

`A051128(A051135(2^n)-1)`
-/

namespace A107616.P13734145768163900579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (A051135 (2 ^ n) - 1).toNat

end

end A107616.P13734145768163900579

/-! ## A107616.P15729041549152954141

`A001221(A073213(n))^A002262(n)`
-/

namespace A107616.P15729041549152954141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (A073213 n).toNat : ℚ) ^ (A002262 n : ℤ)

end

end A107616.P15729041549152954141

/-! ## A107616.P10931179408771150886

`A137512(A193844(n))`
-/

namespace A107616.P10931179408771150886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137512 (A193844 n).toNat

end

end A107616.P10931179408771150886

/-!
# A107620: Primes multiplied alternately by 3 and 2.

The programs for A107620, the canonical program `A107620.P5721015854158304321` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107620 has offset 1).

The definition of A107620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107620.P5721015854158304321

`A000040(n+1)*(2+(n+1)%2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107620

/-- `A000040(n+1)*(2+(n+1)%2)` -/
def P5721015854158304321.Spec : Prop :=
  ∀ n, P5721015854158304321.a n = A107620 (n + 1)

theorem P5721015854158304321.correct : P5721015854158304321.Spec := by
  intro n
  simp only [A107620, Nat.add_sub_cancel]

end A107620

/-! ## A107620.P963424466085320279

`(gcd(2, n)+1)*Δ[A007504(n)]`
-/

namespace A107620.P963424466085320279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A107620.P963424466085320279

namespace A107620

/-- `(gcd(2, n)+1)*Δ[A007504(n)]` -/
def P963424466085320279.Spec : Prop :=
  ∀ n, P963424466085320279.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P6210584321330120110

`A000040(n+1)*A176059(n)`
-/

namespace A107620.P6210584321330120110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A176059 n

end

end A107620.P6210584321330120110

namespace A107620

/-- `A000040(n+1)*A176059(n)` -/
def P6210584321330120110.Spec : Prop :=
  ∀ n, P6210584321330120110.a n = A107620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6210584321330120110.correct : P6210584321330120110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107620] [A107620.P6210584321330120110.a, A107620.P5721015854158304321.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176059, A176059.P3242393250982034900.a]

end A107620

/-! ## A107620.P11153900005775527740

`A138636(n+1)/A010693(n)`
-/

namespace A107620.P11153900005775527740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138636 (n + 1) : ℚ) / (A010693 n : ℚ)

end

end A107620.P11153900005775527740

namespace A107620

/-- `A138636(n+1)/A010693(n)` -/
def P11153900005775527740.Spec : Prop :=
  ∀ n, P11153900005775527740.a n = (A107620 (n + 1) : ℚ)

end A107620

/-! ## A107620.P6924180642785136644

`A001750(n+1)-A107621(n+1)`
-/

namespace A107620.P6924180642785136644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001750 (n + 1) - A107621 (n + 1)

end

end A107620.P6924180642785136644

namespace A107620

/-- `A001750(n+1)-A107621(n+1)` -/
def P6924180642785136644.Spec : Prop :=
  ∀ n, P6924180642785136644.a n = A107620 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6924180642785136644.correct : P6924180642785136644.Spec := by
  intro n
  simp only [A107620, Nat.add_sub_cancel, A107620.P6924180642785136644.a, A107620.P5721015854158304321.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a, A107621, A107621.P9982298672743432176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A107620

/-! ## A107620.P14866306446095619414

`A107621(n+1)-A273960(n+1)`
-/

namespace A107620.P14866306446095619414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107621 (n + 1) - A273960 (n + 1)

end

end A107620.P14866306446095619414

namespace A107620

/-- `A107621(n+1)-A273960(n+1)` -/
def P14866306446095619414.Spec : Prop :=
  ∀ n, P14866306446095619414.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P1901195245889986300

`A000040(n+1)*A053669(A326810(n))`
-/

namespace A107620.P1901195245889986300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A053669 (A326810 n).toNat

end

end A107620.P1901195245889986300

namespace A107620

/-- `A000040(n+1)*A053669(A326810(n))` -/
def P1901195245889986300.Spec : Prop :=
  ∀ n, P1901195245889986300.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P9956680960352328034

`A000040(n+1)*A094290(A094290(n+1))`
-/

namespace A107620.P9956680960352328034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A094290 (A094290 (n + 1)).toNat

end

end A107620.P9956680960352328034

namespace A107620

/-- `A000040(n+1)*A094290(A094290(n+1))` -/
def P9956680960352328034.Spec : Prop :=
  ∀ n, P9956680960352328034.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P7219006319317989834

`A000040(n+1)*A053669(A328579(n+1))`
-/

namespace A107620.P7219006319317989834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A053669 (A328579 (n + 1)).toNat

end

end A107620.P7219006319317989834

namespace A107620

/-- `A000040(n+1)*A053669(A328579(n+1))` -/
def P7219006319317989834.Spec : Prop :=
  ∀ n, P7219006319317989834.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P11709926402636400387

`(A007504(n+1)-A007504(n))*A010693(n+1)`
-/

namespace A107620.P11709926402636400387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007504 (n + 1) - A007504 n) * A010693 (n + 1)

end

end A107620.P11709926402636400387

namespace A107620

/-- `(A007504(n+1)-A007504(n))*A010693(n+1)` -/
def P11709926402636400387.Spec : Prop :=
  ∀ n, P11709926402636400387.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P7256573392581098330

`(A016813(n+1)-A047524(n+1))*A000040(n+1)`
-/

namespace A107620.P7256573392581098330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016813 (n + 1) - A047524 (n + 1)) * A000040 (n + 1)

end

end A107620.P7256573392581098330

namespace A107620

/-- `(A016813(n+1)-A047524(n+1))*A000040(n+1)` -/
def P7256573392581098330.Spec : Prop :=
  ∀ n, P7256573392581098330.a n = A107620 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7256573392581098330.correct : P7256573392581098330.Spec := by
  intro n
  simp only [A107620, Nat.add_sub_cancel, A107620.P7256573392581098330.a, A107620.P5721015854158304321.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016813, A016813.P15626904835145642280.a, A047524, A047524.P16609869201370786483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A107620

/-! ## A107620.P17585040742358193126

`(A036439(n+2)-A036439(n+1))*A010693(n+1)`
-/

namespace A107620.P17585040742358193126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036439 (n + 2) - A036439 (n + 1)) * A010693 (n + 1)

end

end A107620.P17585040742358193126

namespace A107620

/-- `(A036439(n+2)-A036439(n+1))*A010693(n+1)` -/
def P17585040742358193126.Spec : Prop :=
  ∀ n, P17585040742358193126.a n = A107620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17585040742358193126.correct : P17585040742358193126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107620] [A107620.P17585040742358193126.a, A107620.P5721015854158304321.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010693, A010693.P9719559114122647880.a, A036439, A036439.P376659802180600074.a]

end A107620

/-! ## A107620.P2168397249787693036

`(A227547(n+2)-A227547(n+1))*A010693(n+1)`
-/

namespace A107620.P2168397249787693036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A227547 (n + 2) - A227547 (n + 1)) * A010693 (n + 1)

end

end A107620.P2168397249787693036

namespace A107620

/-- `(A227547(n+2)-A227547(n+1))*A010693(n+1)` -/
def P2168397249787693036.Spec : Prop :=
  ∀ n, P2168397249787693036.a n = A107620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2168397249787693036.correct : P2168397249787693036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107620] [A107620.P2168397249787693036.a, A107620.P5721015854158304321.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010693, A010693.P9719559114122647880.a, A227547, A227547.P17523861269828314038.a]

end A107620

/-! ## A107620.P16404829679316180488

`(A047235(n+2)-A047225(n+2))*A000040(n+1)`
-/

namespace A107620.P16404829679316180488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047235 (n + 2) - A047225 (n + 2)) * A000040 (n + 1)

end

end A107620.P16404829679316180488

namespace A107620

/-- `(A047235(n+2)-A047225(n+2))*A000040(n+1)` -/
def P16404829679316180488.Spec : Prop :=
  ∀ n, P16404829679316180488.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P6749752792614038472

`(3-n%2)*p?[abs(xor(n, -2))]`
-/

namespace A107620.P6749752792614038472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - ((n % 2 : ℕ) : ℤ)) * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107620.P6749752792614038472

namespace A107620

/-- `(3-n%2)*p?[abs(xor(n, -2))]` -/
def P6749752792614038472.Spec : Prop :=
  ∀ n, P6749752792614038472.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P18300344505385370289

`(3-and(1, n))*p?[xor(1, n)+1]`
-/

namespace A107620.P18300344505385370289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (Nat.land 1 n : ℤ)) * (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)

end

end A107620.P18300344505385370289

namespace A107620

/-- `(3-and(1, n))*p?[xor(1, n)+1]` -/
def P18300344505385370289.Spec : Prop :=
  ∀ n, P18300344505385370289.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P3207132530421796205

`xor(3, and(1, n))*p?[xor(1, n)+1]`
-/

namespace A107620.P3207132530421796205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (Nat.land 1 n) * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A107620.P3207132530421796205

namespace A107620

/-- `xor(3, and(1, n))*p?[xor(1, n)+1]` -/
def P3207132530421796205.Spec : Prop :=
  ∀ n, (P3207132530421796205.a n : ℤ) = A107620 (n + 1)

end A107620

/-! ## A107620.P4356719501148806140

`(char[2*n]+2)*p?[abs(xor(n, -2))]`
-/

namespace A107620.P4356719501148806140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 2 : ℕ) : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A107620.P4356719501148806140

namespace A107620

/-- `(char[2*n]+2)*p?[abs(xor(n, -2))]` -/
def P4356719501148806140.Spec : Prop :=
  ∀ n, P4356719501148806140.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P8509688778448164074

`(2^and(1, n+1)+1)*(∑{d}[p?[n-(-1)^n], #]-1)`
-/

namespace A107620.P8509688778448164074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.land 1 (n + 1) + 1 : ℤ) * (((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - 1)

end

end A107620.P8509688778448164074

namespace A107620

/-- `(2^and(1, n+1)+1)*(∑{d}[p?[n-(-1)^n], #]-1)` -/
def P8509688778448164074.Spec : Prop :=
  ∀ n, P8509688778448164074.a n = A107620 (n + 1)

end A107620

/-! ## A107620.P10591504997650357404

`A093872(A107623(n+1))`
-/

namespace A107620.P10591504997650357404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093872 (A107623 (n + 1)).toNat

end

end A107620.P10591504997650357404

namespace A107620

/-- `A093872(A107623(n+1))` -/
def P10591504997650357404.Spec : Prop :=
  ∀ n, P10591504997650357404.a n = A107620 (n + 1)

end A107620

/-!
# A107621: Primes multiplied alternately by 2 and 3.

The programs for A107621, the canonical program `A107621.P9982298672743432176` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107621 has offset 1).

The definition of A107621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107621.P9982298672743432176

`A000040(n+1)*(3-(n+1)%2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107621

/-- `A000040(n+1)*(3-(n+1)%2)` -/
def P9982298672743432176.Spec : Prop :=
  ∀ n, P9982298672743432176.a n = A107621 (n + 1)

theorem P9982298672743432176.correct : P9982298672743432176.Spec := by
  intro n
  simp only [A107621, Nat.add_sub_cancel]

end A107621

/-! ## A107621.P18145311358758264643

`(and(1, n)+2)*p?[ceil(2/acot(n))]`
-/

namespace A107621.P18145311358758264643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + 2 : ℤ) * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107621.P18145311358758264643

namespace A107621

/-- `(and(1, n)+2)*p?[ceil(2/acot(n))]` -/
def P18145311358758264643.Spec : Prop :=
  ∀ n, P18145311358758264643.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P6317382287694029252

`(n%2+2)*Δ[A007504(n)]`
-/

namespace A107621.P6317382287694029252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 2 : ℕ) : ℤ) * (f1 (n + 1) - f1 n)

end

end A107621.P6317382287694029252

namespace A107621

/-- `(n%2+2)*Δ[A007504(n)]` -/
def P6317382287694029252.Spec : Prop :=
  ∀ n, P6317382287694029252.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P17162531475681835558

`A000040(n+1)*A010693(n)`
-/

namespace A107621.P17162531475681835558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A010693 n

end

end A107621.P17162531475681835558

namespace A107621

/-- `A000040(n+1)*A010693(n)` -/
def P17162531475681835558.Spec : Prop :=
  ∀ n, P17162531475681835558.a n = A107621 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17162531475681835558.correct : P17162531475681835558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107621] [A107621.P17162531475681835558.a, A107621.P9982298672743432176.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010693, A010693.P9719559114122647880.a]

end A107621

/-! ## A107621.P1837614353529955423

`A138636(n+1)/A176059(n)`
-/

namespace A107621.P1837614353529955423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138636 (n + 1) : ℚ) / (A176059 n : ℚ)

end

end A107621.P1837614353529955423

namespace A107621

/-- `A138636(n+1)/A176059(n)` -/
def P1837614353529955423.Spec : Prop :=
  ∀ n, P1837614353529955423.a n = (A107621 (n + 1) : ℚ)

end A107621

/-! ## A107621.P7882485222663733889

`A273960(n+1)+A107620(n+1)`
-/

namespace A107621.P7882485222663733889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) + A107620 (n + 1)

end

end A107621.P7882485222663733889

namespace A107621

/-- `A273960(n+1)+A107620(n+1)` -/
def P7882485222663733889.Spec : Prop :=
  ∀ n, P7882485222663733889.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P17260394865761376133

`A001750(n+1)-A107620(n+1)`
-/

namespace A107621.P17260394865761376133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001750 (n + 1) - A107620 (n + 1)

end

end A107621.P17260394865761376133

namespace A107621

/-- `A001750(n+1)-A107620(n+1)` -/
def P17260394865761376133.Spec : Prop :=
  ∀ n, P17260394865761376133.a n = A107621 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17260394865761376133.correct : P17260394865761376133.Spec := by
  intro n
  simp only [A107621, Nat.add_sub_cancel, A107621.P17260394865761376133.a, A107621.P9982298672743432176.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a, A107620, A107620.P5721015854158304321.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A107621

/-! ## A107621.P7531315337283243443

`A000040(n+1)*A053669(A328579(n))`
-/

namespace A107621.P7531315337283243443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A053669 (A328579 n).toNat

end

end A107621.P7531315337283243443

namespace A107621

/-- `A000040(n+1)*A053669(A328579(n))` -/
def P7531315337283243443.Spec : Prop :=
  ∀ n, P7531315337283243443.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P7440721346465479385

`A000040(n+1)*A053669(A020639(n+1))`
-/

namespace A107621.P7440721346465479385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A053669 (A020639 (n + 1)).toNat

end

end A107621.P7440721346465479385

namespace A107621

/-- `A000040(n+1)*A053669(A020639(n+1))` -/
def P7440721346465479385.Spec : Prop :=
  ∀ n, P7440721346465479385.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P12386614372945801092

`A000040(n+1)*A053669(A326810(n+1))`
-/

namespace A107621.P12386614372945801092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A053669 (A326810 (n + 1)).toNat

end

end A107621.P12386614372945801092

namespace A107621

/-- `A000040(n+1)*A053669(A326810(n+1))` -/
def P12386614372945801092.Spec : Prop :=
  ∀ n, P12386614372945801092.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P16105515255518288278

`(A007504(n+1)-A007504(n))*A010693(n)`
-/

namespace A107621.P16105515255518288278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007504 (n + 1) - A007504 n) * A010693 n

end

end A107621.P16105515255518288278

namespace A107621

/-- `(A007504(n+1)-A007504(n))*A010693(n)` -/
def P16105515255518288278.Spec : Prop :=
  ∀ n, P16105515255518288278.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P7320792706717021072

`A000040(n+1)+A000040(n+1)*A134451(n+1)`
-/

namespace A107621.P7320792706717021072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 1) * A134451 (n + 1)

end

end A107621.P7320792706717021072

namespace A107621

/-- `A000040(n+1)+A000040(n+1)*A134451(n+1)` -/
def P7320792706717021072.Spec : Prop :=
  ∀ n, P7320792706717021072.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P13852587275576508025

`(A047235(n+1)-A047225(n+1))*A000040(n+1)`
-/

namespace A107621.P13852587275576508025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047235 (n + 1) - A047225 (n + 1)) * A000040 (n + 1)

end

end A107621.P13852587275576508025

namespace A107621

/-- `(A047235(n+1)-A047225(n+1))*A000040(n+1)` -/
def P13852587275576508025.Spec : Prop :=
  ∀ n, P13852587275576508025.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P17380353014824026544

`(n-(or(1, n)-3))*A008578(n+2)`
-/

namespace A107621.P17380353014824026544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - ((Nat.lor 1 n : ℤ) - 3)) * A008578 (n + 2)

end

end A107621.P17380353014824026544

namespace A107621

/-- `(n-(or(1, n)-3))*A008578(n+2)` -/
def P17380353014824026544.Spec : Prop :=
  ∀ n, P17380353014824026544.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P11257954838631959430

`(A036439(n+2)-A036439(n+1))*A010693(n)`
-/

namespace A107621.P11257954838631959430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036439 (n + 2) - A036439 (n + 1)) * A010693 n

end

end A107621.P11257954838631959430

namespace A107621

/-- `(A036439(n+2)-A036439(n+1))*A010693(n)` -/
def P11257954838631959430.Spec : Prop :=
  ∀ n, P11257954838631959430.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P8658018469402682893

`(A227547(n+2)-A227547(n+1))*A010693(n)`
-/

namespace A107621.P8658018469402682893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A227547 (n + 2) - A227547 (n + 1)) * A010693 n

end

end A107621.P8658018469402682893

namespace A107621

/-- `(A227547(n+2)-A227547(n+1))*A010693(n)` -/
def P8658018469402682893.Spec : Prop :=
  ∀ n, P8658018469402682893.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P14591121609312659896

`(and(1, n)+2)*p?[xor(1, n)+1]`
-/

namespace A107621.P14591121609312659896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + 2) * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A107621.P14591121609312659896

namespace A107621

/-- `(and(1, n)+2)*p?[xor(1, n)+1]` -/
def P14591121609312659896.Spec : Prop :=
  ∀ n, (P14591121609312659896.a n : ℤ) = A107621 (n + 1)

end A107621

/-! ## A107621.P17801060413678355964

`(3-char[2*n])*p?[xor(1, n)+1]`
-/

namespace A107621.P17801060413678355964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ)

end

end A107621.P17801060413678355964

namespace A107621

/-- `(3-char[2*n])*p?[xor(1, n)+1]` -/
def P17801060413678355964.Spec : Prop :=
  ∀ n, P17801060413678355964.a n = A107621 (n + 1)

end A107621

/-! ## A107621.P16920758101907525335

`6/(gcd(2, n)+1)*p?[abs(xor(n, -2))]`
-/

namespace A107621.P16920758101907525335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 / (Nat.gcd 2 n + 1 : ℚ) * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ)

end

end A107621.P16920758101907525335

namespace A107621

/-- `6/(gcd(2, n)+1)*p?[abs(xor(n, -2))]` -/
def P16920758101907525335.Spec : Prop :=
  ∀ n, P16920758101907525335.a n = (A107621 (n + 1) : ℚ)

end A107621

/-! ## A107621.P7090050006236818307

`2/(n+1)*A083174(n+1)`
-/

namespace A107621.P7090050006236818307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A083174 (n + 1) : ℚ)

end

end A107621.P7090050006236818307

namespace A107621

/-- `2/(n+1)*A083174(n+1)` -/
def P7090050006236818307.Spec : Prop :=
  ∀ n, P7090050006236818307.a n = (A107621 (n + 1) : ℚ)

end A107621

/-!
# A107622: Primes plus alternately 2 and 3.

The programs for A107622, the canonical program `A107622.P6672842049787308141` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107622 has offset 1).

The definition of A107622 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107622.P6672842049787308141

`A000040(n+1)+3-(n+1)%2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107622

/-- `A000040(n+1)+3-(n+1)%2` -/
def P6672842049787308141.Spec : Prop :=
  ∀ n, P6672842049787308141.a n = A107622 (n + 1)

theorem P6672842049787308141.correct : P6672842049787308141.Spec := by
  intro n
  simp only [A107622, Nat.add_sub_cancel]

end A107622

/-! ## A107622.P5687681256962325607

`and(1, n)+p?[ceil(2/acot(n))]+2`
-/

namespace A107622.P5687681256962325607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) + (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2)

end

end A107622.P5687681256962325607

namespace A107622

/-- `and(1, n)+p?[ceil(2/acot(n))]+2` -/
def P5687681256962325607.Spec : Prop :=
  ∀ n, P5687681256962325607.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P4120177806367132565

`2^and(1, n)+p?[round(8*n/7)]+1`
-/

namespace A107622.P4120177806367132565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.land 1 n : ℤ) + (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1)

end

end A107622.P4120177806367132565

namespace A107622

/-- `2^and(1, n)+p?[round(8*n/7)]+1` -/
def P4120177806367132565.Spec : Prop :=
  ∀ n, P4120177806367132565.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P16182633346807416756

`Δ[or(1, n)]!+p?[round(8*n/7)]+1`
-/

namespace A107622.P16182633346807416756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ) + (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1)

end

end A107622.P16182633346807416756

namespace A107622

/-- `Δ[or(1, n)]!+p?[round(8*n/7)]+1` -/
def P16182633346807416756.Spec : Prop :=
  ∀ n, P16182633346807416756.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P15822030487249728504

`gcd(n+1, n-1)+p?[round(8*n/7)]+1`
-/

namespace A107622.P15822030487249728504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1) : ℤ) + (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1)

end

end A107622.P15822030487249728504

namespace A107622

/-- `gcd(n+1, n-1)+p?[round(8*n/7)]+1` -/
def P15822030487249728504.Spec : Prop :=
  ∀ n, P15822030487249728504.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P3382395785802103563

`or(p?[round(8*n/7)]+1, char[2*n+1])+1`
-/

namespace A107622.P3382395785802103563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + 1

end

end A107622.P3382395785802103563

namespace A107622

/-- `or(p?[round(8*n/7)]+1, char[2*n+1])+1` -/
def P3382395785802103563.Spec : Prop :=
  ∀ n, P3382395785802103563.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P6242596033442696858

`A008864(n+1)+A000034(n)`
-/

namespace A107622.P6242596033442696858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + A000034 n

end

end A107622.P6242596033442696858

namespace A107622

/-- `A008864(n+1)+A000034(n)` -/
def P6242596033442696858.Spec : Prop :=
  ∀ n, P6242596033442696858.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6242596033442696858.correct : P6242596033442696858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P6242596033442696858.a, A107622.P6672842049787308141.a] [A000034, A000034.P10773112074177680709.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A107622

/-! ## A107622.P6397275023927955926

`A010693(n)+A000040(n+1)`
-/

namespace A107622.P6397275023927955926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n + A000040 (n + 1)

end

end A107622.P6397275023927955926

namespace A107622

/-- `A010693(n)+A000040(n+1)` -/
def P6397275023927955926.Spec : Prop :=
  ∀ n, P6397275023927955926.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6397275023927955926.correct : P6397275023927955926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P6397275023927955926.a, A107622.P6672842049787308141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010693, A010693.P9719559114122647880.a]

end A107622

/-! ## A107622.P5264530393495124154

`A010702(n)+A006093(n+1)`
-/

namespace A107622.P5264530393495124154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010702 n + A006093 (n + 1)

end

end A107622.P5264530393495124154

namespace A107622

/-- `A010702(n)+A006093(n+1)` -/
def P5264530393495124154.Spec : Prop :=
  ∀ n, P5264530393495124154.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5264530393495124154.correct : P5264530393495124154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P5264530393495124154.a, A107622.P6672842049787308141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A010702, A010702.P17030898990559455855.a]

end A107622

/-! ## A107622.P18149714805759785095

`A014686(n+1)+A010685(n)`
-/

namespace A107622.P18149714805759785095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014686 (n + 1) + A010685 n

end

end A107622.P18149714805759785095

namespace A107622

/-- `A014686(n+1)+A010685(n)` -/
def P18149714805759785095.Spec : Prop :=
  ∀ n, P18149714805759785095.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P17828266916057805690

`A040976(n+1)+A010710(n)`
-/

namespace A107622.P17828266916057805690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + A010710 n

end

end A107622.P17828266916057805690

namespace A107622

/-- `A040976(n+1)+A010710(n)` -/
def P17828266916057805690.Spec : Prop :=
  ∀ n, P17828266916057805690.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17828266916057805690.correct : P17828266916057805690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P17828266916057805690.a, A107622.P6672842049787308141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010710, A010710.P5433534044348549431.a, A040976, A040976.P11599754272797435513.a]

end A107622

/-! ## A107622.P14286571951878291009

`A052147(n+1)+A000035(n)`
-/

namespace A107622.P14286571951878291009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) + A000035 n

end

end A107622.P14286571951878291009

namespace A107622

/-- `A052147(n+1)+A000035(n)` -/
def P14286571951878291009.Spec : Prop :=
  ∀ n, P14286571951878291009.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14286571951878291009.correct : P14286571951878291009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P14286571951878291009.a, A107622.P6672842049787308141.a] [A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a]

end A107622

/-! ## A107622.P13052402415128167046

`A086801(n+1)+A010717(n)`
-/

namespace A107622.P13052402415128167046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) + A010717 n

end

end A107622.P13052402415128167046

namespace A107622

/-- `A086801(n+1)+A010717(n)` -/
def P13052402415128167046.Spec : Prop :=
  ∀ n, P13052402415128167046.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13052402415128167046.correct : P13052402415128167046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P13052402415128167046.a, A107622.P6672842049787308141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010717, A010717.P474607414801364662.a, A086801, A086801.P17699144881820784956.a]

end A107622

/-! ## A107622.P3426198592971643987

`A103947(n)+A039915(n+1)`
-/

namespace A107622.P3426198592971643987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103947 n + A039915 (n + 1)

end

end A107622.P3426198592971643987

namespace A107622

/-- `A103947(n)+A039915(n+1)` -/
def P3426198592971643987.Spec : Prop :=
  ∀ n, P3426198592971643987.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P3054948896639930825

`A176059(n)+A172022(n+1)`
-/

namespace A107622.P3054948896639930825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 n + A172022 (n + 1)

end

end A107622.P3054948896639930825

namespace A107622

/-- `A176059(n)+A172022(n+1)` -/
def P3054948896639930825.Spec : Prop :=
  ∀ n, P3054948896639930825.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P10437158707926209511

`A350171(n+1)+A010684(n)`
-/

namespace A107622.P10437158707926209511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (n + 1) + A010684 n

end

end A107622.P10437158707926209511

namespace A107622

/-- `A350171(n+1)+A010684(n)` -/
def P10437158707926209511.Spec : Prop :=
  ∀ n, P10437158707926209511.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P179546011149864433

`A078916(n+1)-A042948(n)`
-/

namespace A107622.P179546011149864433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078916 (n + 1) - A042948 n

end

end A107622.P179546011149864433

namespace A107622

/-- `A078916(n+1)-A042948(n)` -/
def P179546011149864433.Spec : Prop :=
  ∀ n, P179546011149864433.a n = A107622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P179546011149864433.correct : P179546011149864433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107622] [A107622.P179546011149864433.a, A107622.P6672842049787308141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A042948, A042948.P9013836715611112494.a, A078916, A078916.P17748288243755169363.a]

end A107622

/-! ## A107622.P6924678700680891681

`A053669(A328579(n))+A000040(n+1)`
-/

namespace A107622.P6924678700680891681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A328579 n).toNat + A000040 (n + 1)

end

end A107622.P6924678700680891681

namespace A107622

/-- `A053669(A328579(n))+A000040(n+1)` -/
def P6924678700680891681.Spec : Prop :=
  ∀ n, P6924678700680891681.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P12333799782581457959

`A053669(A020639(n+1))+A000040(n+1)`
-/

namespace A107622.P12333799782581457959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A020639 (n + 1)).toNat + A000040 (n + 1)

end

end A107622.P12333799782581457959

namespace A107622

/-- `A053669(A020639(n+1))+A000040(n+1)` -/
def P12333799782581457959.Spec : Prop :=
  ∀ n, P12333799782581457959.a n = A107622 (n + 1)

end A107622

/-! ## A107622.P17780645932262055004

`A053669(A326810(n+1))+A000040(n+1)`
-/

namespace A107622.P17780645932262055004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A326810 (n + 1)).toNat + A000040 (n + 1)

end

end A107622.P17780645932262055004

namespace A107622

/-- `A053669(A326810(n+1))+A000040(n+1)` -/
def P17780645932262055004.Spec : Prop :=
  ∀ n, P17780645932262055004.a n = A107622 (n + 1)

end A107622

/-!
# A107623: Primes plus alternately 3 and 2.

The programs for A107623, the canonical program `A107623.P9933197287315963225` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107623 has offset 1).

The definition of A107623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107623.P9933197287315963225

`A000040(n+1)+2+(n+1)%2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107623

/-- `A000040(n+1)+2+(n+1)%2` -/
def P9933197287315963225.Spec : Prop :=
  ∀ n, P9933197287315963225.a n = A107623 (n + 1)

theorem P9933197287315963225.correct : P9933197287315963225.Spec := by
  intro n
  simp only [A107623, Nat.add_sub_cancel]

end A107623

/-! ## A107623.P13890696097940559320

`p?[round(8*n/7)]+1-or(n, -2)`
-/

namespace A107623.P13890696097940559320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 - Int.lor (n : ℤ) (-2)

end

end A107623.P13890696097940559320

namespace A107623

/-- `p?[round(8*n/7)]+1-or(n, -2)` -/
def P13890696097940559320.Spec : Prop :=
  ∀ n, P13890696097940559320.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P6359199469063878993

`Δ[ceil(3*n/2)]+p?[round(8*n/7)]+1`
-/

namespace A107623.P6359199469063878993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * ((n : ℚ) / 2)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1)

end

end A107623.P6359199469063878993

namespace A107623

/-- `Δ[ceil(3*n/2)]+p?[round(8*n/7)]+1` -/
def P6359199469063878993.Spec : Prop :=
  ∀ n, P6359199469063878993.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P12365355947374032391

`A350171(n+1)+2`
-/

namespace A107623.P12365355947374032391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (n + 1) + 2

end

end A107623.P12365355947374032391

namespace A107623

/-- `A350171(n+1)+2` -/
def P12365355947374032391.Spec : Prop :=
  ∀ n, P12365355947374032391.a n = A107623 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12365355947374032391.correct : P12365355947374032391.Spec := by
  intro n
  simp only [A107623, Nat.add_sub_cancel, A107623.P12365355947374032391.a, A107623.P9933197287315963225.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A350171, A350171.P13869261041356617048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A107623

/-! ## A107623.P3553307943994028455

`∑{p}[A107620(n+1), #]`
-/

namespace A107623.P3553307943994028455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107620 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A107623.P3553307943994028455

namespace A107623

/-- `∑{p}[A107620(n+1), #]` -/
def P3553307943994028455.Spec : Prop :=
  ∀ n, (P3553307943994028455.a n : ℤ) = A107623 (n + 1)

end A107623

/-! ## A107623.P4072774859240705972

`A008864(n+1)+gcd(2, n)`
-/

namespace A107623.P4072774859240705972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + (Nat.gcd 2 n : ℤ)

end

end A107623.P4072774859240705972

namespace A107623

/-- `A008864(n+1)+gcd(2, n)` -/
def P4072774859240705972.Spec : Prop :=
  ∀ n, P4072774859240705972.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P806380879550138415

`A014686(n+1)+A010693(n)`
-/

namespace A107623.P806380879550138415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014686 (n + 1) + A010693 n

end

end A107623.P806380879550138415

namespace A107623

/-- `A014686(n+1)+A010693(n)` -/
def P806380879550138415.Spec : Prop :=
  ∀ n, P806380879550138415.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P11555623721790138054

`A059841(n)+A052147(n+1)`
-/

namespace A107623.P11555623721790138054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n + A052147 (n + 1)

end

end A107623.P11555623721790138054

namespace A107623

/-- `A059841(n)+A052147(n+1)` -/
def P11555623721790138054.Spec : Prop :=
  ∀ n, P11555623721790138054.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11555623721790138054.correct : P11555623721790138054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P11555623721790138054.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, A059841, A059841.P7264174615531153985.a]

end A107623

/-! ## A107623.P13698129574231435370

`A107622(n+1)+A033999(n)`
-/

namespace A107623.P13698129574231435370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107622 (n + 1) + A033999 n

end

end A107623.P13698129574231435370

namespace A107623

/-- `A107622(n+1)+A033999(n)` -/
def P13698129574231435370.Spec : Prop :=
  ∀ n, P13698129574231435370.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P10563131141828823657

`A176059(n)+A000040(n+1)`
-/

namespace A107623.P10563131141828823657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 n + A000040 (n + 1)

end

end A107623.P10563131141828823657

namespace A107623

/-- `A176059(n)+A000040(n+1)` -/
def P10563131141828823657.Spec : Prop :=
  ∀ n, P10563131141828823657.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10563131141828823657.correct : P10563131141828823657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P10563131141828823657.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176059, A176059.P3242393250982034900.a]

end A107623

/-! ## A107623.P11585926241892519619

`A175216(n+1)+A040001(n)`
-/

namespace A107623.P11585926241892519619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (n + 1) + A040001 n

end

end A107623.P11585926241892519619

namespace A107623

/-- `A175216(n+1)+A040001(n)` -/
def P11585926241892519619.Spec : Prop :=
  ∀ n, P11585926241892519619.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P14171403210738626603

`A113935(n+1)-A000035(n)`
-/

namespace A107623.P14171403210738626603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) - A000035 n

end

end A107623.P14171403210738626603

namespace A107623

/-- `A113935(n+1)-A000035(n)` -/
def P14171403210738626603.Spec : Prop :=
  ∀ n, P14171403210738626603.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14171403210738626603.correct : P14171403210738626603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P14171403210738626603.a, A107623.P9933197287315963225.a] [A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a]

end A107623

/-! ## A107623.P1314676669539554692

`A139049(n+1)-A010702(n)`
-/

namespace A107623.P1314676669539554692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1) - A010702 n

end

end A107623.P1314676669539554692

namespace A107623

/-- `A139049(n+1)-A010702(n)` -/
def P1314676669539554692.Spec : Prop :=
  ∀ n, P1314676669539554692.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1314676669539554692.correct : P1314676669539554692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P1314676669539554692.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010702, A010702.P17030898990559455855.a, A139049, A139049.P7343931796022599555.a]

end A107623

/-! ## A107623.P3099600576414255837

`A140353(n+1)-A010723(n)`
-/

namespace A107623.P3099600576414255837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140353 (n + 1) - A010723 n

end

end A107623.P3099600576414255837

namespace A107623

/-- `A140353(n+1)-A010723(n)` -/
def P3099600576414255837.Spec : Prop :=
  ∀ n, P3099600576414255837.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3099600576414255837.correct : P3099600576414255837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P3099600576414255837.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010723, A010723.P4520333874255071536.a, A140353, A140353.P3819678062006389091.a]

end A107623

/-! ## A107623.P3873732726876764309

`A175221(n+1)-A000034(n)`
-/

namespace A107623.P3873732726876764309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1) - A000034 n

end

end A107623.P3873732726876764309

namespace A107623

/-- `A175221(n+1)-A000034(n)` -/
def P3873732726876764309.Spec : Prop :=
  ∀ n, P3873732726876764309.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3873732726876764309.correct : P3873732726876764309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P3873732726876764309.a, A107623.P9933197287315963225.a] [A000034, A000034.P10773112074177680709.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175221, A175221.P11226718615464862765.a]

end A107623

/-! ## A107623.P8345201486339032743

`A175222(n+1)-A010693(n)`
-/

namespace A107623.P8345201486339032743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (n + 1) - A010693 n

end

end A107623.P8345201486339032743

namespace A107623

/-- `A175222(n+1)-A010693(n)` -/
def P8345201486339032743.Spec : Prop :=
  ∀ n, P8345201486339032743.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8345201486339032743.correct : P8345201486339032743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P8345201486339032743.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010693, A010693.P9719559114122647880.a, A175222, A175222.P10933161600630644520.a]

end A107623

/-! ## A107623.P7731278602719516013

`A175223(n+1)-A010710(n)`
-/

namespace A107623.P7731278602719516013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175223 (n + 1) - A010710 n

end

end A107623.P7731278602719516013

namespace A107623

/-- `A175223(n+1)-A010710(n)` -/
def P7731278602719516013.Spec : Prop :=
  ∀ n, P7731278602719516013.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7731278602719516013.correct : P7731278602719516013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P7731278602719516013.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010710, A010710.P5433534044348549431.a, A175223, A175223.P2338184414980826064.a]

end A107623

/-! ## A107623.P2898239756286122216

`A175224(n+1)-A010717(n)`
-/

namespace A107623.P2898239756286122216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) - A010717 n

end

end A107623.P2898239756286122216

namespace A107623

/-- `A175224(n+1)-A010717(n)` -/
def P2898239756286122216.Spec : Prop :=
  ∀ n, P2898239756286122216.a n = A107623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2898239756286122216.correct : P2898239756286122216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107623] [A107623.P2898239756286122216.a, A107623.P9933197287315963225.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010717, A010717.P474607414801364662.a, A175224, A175224.P1386793928636688251.a]

end A107623

/-! ## A107623.P7642010835428048244

`A053669(A326810(n))+A000040(n+1)`
-/

namespace A107623.P7642010835428048244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A326810 n).toNat + A000040 (n + 1)

end

end A107623.P7642010835428048244

namespace A107623

/-- `A053669(A326810(n))+A000040(n+1)` -/
def P7642010835428048244.Spec : Prop :=
  ∀ n, P7642010835428048244.a n = A107623 (n + 1)

end A107623

/-! ## A107623.P205611020133488333

`A094290(A094290(n+1))+A000040(n+1)`
-/

namespace A107623.P205611020133488333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094290 (A094290 (n + 1)).toNat + A000040 (n + 1)

end

end A107623.P205611020133488333

namespace A107623

/-- `A094290(A094290(n+1))+A000040(n+1)` -/
def P205611020133488333.Spec : Prop :=
  ∀ n, P205611020133488333.a n = A107623 (n + 1)

end A107623

/-!
# A107624: Numbers n such that every digit of n and n-th prime contains a loop (only digits 0,4,6,8,9 in n and n-th prime).

The programs for A107624, there is no canonical definition to state claims against.
-/

/-! ## A107624.P9520442758484052755

`A000720(A107625(1+n))`
-/

namespace A107624.P9520442758484052755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A107625 (1 + n)).toNat

end

end A107624.P9520442758484052755

/-! ## A107624.P17234399058978004736

`A061395(or(1, A107625(n+1)))`
-/

namespace A107624.P17234399058978004736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A107625 (n + 1))).toNat

end

end A107624.P17234399058978004736

/-! ## A107624.P18214119710247553432

`∑{d}[A107625(n+1), A061395(#)]`
-/

namespace A107624.P18214119710247553432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A107624.P18214119710247553432

/-! ## A107624.P5481144278147933969

`∩[A000720(A061372(n+1)), A001744(n+1)]`
-/

namespace A107624.P5481144278147933969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A061372 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107624.P5481144278147933969

/-! ## A107624.P14373068211154555629

`A066328(A107625(n+1))`
-/

namespace A107624.P14373068211154555629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A107625 (n + 1)).toNat

end

end A107624.P14373068211154555629

/-!
# A107625: Every digit of prime and its index contains a loop (only digits 0,4,6,8,9 in prime and its index).

The programs for A107625, there is no canonical definition to state claims against.
-/

/-! ## A107625.P17921299842712554613

`A000040(A107624(n+1))`
-/

namespace A107625.P17921299842712554613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A107624 (n + 1)).toNat

end

end A107625.P17921299842712554613

/-! ## A107625.P9055204726830951341

`A008578(A107624(n+1)+1)`
-/

namespace A107625.P9055204726830951341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A107624 (n + 1) + 1).toNat

end

end A107625.P9055204726830951341

/-! ## A107625.P1212832565091298460

`A045344(A107624(n+1)-1)`
-/

namespace A107625.P1212832565091298460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A107624 (n + 1) - 1).toNat

end

end A107625.P1212832565091298460

/-! ## A107625.P11601394264991589861

`A065091(A107624(n+1)-1)`
-/

namespace A107625.P11601394264991589861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A107624 (n + 1) - 1).toNat

end

end A107625.P11601394264991589861

/-! ## A107625.P17989876894587150196

`A158611(A107624(n+1)+2)`
-/

namespace A107625.P17989876894587150196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A107624 (n + 1) + 2).toNat

end

end A107625.P17989876894587150196

/-!
# A107626: Numbers n such that every digit of both n and n^2 contains a loop (only digits 0,4,6,8,9 in n and n^2).

The programs for A107626, there is no canonical definition to state claims against.
-/

/-! ## A107626.P1309731505658862107

`A136956(2+n)`
-/

namespace A107626.P1309731505658862107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (2 + n)

end

end A107626.P1309731505658862107

/-! ## A107626.P13724062086213697621

`record[A136956(∑[1-a(n-1)])]` with `a(0)=2`
-/

namespace A107626.P13724062086213697621
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107626.P13724062086213697621

/-! ## A107626.P3992622432768614727

`record[A136956(or(n, A000038(n)))]`
-/

namespace A107626.P3992622432768614727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (Int.lor (n : ℤ) (A000038 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107626.P3992622432768614727

/-! ## A107626.P15468380709872089250

`record[A136956(abs(n-A000038(n)))]`
-/

namespace A107626.P15468380709872089250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 |(n : ℤ) - A000038 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107626.P15468380709872089250

/-! ## A107626.P8778625648903456840

`record[A136956(A000267(abs(1-n)))]`
-/

namespace A107626.P8778625648903456840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (A000267 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107626.P8778625648903456840

/-! ## A107626.P16438814930630820194

`sqrt(A107627(n+1))`
-/

namespace A107626.P16438814930630820194
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A107627 (n + 1) : ℝ)

end

end A107626.P16438814930630820194

/-!
# A107627: Numbers n such that every digit of n and sqrt(n) contains a loop (only digits 0,4,6,8,9 in n and sqrt(n)).

The programs for A107627, there is no canonical definition to state claims against.
-/

/-! ## A107627.P7803379373757212675

`A107626(1+n)²`
-/

namespace A107627.P7803379373757212675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107626 (1 + n) ^ 2

end

end A107627.P7803379373757212675

/-! ## A107627.P12087680059008261625

`A136956(2+n)²`
-/

namespace A107627.P12087680059008261625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (2 + n) ^ 2

end

end A107627.P12087680059008261625

/-! ## A107627.P3231342674472211065

`A107626(n+1)^2`
-/

namespace A107627.P3231342674472211065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107626 (n + 1) ^ 2

end

end A107627.P3231342674472211065

/-! ## A107627.P16243327931920934668

`record[A136956(∑[1-a(n-1)])]²` with `a(0)=2`
-/

namespace A107627.P16243327931920934668
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A107627.P16243327931920934668

/-! ## A107627.P11793321281610019701

`record[A107626(A274640(n))²]`
-/

namespace A107627.P11793321281610019701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107626 (A274640 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107627.P11793321281610019701

/-! ## A107627.P2108082631796979149

`A136956(n+2)*A136956(n+2)`
-/

namespace A107627.P2108082631796979149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136956 (n + 2) * A136956 (n + 2)

end

end A107627.P2108082631796979149

/-! ## A107627.P3839413099794292135

`record[A107626(A274640(n))]*A107626(n+1)`
-/

namespace A107627.P3839413099794292135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107626 (A274640 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A107626 (n + 1)

end

end A107627.P3839413099794292135

/-! ## A107627.P9554379085797631106

`A107626(A000027(n+1))*A107626(n+1)`
-/

namespace A107627.P9554379085797631106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107626 (A000027 (n + 1)).toNat * A107626 (n + 1)

end

end A107627.P9554379085797631106

/-!
# A107628: Number of integral quadratic forms ax^2 + bxy + cy^2 whose discriminant b^2-4ac is -n, 0 <= b <= a <= c and gcd(a,b,c) = 1.

The programs for A107628, there is no canonical definition to state claims against.
-/

/-! ## A107628.P282517075243050896

`A021913(n)*A223708(A065033(n))`
-/

namespace A107628.P282517075243050896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 n * A223708 (A065033 n).toNat

end

end A107628.P282517075243050896

/-! ## A107628.P12520233302781348825

`lcm(A132380(n), A223708(A065033(n)))`
-/

namespace A107628.P12520233302781348825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A132380 n) (A223708 (A065033 n).toNat)

end

end A107628.P12520233302781348825

/-! ## A107628.P7830202247367744344

`(1-A133872(n))*A223708(A065033(n))`
-/

namespace A107628.P7830202247367744344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A133872 n) * A223708 (A065033 n).toNat

end

end A107628.P7830202247367744344

/-! ## A107628.P9127215547789135495

`Δ[A004524(n)]*A223708(A065033(n))`
-/

namespace A107628.P9127215547789135495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A223708 (A065033 n).toNat

end

end A107628.P9127215547789135495

/-! ## A107628.P1548422903709222293

`A133872(n+2)*A223708(A065033(n))`
-/

namespace A107628.P1548422903709222293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (n + 2) * A223708 (A065033 n).toNat

end

end A107628.P1548422903709222293

/-! ## A107628.P12443055623710063085

`A132380(n+4)²*A223708(A065033(n))`
-/

namespace A107628.P12443055623710063085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132380 (n + 4) ^ 2 * A223708 (A065033 n).toNat

end

end A107628.P12443055623710063085

/-!
# A107629: The present sequence depends on the index k of a Gaussian prime a + bi in A103431. Such an index k is a term of this sequence when an integer multiplier m exists such that m*norm(a+bi) lies in an interval of length 1 around the index k of a+bi in A103431: k - 1/2 < m*norm(a+bi) < k + 1/2.

The programs for A107629, there is no canonical definition to state claims against.
-/

/-! ## A107629.P2726816602440740538

`round(sqrt(A107630(n+1))*A107631(n+1))`
-/

namespace A107629.P2726816602440740538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A107630 (n + 1) : ℝ) * (A107631 (n + 1) : ℝ))

end

end A107629.P2726816602440740538

/-!
# A107630: Squares of the norms of Gaussian primes from A107629.

The programs for A107630, there is no canonical definition to state claims against.
-/

/-! ## A107630.P2010490378918682748

`A357899(A008415(n))`
-/

namespace A107630.P2010490378918682748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357899 (A008415 n).toNat

end

end A107630.P2010490378918682748

/-! ## A107630.P9342284975023054616

`A093902(A033316(n+1)+n)`
-/

namespace A107630.P9342284975023054616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093902 (A033316 (n + 1) + (n : ℤ)).toNat

end

end A107630.P9342284975023054616

/-!
# A107631: Integer multipliers defined in A107629.

The programs for A107631, there is no canonical definition to state claims against.
-/

/-! ## A107631.P11035895435875696612

`round(A107629(n+1)/sqrt(A107630(n+1)))`
-/

namespace A107631.P11035895435875696612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A107629 (n + 1) : ℝ) / Real.sqrt (A107630 (n + 1) : ℝ))

end

end A107631.P11035895435875696612

/-! ## A107631.P11156161781818785708

`∑[A003849(A020703(n+1)*A200678(n+1))]`
-/

namespace A107631.P11156161781818785708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A020703 (n + 1) * A200678 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107631.P11156161781818785708

/-! ## A107631.P1134757403609570372

`∑[A327216(∑[A203460(n+1)])]`
-/

namespace A107631.P1134757403609570372
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203460 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327216 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107631.P1134757403609570372

/-! ## A107631.P17072922747723921848

`∑[A284588(A305548(n)+A057210(n))]`
-/

namespace A107631.P17072922747723921848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284588 (A305548 n + A057210 (n + 10)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107631.P17072922747723921848

/-!
# A107632: Subsequence of A107629. Consider a Gaussian prime a+bi with index k in A103431. k is in A107632 when an integer multiplier m exists such that the distance of m*norm(a+bi) to k is minimal up to k. abs(m*norm(a+bi) - k) is minimal up to k. A107633 gives the squares of the norms of these Gaussian primes, A107634 the integer multipliers m.

The programs for A107632, there is no canonical definition to state claims against.
-/

/-! ## A107632.P14655080174171239819

`round(sqrt(A107633(n+1))*A107634(n+1))`
-/

namespace A107632.P14655080174171239819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A107633 (n + 1) : ℝ) * (A107634 (n + 1) : ℝ))

end

end A107632.P14655080174171239819

/-! ## A107632.P7459799534258659168

`A107629(A248231(n+1)+A006599(n+1))`
-/

namespace A107632.P7459799534258659168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107629 (A248231 (n + 1) + A006599 (n + 1)).toNat

end

end A107632.P7459799534258659168

/-!
# A107633: Squares of the norms of Gaussian primes from A107632.

The programs for A107633, there is no canonical definition to state claims against.
-/

/-! ## A107633.P10113949247883471302

`A107630(A248231(n+1)+A006599(n+1))`
-/

namespace A107633.P10113949247883471302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107630 (A248231 (n + 1) + A006599 (n + 1)).toNat

end

end A107633.P10113949247883471302

/-!
# A107634: Integer multipliers m from A107632.

The programs for A107634, there is no canonical definition to state claims against.
-/

/-! ## A107634.P15911855314361201432

`round(A107632(n+1)/sqrt(A107633(n+1)))`
-/

namespace A107634.P15911855314361201432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A107632 (n + 1) : ℝ) / Real.sqrt (A107633 (n + 1) : ℝ))

end

end A107634.P15911855314361201432

/-!
# A107635: McKay-Thompson series of class 32a for the Monster group.

The programs for A107635, there is no canonical definition to state claims against.
-/

/-! ## A107635.P3878751206503299677

`(-1)^n*A022598(n)`
-/

namespace A107635.P3878751206503299677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A022598 n

end

end A107635.P3878751206503299677

/-! ## A107635.P10242048242730068079

`abs(A022598(n))`
-/

namespace A107635.P10242048242730068079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022598 n|

end

end A107635.P10242048242730068079

/-! ## A107635.P1132087524097098409

`A022598(n)*A033999(n)`
-/

namespace A107635.P1132087524097098409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022598 n * A033999 n

end

end A107635.P1132087524097098409

/-! ## A107635.P7614099653059965501

`gcd(A000038(n), A022598(n))`
-/

namespace A107635.P7614099653059965501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A022598 n)

end

end A107635.P7614099653059965501

/-! ## A107635.P8073591235992123766

`lcm(A020985(n), A022598(n))`
-/

namespace A107635.P8073591235992123766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A022598 n)

end

end A107635.P8073591235992123766

/-! ## A107635.P12222866613900244506

`A022598(n)*A138505(A006519(n+1))`
-/

namespace A107635.P12222866613900244506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022598 n * A138505 (A006519 (n + 1)).toNat

end

end A107635.P12222866613900244506

/-!
# A107636: Lesser prime in pair prime(k) +/ - k for some k.

The programs for A107636, there is no canonical definition to state claims against.
-/

/-! ## A107636.P10049848946575812214

`A000040(A064403(n+1))-A064403(n+1)`
-/

namespace A107636.P10049848946575812214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A064403 (n + 1)).toNat - A064403 (n + 1)

end

end A107636.P10049848946575812214

/-! ## A107636.P16099058967379177770

`A107637(n+1)-2*A064403(n+1)`
-/

namespace A107636.P16099058967379177770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107637 (n + 1) - 2 * A064403 (n + 1)

end

end A107636.P16099058967379177770

/-! ## A107636.P17499504183497596512

`A143794(n+1)-A064403(n+1)`
-/

namespace A107636.P17499504183497596512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143794 (n + 1) - A064403 (n + 1)

end

end A107636.P17499504183497596512

/-! ## A107636.P17271789874680641305

`2*A143794(n+1)-A107637(n+1)`
-/

namespace A107636.P17271789874680641305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A143794 (n + 1) - A107637 (n + 1)

end

end A107636.P17271789874680641305

/-! ## A107636.P15974010670770633682

`p?[A061067(n)-A064402(n+1)]`
-/

namespace A107636.P15974010670770633682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061067 n - A064402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107636.P15974010670770633682

/-! ## A107636.P3728097425353538341

`A031215(A064403(n+1)/2)-A064403(n+1)`
-/

namespace A107636.P3728097425353538341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (SequenceMachineLib.roundAway ((A064403 (n + 1) : ℚ) / 2)).toNat - A064403 (n + 1)

end

end A107636.P3728097425353538341

/-! ## A107636.P18187788394147843844

`A014689(A064403(n+1))`
-/

namespace A107636.P18187788394147843844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (A064403 (n + 1)).toNat

end

end A107636.P18187788394147843844

/-! ## A107636.P2287912005319754505

`p?[A014689(A064402(n+1))]`
-/

namespace A107636.P2287912005319754505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (A064402 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107636.P2287912005319754505

/-! ## A107636.P10467671323360261474

`∏{d}[A143794(n+1), #-A061395(#)]`
-/

namespace A107636.P10467671323360261474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, ((d : ℤ) - A061395 d)

end

end A107636.P10467671323360261474

/-!
# A107637: Larger prime in pair prime(k) +/ - k for some k.

The programs for A107637, there is no canonical definition to state claims against.
-/

/-! ## A107637.P8498989784109483592

`A000040(A064403(n+1))+A064403(n+1)`
-/

namespace A107637.P8498989784109483592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A064403 (n + 1)).toNat + A064403 (n + 1)

end

end A107637.P8498989784109483592

/-! ## A107637.P2331761164819935598

`A107636(n+1)+2*A064403(n+1)`
-/

namespace A107637.P2331761164819935598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107636 (n + 1) + 2 * A064403 (n + 1)

end

end A107637.P2331761164819935598

/-! ## A107637.P8920937997101282249

`A143794(n+1)+A064403(n+1)`
-/

namespace A107637.P8920937997101282249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143794 (n + 1) + A064403 (n + 1)

end

end A107637.P8920937997101282249

/-! ## A107637.P14806048659827875169

`2*A143794(n+1)-A107636(n+1)`
-/

namespace A107637.P14806048659827875169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A143794 (n + 1) - A107636 (n + 1)

end

end A107637.P14806048659827875169

/-! ## A107637.P294806000242597595

`p?[A227420(n+1)+A064269(n+1)]`
-/

namespace A107637.P294806000242597595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227420 (n + 1) + A064269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107637.P294806000242597595

/-! ## A107637.P7023865568112567827

`A064403(n+1)+A031215(A064403(n+1)/2)`
-/

namespace A107637.P7023865568112567827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064403 (n + 1) + A031215 (SequenceMachineLib.roundAway ((A064403 (n + 1) : ℚ) / 2)).toNat

end

end A107637.P7023865568112567827

/-! ## A107637.P952208720578813693

`A014688(A064403(n+1))`
-/

namespace A107637.P952208720578813693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (A064403 (n + 1)).toNat

end

end A107637.P952208720578813693

/-! ## A107637.P288464959463191848

`p?[A014688(A064269(n+1))]`
-/

namespace A107637.P288464959463191848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (A064269 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107637.P288464959463191848

/-! ## A107637.P7192847148041858604

`∏{d}[A143794(n+1), A061395(#)+#]`
-/

namespace A107637.P7192847148041858604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, (A061395 d + (d : ℤ))

end

end A107637.P7192847148041858604

/-!
# A107638: Irregular triangle read by rows: positions of 1's in the triangle generated by the morphism 1->12, 2->1.

The programs for A107638, the canonical program `A107638.P114650755750066729` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107638 has offset 1).

The definition of A107638 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7017 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A107638.P16215612831169348891

`filter[col(n), A096270(#)]`
-/

namespace A107638.P16215612831169348891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j) = 1) n)

end

end A107638.P16215612831169348891

namespace A107638

/-- `filter[col(n), A096270(#)]` -/
def P16215612831169348891.Spec : Prop :=
  ∀ n, (P16215612831169348891.a n : ℤ) = A107638 (n + 1)

end A107638

/-! ## A107638.P8523615933124127609

`filter[col(n)+1, A114986(#)]`
-/

namespace A107638.P8523615933124127609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A114986 (f1 j) = 1) n)

end

end A107638.P8523615933124127609

namespace A107638

/-- `filter[col(n)+1, A114986(#)]` -/
def P8523615933124127609.Spec : Prop :=
  ∀ n, (P8523615933124127609.a n : ℤ) = A107638 (n + 1)

end A107638

/-! ## A107638.P114650755750066729

`filter[A002260(n+1), A096270(#)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107638

/-- `filter[A002260(n+1), A096270(#)]` -/
def P114650755750066729.Spec : Prop :=
  ∀ n, P114650755750066729.a n = A107638 (n + 1)

theorem P114650755750066729.correct : P114650755750066729.Spec := by
  intro n
  simp only [A107638, Nat.add_sub_cancel]

end A107638

/-! ## A107638.P15616010540253738082

`filter[A002260(n+1), A114986(#)]`
-/

namespace A107638.P15616010540253738082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A114986 (f1 j).toNat = 1) n)

end

end A107638.P15616010540253738082

namespace A107638

/-- `filter[A002260(n+1), A114986(#)]` -/
def P15616010540253738082.Spec : Prop :=
  ∀ n, P15616010540253738082.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P11482618170790287497

`filter[A002262(n), A096270(#)]`
-/

namespace A107638.P11482618170790287497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j).toNat = 1) n)

end

end A107638.P11482618170790287497

namespace A107638

/-- `filter[A002262(n), A096270(#)]` -/
def P11482618170790287497.Spec : Prop :=
  ∀ n, P11482618170790287497.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P10462016118832047193

`filter[A048151(n+1), A096270(#)]`
-/

namespace A107638.P10462016118832047193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j).toNat = 1) n)

end

end A107638.P10462016118832047193

namespace A107638

/-- `filter[A048151(n+1), A096270(#)]` -/
def P10462016118832047193.Spec : Prop :=
  ∀ n, P10462016118832047193.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P6857242966681876113

`filter[A057555(2*n+1), A096270(#)]`
-/

namespace A107638.P6857242966681876113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j).toNat = 1) n)

end

end A107638.P6857242966681876113

namespace A107638

/-- `filter[A057555(2*n+1), A096270(#)]` -/
def P6857242966681876113.Spec : Prop :=
  ∀ n, P6857242966681876113.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P70023958297946102

`filter[A057555(2*n+1), A114986(#)]`
-/

namespace A107638.P70023958297946102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A114986 (f1 j).toNat = 1) n)

end

end A107638.P70023958297946102

namespace A107638

/-- `filter[A057555(2*n+1), A114986(#)]` -/
def P70023958297946102.Spec : Prop :=
  ∀ n, P70023958297946102.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P16367209509031551312

`filter[A097285(2*n+1), A096270(#)]`
-/

namespace A107638.P16367209509031551312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097285 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j).toNat = 1) n)

end

end A107638.P16367209509031551312

namespace A107638

/-- `filter[A097285(2*n+1), A096270(#)]` -/
def P16367209509031551312.Spec : Prop :=
  ∀ n, P16367209509031551312.a n = A107638 (n + 1)

end A107638

/-! ## A107638.P9880467643545839020

`filter[A097285(2*n+1), A114986(#)]`
-/

namespace A107638.P9880467643545839020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097285 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A114986 (f1 j).toNat = 1) n)

end

end A107638.P9880467643545839020

namespace A107638

/-- `filter[A097285(2*n+1), A114986(#)]` -/
def P9880467643545839020.Spec : Prop :=
  ∀ n, P9880467643545839020.a n = A107638 (n + 1)

end A107638

/-!
# A107640: Irregular triangle read by rows: positions of 2's in the triangle generated by the morphism 1->2, 2->3, 3->123 starting from 2.

The programs for A107640, there is no canonical definition to state claims against.
-/

/-! ## A107640.P3432439935951881054

`A191410(A111297(n))+A020650(n+1)`
-/

namespace A107640.P3432439935951881054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191410 (A111297 n).toNat + A020650 (n + 1)

end

end A107640.P3432439935951881054

/-! ## A107640.P17905491016045629852

`A268387(A108951(n+1))+A000120(A002326(n))`
-/

namespace A107640.P17905491016045629852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268387 (A108951 (n + 1)).toNat + A000120 (A002326 n).toNat

end

end A107640.P17905491016045629852

/-! ## A107640.P14608642248030235430

`A268387(A108951(n+1))+A001221(A318991(3*n+5))`
-/

namespace A107640.P14608642248030235430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268387 (A108951 (n + 1)).toNat + A001221 (A318991 (3 * n + 5)).toNat

end

end A107640.P14608642248030235430

/-!
# A107643: Numbers n such that the string 75n is prime.

The programs for A107643, there is no canonical definition to state claims against.
-/

/-! ## A107643.P13054943625840316460

`∩[A346991(n+1), A375740(n+1)]`
-/

namespace A107643.P13054943625840316460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375740 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107643.P13054943625840316460

/-! ## A107643.P1285095489143052202

`A028311(A231009(n+1))%A358886(n+1)`
-/

namespace A107643.P1285095489143052202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028311 (A231009 (n + 1)).toNat) (A358886 (n + 1))

end

end A107643.P1285095489143052202

/-!
# A107647: Euler's totient function applied to tribonacci numbers.

The programs for A107647, the canonical program `A107647.P4071914148309250893` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107647 has offset 2).

The definition of A107647 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107647.P4071914148309250893

`A000010(A000073(n+2))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A107647

/-- `A000010(A000073(n+2))` -/
def P4071914148309250893.Spec : Prop :=
  ∀ n, P4071914148309250893.a n = A107647 (n + 2)

theorem P4071914148309250893.correct : P4071914148309250893.Spec := by
  intro n
  simp only [A107647, Nat.add_sub_cancel]

end A107647

/-! ## A107647.P7814396377711655305

`A000010(Δ[2*a(n-1)-a(n-4)])` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A107647.P7814396377711655305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 4] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (n + 1) - f1 n).toNat

end

end A107647.P7814396377711655305

namespace A107647

/-- `A000010(Δ[2*a(n-1)-a(n-4)])` -/
def P7814396377711655305.Spec : Prop :=
  ∀ n, P7814396377711655305.a n = A107647 (n + 2)

end A107647

/-! ## A107647.P5823048189173013982

`A333698(A113842(n+2))`
-/

namespace A107647.P5823048189173013982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333698 (A113842 (n + 2)).toNat

end

end A107647.P5823048189173013982

namespace A107647

/-- `A333698(A113842(n+2))` -/
def P5823048189173013982.Spec : Prop :=
  ∀ n, P5823048189173013982.a n = A107647 (n + 2)

end A107647

/-!
# A107648: Numbers n such that (10^(2n+1)+63*10^n-1)/9 is prime.

The programs for A107648, there is no canonical definition to state claims against.
-/

/-! ## A107648.P8166556510434850913

`(A077791(n+1)-1)/2`
-/

namespace A107648.P8166556510434850913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077791 (n + 1) - 1 : ℚ) / 2

end

end A107648.P8166556510434850913

/-! ## A107648.P17985573062016626790

`floor(A077791(n+1)/2)`
-/

namespace A107648.P17985573062016626790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077791 (n + 1) : ℚ) / 2⌋

end

end A107648.P17985573062016626790

/-! ## A107648.P6475914928154457352

`A004524(A077791(n+1))`
-/

namespace A107648.P6475914928154457352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A077791 (n + 1)).toNat

end

end A107648.P6475914928154457352

/-! ## A107648.P9285111475048404205

`A001281(A077791(n+1)-1)`
-/

namespace A107648.P9285111475048404205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A077791 (n + 1) - 1).toNat

end

end A107648.P9285111475048404205

/-!
# A107649: Numbers n such that (10^(2n+1)+72*10^n-1)/9 is prime.

The programs for A107649, there is no canonical definition to state claims against.
-/

/-! ## A107649.P17291916922202205580

`(A077795(n+1)-1)/2`
-/

namespace A107649.P17291916922202205580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077795 (n + 1) - 1 : ℚ) / 2

end

end A107649.P17291916922202205580

/-! ## A107649.P13713608694990653943

`floor(A077795(n+1)/2)`
-/

namespace A107649.P13713608694990653943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077795 (n + 1) : ℚ) / 2⌋

end

end A107649.P13713608694990653943

/-! ## A107649.P6236163832230708549

`A014682(A077795(n+1)-1)`
-/

namespace A107649.P6236163832230708549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077795 (n + 1) - 1).toNat

end

end A107649.P6236163832230708549

/-! ## A107649.P7371234720450290334

`A273943(A077795(n+1)-1)`
-/

namespace A107649.P7371234720450290334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A077795 (n + 1) - 1).toNat

end

end A107649.P7371234720450290334

/-!
# A107650: Numbers n such that both numbers n/(d_1*d_2* ...*d_k) and n/(d_1+d_2+ ... +d_k) are prime, where d_1 d_2 ... d_k is the decimal expansion of n.

The programs for A107650, there is no canonical definition to state claims against.
-/

/-! ## A107650.P4897500941331574740

`∩[A034710(n+1), A001103(A188643(n+1))]`
-/

namespace A107650.P4897500941331574740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001103 (A188643 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107650.P4897500941331574740

/-! ## A107650.P13275938170455958746

`∩[A001103(n+1), A064158(A188643(n+1))]`
-/

namespace A107650.P13275938170455958746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064158 (A188643 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107650.P13275938170455958746

/-!
# A107653: Expansion of q / (chi(q) * chi(q^3))^6 in powers of q where chi() is a Ramanujan theta function.

The programs for A107653, there is no canonical definition to state claims against.
-/

/-! ## A107653.P18251346462649821330

`(-1)^n*A123653(n+1)`
-/

namespace A107653.P18251346462649821330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A123653 (n + 1)

end

end A107653.P18251346462649821330

/-! ## A107653.P16453539069641096010

`A123653(C(n+1, n))/(-1)^n`
-/

namespace A107653.P16453539069641096010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (Nat.choose (n + 1) n) : ℚ) / ((-1) ^ n : ℚ)

end

end A107653.P16453539069641096010

/-! ## A107653.P444179229301861242

`A123653(n+1)/A033999(n)`
-/

namespace A107653.P444179229301861242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A033999 n : ℚ)

end

end A107653.P444179229301861242

/-! ## A107653.P16198376980233818540

`A123653(n+1)/A009001(2*n)`
-/

namespace A107653.P16198376980233818540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A009001 (2 * n) : ℚ)

end

end A107653.P16198376980233818540

/-! ## A107653.P18212034577102099058

`A123653(n+1)/A056594(2*n)`
-/

namespace A107653.P18212034577102099058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A056594 (2 * n) : ℚ)

end

end A107653.P18212034577102099058

/-! ## A107653.P12710654971910704575

`A123653(n+1)/A121373(2-∑[(-1)^n])`
-/

namespace A107653.P12710654971910704575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A121373 (2 - ∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ)

end

end A107653.P12710654971910704575

/-! ## A107653.P404278089264814009

`A123653(n+1)/A037861(Δ[A004526(n)])`
-/

namespace A107653.P404278089264814009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A037861 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A107653.P404278089264814009

/-! ## A107653.P16247516199535193212

`A123653(n+1)/A008683(A006519(n²+1))`
-/

namespace A107653.P16247516199535193212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123653 (n + 1) : ℚ) / (A008683 (A006519 (n ^ 2 + 1)).toNat : ℚ)

end

end A107653.P16247516199535193212

/-!
# A107655: a(n) is the smallest number m greater than 1 such that phi(m) = d(m)^n, where d(m) is number of positive divisors of m; if there is no such m, a(n)=1.

The programs for A107655, there is no canonical definition to state claims against.
-/

/-! ## A107655.P8538559686304904619

`A049283(2^∑{d}[n+1, (n+1)*#%2])`
-/

namespace A107655.P8538559686304904619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (2 ^ (∑ d ∈ Nat.divisors (f1 n), (n + 1) * (d % 2)))

end

end A107655.P8538559686304904619

/-! ## A107655.P15045168915347629044

`A049417(∏{p}[2*(n+1), 2%#²]^∏{p}[n+1, gcd(n+1, #²)])`
-/

namespace A107655.P15045168915347629044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049417 ((∏ p ∈ Nat.primeFactors (f1 n), 2 % p ^ 2) ^ (∏ p ∈ Nat.primeFactors (f2 n), Nat.gcd (n + 1) (p ^ 2)))

end

end A107655.P15045168915347629044

/-!
# A107656: Numbers k such that prime(k) = d(k)*phi(k) + 1, where d(k) is number of positive divisors of k.

The programs for A107656, there is no canonical definition to state claims against.
-/

/-! ## A107656.P16086774708801287777

`A303779(n)+A023895(A330804(n))`
-/

namespace A107656.P16086774708801287777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303779 n + A023895 (A330804 n).toNat

end

end A107656.P16086774708801287777

/-!
# A107657: Coefficients of 12th root of theta series of lattice in A004046.

The programs for A107657, there is no canonical definition to state claims against.
-/

/-! ## A107657.P8988615592638550662

`A004046(n)/A095915(A259276(n))`
-/

namespace A107657.P8988615592638550662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004046 n : ℚ) / (A095915 (A259276 n).toNat : ℚ)

end

end A107657.P8988615592638550662

/-! ## A107657.P18243423602932226806

`A004046(n)/A107670(A329334(n))`
-/

namespace A107657.P18243423602932226806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004046 n : ℚ) / (A107670 (A329334 n).toNat : ℚ)

end

end A107657.P18243423602932226806

/-!
# A107658: Coefficients of 6th root of theta series of Coxeter-Todd lattice K_{12} (see A004010).

The programs for A107658, there is no canonical definition to state claims against.
-/

/-! ## A107658.P5859301093931873490

`A001725(n+5)*A305806(A089407(3*n))`
-/

namespace A107658.P5859301093931873490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001725 (n + 5) * A305806 (A089407 (3 * n)).toNat

end

end A107658.P5859301093931873490

/-!
# A107659: a(n) = Sum_{k=0..n} 2^max(k, n-k).

The programs for A107659, the canonical program `A107659.P15658173661236642775` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107659 has offset 0).

The definition of A107659 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A107659.anchor (n : ℕ) : (A107659 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ (max (k : ℤ) ((n : ℤ) - (k : ℤ)) : ℤ)` in `Proof.A107.A107659`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A107659.P15658173661236642775

`∑{#}[n, 2^max(#, n-#)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A107659

/-- `∑{#}[n, 2^max(#, n-#)]` -/
def P15658173661236642775.Spec : Prop :=
  ∀ n, P15658173661236642775.a n = (A107659 n : ℚ)

end A107659

/-! ## A107659.P293517763614589938

`2^(n+2)-(2+(n+1)%2)*2^floor((n+1)/2)`
-/

namespace A107659.P293517763614589938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℚ) - ((2 + (n + 1) % 2 : ℕ) : ℚ) * (2 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ)

end

end A107659.P293517763614589938

namespace A107659

/-- `2^(n+2)-(2+(n+1)%2)*2^floor((n+1)/2)` -/
def P293517763614589938.Spec : Prop :=
  ∀ n, P293517763614589938.a n = (A107659 n : ℚ)

end A107659

/-! ## A107659.P9626077369014256634

`2*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A107659.P9626077369014256634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3)

end

end A107659.P9626077369014256634

namespace A107659

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P9626077369014256634.Spec : Prop :=
  ∀ n, P9626077369014256634.a n = A107659 n

end A107659

/-! ## A107659.P18266281069295770413

`ogf((1+2x)/(1-2x-2x^2+4x^3))`
-/

namespace A107659.P18266281069295770413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -2, -2, 4] n

end

end A107659.P18266281069295770413

namespace A107659

/-- `ogf((1+2x)/(1-2x-2x^2+4x^3))` -/
def P18266281069295770413.Spec : Prop :=
  ∀ n, P18266281069295770413.a n = A107659 n

end A107659

/-! ## A107659.P12108313293761128772

`2*(a(n-2)+2^n)` with `a(0)=1, a(1)=4`
-/

namespace A107659.P12108313293761128772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * (a (n - 2) + 2 ^ n)

end

end A107659.P12108313293761128772

namespace A107659

/-- `2*(a(n-2)+2^n)` -/
def P12108313293761128772.Spec : Prop :=
  ∀ n, (P12108313293761128772.a n : ℤ) = A107659 n

end A107659

/-! ## A107659.P18122944582376028832

`∑[or(2*a(n-2), 2^n)]` with `a(0)=1, a(1)=3`
-/

namespace A107659.P18122944582376028832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  Nat.lor (2 * f1 (n - 2)) (2 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107659.P18122944582376028832

namespace A107659

/-- `∑[or(2*a(n-2), 2^n)]` -/
def P18122944582376028832.Spec : Prop :=
  ∀ n, (P18122944582376028832.a n : ℤ) = A107659 n

end A107659

/-! ## A107659.P11750131610772395285

`∑[2^(n+1)-2^floor(n/2)]`
-/

namespace A107659.P11750131610772395285
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℚ) - (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107659.P11750131610772395285

namespace A107659

/-- `∑[2^(n+1)-2^floor(n/2)]` -/
def P11750131610772395285.Spec : Prop :=
  ∀ n, P11750131610772395285.a n = (A107659 n : ℚ)

end A107659

/-! ## A107659.P7802540816191220974

`a(n-2)+a(n-2)+2^(n+1)` with `a(0)=1, a(1)=4`
-/

namespace A107659.P7802540816191220974
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) + (a (n - 2) + 2 ^ (n + 1))

end

end A107659.P7802540816191220974

namespace A107659

/-- `a(n-2)+a(n-2)+2^(n+1)` -/
def P7802540816191220974.Spec : Prop :=
  ∀ n, (P7802540816191220974.a n : ℤ) = A107659 n

end A107659

/-! ## A107659.P5315952303740222540

`floor(2*(a(n-1)+gcd(a(n-1), a(n-2))))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A107659.P5315952303740222540
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * (a (n - 1) + Nat.gcd (a (n - 1)) (a (n - 2)))

end

end A107659.P5315952303740222540

namespace A107659

/-- `floor(2*(a(n-1)+gcd(a(n-1), a(n-2))))` -/
def P5315952303740222540.Spec : Prop :=
  ∀ n, (P5315952303740222540.a n : ℤ) = A107659 n

end A107659

/-! ## A107659.P13233695978123388287

`2^(n+2)-A063759(n+1)`
-/

namespace A107659.P13233695978123388287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A063759 (n + 1)

end

end A107659.P13233695978123388287

namespace A107659

/-- `2^(n+2)-A063759(n+1)` -/
def P13233695978123388287.Spec : Prop :=
  ∀ n, P13233695978123388287.a n = A107659 n

end A107659

/-! ## A107659.P9023603418930550793

`2^(n+2)-A163978(n+1)`
-/

namespace A107659.P9023603418930550793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A163978 (n + 1)

end

end A107659.P9023603418930550793

namespace A107659

/-- `2^(n+2)-A163978(n+1)` -/
def P9023603418930550793.Spec : Prop :=
  ∀ n, P9023603418930550793.a n = A107659 n

end A107659

/-! ## A107659.P469400491918918476

`2^(n+2)-A164090(n+2)`
-/

namespace A107659.P469400491918918476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A164090 (n + 2)

end

end A107659.P469400491918918476

namespace A107659

/-- `2^(n+2)-A164090(n+2)` -/
def P469400491918918476.Spec : Prop :=
  ∀ n, P469400491918918476.a n = A107659 n

end A107659

/-! ## A107659.P17307415798664382825

`2^(n+2)-A029744(n+3)`
-/

namespace A107659.P17307415798664382825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A029744 (n + 3)

end

end A107659.P17307415798664382825

namespace A107659

/-- `2^(n+2)-A029744(n+3)` -/
def P17307415798664382825.Spec : Prop :=
  ∀ n, P17307415798664382825.a n = A107659 n

end A107659

/-! ## A107659.P12887922128236490053

`A060546(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A107659.P12887922128236490053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A060546 n + 2 * a (n - 1)

end

end A107659.P12887922128236490053

namespace A107659

/-- `A060546(n)+2*a(n-1)` -/
def P12887922128236490053.Spec : Prop :=
  ∀ n, P12887922128236490053.a n = A107659 n

end A107659

/-! ## A107659.P7488562816854182547

`A016116(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A107659.P7488562816854182547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016116 (n + 1) + 2 * a (n - 1)

end

end A107659.P7488562816854182547

namespace A107659

/-- `A016116(n+1)+2*a(n-1)` -/
def P7488562816854182547.Spec : Prop :=
  ∀ n, P7488562816854182547.a n = A107659 n

end A107659

/-! ## A107659.P2084140297028808908

`A033484(n)+A027556(n)`
-/

namespace A107659.P2084140297028808908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n + A027556 n

end

end A107659.P2084140297028808908

namespace A107659

/-- `A033484(n)+A027556(n)` -/
def P2084140297028808908.Spec : Prop :=
  ∀ n, P2084140297028808908.a n = A107659 n

end A107659

/-! ## A107659.P4954768410649012462

`A395108(n)+A000225(n)`
-/

namespace A107659.P4954768410649012462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395108 n + A000225 n

end

end A107659.P4954768410649012462

namespace A107659

/-- `A395108(n)+A000225(n)` -/
def P4954768410649012462.Spec : Prop :=
  ∀ n, P4954768410649012462.a n = A107659 n

end A107659

/-! ## A107659.P7442327814119226515

`A295735(n)+A175661(n)`
-/

namespace A107659.P7442327814119226515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A175661 n

end

end A107659.P7442327814119226515

namespace A107659

/-- `A295735(n)+A175661(n)` -/
def P7442327814119226515.Spec : Prop :=
  ∀ n, P7442327814119226515.a n = A107659 n

end A107659

/-! ## A107659.P7719005123252279408

`A233411(n+1)+A122746(n)`
-/

namespace A107659.P7719005123252279408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233411 (n + 1) + A122746 n

end

end A107659.P7719005123252279408

namespace A107659

/-- `A233411(n+1)+A122746(n)` -/
def P7719005123252279408.Spec : Prop :=
  ∀ n, P7719005123252279408.a n = A107659 n

end A107659

/-! ## A107659.P2813692804590201102

`A297619(n+1)+A143095(n)`
-/

namespace A107659.P2813692804590201102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297619 (n + 1) + A143095 n

end

end A107659.P2813692804590201102

namespace A107659

/-- `A297619(n+1)+A143095(n)` -/
def P2813692804590201102.Spec : Prop :=
  ∀ n, P2813692804590201102.a n = A107659 n

end A107659

/-!
# A107660: Sum 3^max(k,n-k),k=0..n.

The programs for A107660, the canonical program `A107660.P5646677120306872602` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107660 has offset 0).

The definition of A107660 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107660.P8239053217489204190

`ogf((1+3x)/(1-3x-3x^2+9x^3))`
-/

namespace A107660.P8239053217489204190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, -3, 9] n

end

end A107660.P8239053217489204190

namespace A107660

/-- `ogf((1+3x)/(1-3x-3x^2+9x^3))` -/
def P8239053217489204190.Spec : Prop :=
  ∀ n, P8239053217489204190.a n = A107660 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8239053217489204190.correct : P8239053217489204190.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A107660, Nat.add_sub_cancel, A107660.P8239053217489204190.a, A107660.P5646677120306872602.a, A167993, A167993.P5991641104029034736.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, -3, -3, 9] [1] [1, -3, -3, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -3, -3, 9] [1] [1, -3, -3, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, -3, -3, 9] [1] [1, -3, -3, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A107660

/-! ## A107660.P5646677120306872602

`A167993(n+2)+3*A167993(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107660

/-- `A167993(n+2)+3*A167993(n+1)` -/
def P5646677120306872602.Spec : Prop :=
  ∀ n, P5646677120306872602.a n = A107660 n

theorem P5646677120306872602.correct : P5646677120306872602.Spec := by
  intro n
  simp only [A107660]

end A107660

/-! ## A107660.P14482464528157192122

`∑[Δ[3^n]-3^floor(n/2)]`
-/

namespace A107660.P14482464528157192122
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) - (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107660.P14482464528157192122

namespace A107660

/-- `∑[Δ[3^n]-3^floor(n/2)]` -/
def P14482464528157192122.Spec : Prop :=
  ∀ n, P14482464528157192122.a n = (A107660 n : ℚ)

end A107660

/-! ## A107660.P14556431639637419839

`3*(a(n-1)+gcd(a(n-1), a(n-2)))` with `a(0)=1, a(1)=6`
-/

namespace A107660.P14556431639637419839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * (a (n - 1) + Nat.gcd (a (n - 1)) (a (n - 2)))

end

end A107660.P14556431639637419839

namespace A107660

/-- `3*(a(n-1)+gcd(a(n-1), a(n-2)))` -/
def P14556431639637419839.Spec : Prop :=
  ∀ n, (P14556431639637419839.a n : ℤ) = A107660 n

end A107660

/-! ## A107660.P12456830588832287561

`∑[3*a(n-1)]-(∏[3/a(n-1)]-1)` with `a(0)=2`
-/

namespace A107660.P12456830588832287561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * f1 (n - 1)

def f2 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f2 =>
  3 / f2 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (∏ j ∈ Finset.range (n + 1), f2 j - 1)

end

end A107660.P12456830588832287561

namespace A107660

/-- `∑[3*a(n-1)]-(∏[3/a(n-1)]-1)` -/
def P12456830588832287561.Spec : Prop :=
  ∀ n, P12456830588832287561.a n = (A107660 n : ℚ)

end A107660

/-! ## A107660.P4463204139420709836

`A032096(n+2)-2`
-/

namespace A107660.P4463204139420709836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032096 (n + 2) - 2

end

end A107660.P4463204139420709836

namespace A107660

/-- `A032096(n+2)-2` -/
def P4463204139420709836.Spec : Prop :=
  ∀ n, P4463204139420709836.a n = A107660 n

end A107660

/-! ## A107660.P4681849722673491210

`2*∑[A255442(n)/2]`
-/

namespace A107660.P4681849722673491210
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255442 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A107660.P4681849722673491210

namespace A107660

/-- `2*∑[A255442(n)/2]` -/
def P4681849722673491210.Spec : Prop :=
  ∀ n, P4681849722673491210.a n = (A107660 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4681849722673491210.correct : P4681849722673491210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P4681849722673491210.f1, A107660.P4681849722673491210.a, A107660.P5646677120306872602.a] [A167993, A167993.P5991641104029034736.a, A255442, A255442.P2349189798211441979.a]

end A107660

/-! ## A107660.P8307282954219451486

`3^(n+1)-A038754(n+1)`
-/

namespace A107660.P8307282954219451486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) - A038754 (n + 1)

end

end A107660.P8307282954219451486

namespace A107660

/-- `3^(n+1)-A038754(n+1)` -/
def P8307282954219451486.Spec : Prop :=
  ∀ n, P8307282954219451486.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8307282954219451486.correct : P8307282954219451486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P8307282954219451486.a, A107660.P5646677120306872602.a] [A038754, A038754.P7116722868587840909.a, A167993, A167993.P5991641104029034736.a]

end A107660

/-! ## A107660.P10298711144216241413

`3^(n+1)-A182522(n+2)`
-/

namespace A107660.P10298711144216241413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) - A182522 (n + 2)

end

end A107660.P10298711144216241413

namespace A107660

/-- `3^(n+1)-A182522(n+2)` -/
def P10298711144216241413.Spec : Prop :=
  ∀ n, P10298711144216241413.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10298711144216241413.correct : P10298711144216241413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P10298711144216241413.a, A107660.P5646677120306872602.a] [A167993, A167993.P5991641104029034736.a, A182522, A182522.P14682687547002529594.a]

end A107660

/-! ## A107660.P1561463060534578124

`A056449(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A107660.P1561463060534578124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056449 n + 3 * a (n - 1)

end

end A107660.P1561463060534578124

namespace A107660

/-- `A056449(n)+3*a(n-1)` -/
def P1561463060534578124.Spec : Prop :=
  ∀ n, P1561463060534578124.a n = A107660 n

end A107660

/-! ## A107660.P14077650149477060172

`Δ[A067771(n)-A087503(n)]`
-/

namespace A107660.P14077650149477060172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067771 n - A087503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A107660.P14077650149477060172

namespace A107660

/-- `Δ[A067771(n)-A087503(n)]` -/
def P14077650149477060172.Spec : Prop :=
  ∀ n, P14077650149477060172.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14077650149477060172.correct : P14077650149477060172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P14077650149477060172.f1, A107660.P14077650149477060172.a, A107660.P5646677120306872602.a] [A067771, A067771.P15536293959813524838.a, A087503, A087503.P3873896618433352477.a, A167993, A167993.P5991641104029034736.a]

end A107660

/-! ## A107660.P14834247365514336594

`A254006(n)+A242278(n+1)`
-/

namespace A107660.P14834247365514336594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 n + A242278 (n + 1)

end

end A107660.P14834247365514336594

namespace A107660

/-- `A254006(n)+A242278(n+1)` -/
def P14834247365514336594.Spec : Prop :=
  ∀ n, P14834247365514336594.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14834247365514336594.correct : P14834247365514336594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P14834247365514336594.a, A107660.P5646677120306872602.a] [A167993, A167993.P5991641104029034736.a, A242278, A242278.P1128140246244468018.a, A254006, A254006.P8582869198979241148.a]

end A107660

/-! ## A107660.P4972962156890164043

`A122006(n+3)-A056449(n)`
-/

namespace A107660.P4972962156890164043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122006 (n + 3) - A056449 n

end

end A107660.P4972962156890164043

namespace A107660

/-- `A122006(n+3)-A056449(n)` -/
def P4972962156890164043.Spec : Prop :=
  ∀ n, P4972962156890164043.a n = A107660 n

end A107660

/-! ## A107660.P3593783406355934154

`Δ[A029858(n+1)-A087503(n)]`
-/

namespace A107660.P3593783406355934154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029858 (n + 1) - A087503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A107660.P3593783406355934154

namespace A107660

/-- `Δ[A029858(n+1)-A087503(n)]` -/
def P3593783406355934154.Spec : Prop :=
  ∀ n, P3593783406355934154.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3593783406355934154.correct : P3593783406355934154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P3593783406355934154.f1, A107660.P3593783406355934154.a, A107660.P5646677120306872602.a] [A029858, A029858.P4049020238019730915.a, A087503, A087503.P3873896618433352477.a, A167993, A167993.P5991641104029034736.a]

end A107660

/-! ## A107660.P5430225128900299045

`A167762(n+1)+A001047(n+1)`
-/

namespace A107660.P5430225128900299045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 (n + 1) + A001047 (n + 1)

end

end A107660.P5430225128900299045

namespace A107660

/-- `A167762(n+1)+A001047(n+1)` -/
def P5430225128900299045.Spec : Prop :=
  ∀ n, P5430225128900299045.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5430225128900299045.correct : P5430225128900299045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P5430225128900299045.a, A107660.P5646677120306872602.a] [A001047, A001047.P13659031121335709313.a, A167762, A167762.P16084922370431159347.a, A167993, A167993.P5991641104029034736.a]

end A107660

/-! ## A107660.P16152172688861443090

`A024023(n+1)-A062318(n+2)`
-/

namespace A107660.P16152172688861443090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (n + 1) - A062318 (n + 2)

end

end A107660.P16152172688861443090

namespace A107660

/-- `A024023(n+1)-A062318(n+2)` -/
def P16152172688861443090.Spec : Prop :=
  ∀ n, P16152172688861443090.a n = A107660 n

end A107660

/-! ## A107660.P10490987372649208198

`A122006(n+3)-A108411(n+1)`
-/

namespace A107660.P10490987372649208198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122006 (n + 3) - A108411 (n + 1)

end

end A107660.P10490987372649208198

namespace A107660

/-- `A122006(n+3)-A108411(n+1)` -/
def P10490987372649208198.Spec : Prop :=
  ∀ n, P10490987372649208198.a n = A107660 n

end A107660

/-! ## A107660.P18385637823325642866

`A024023(n+1)+1-A038754(n+1)`
-/

namespace A107660.P18385637823325642866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (n + 1) + (1 - A038754 (n + 1))

end

end A107660.P18385637823325642866

namespace A107660

/-- `A024023(n+1)+1-A038754(n+1)` -/
def P18385637823325642866.Spec : Prop :=
  ∀ n, P18385637823325642866.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18385637823325642866.correct : P18385637823325642866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P18385637823325642866.a, A107660.P5646677120306872602.a] [A024023, A024023.P3457506902639293536.a, A038754, A038754.P7116722868587840909.a, A167993, A167993.P5991641104029034736.a]

end A107660

/-! ## A107660.P6928418396277923862

`A000244(n+1)-(A062318(n+2)+1)`
-/

namespace A107660.P6928418396277923862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 1) - (A062318 (n + 2) + 1)

end

end A107660.P6928418396277923862

namespace A107660

/-- `A000244(n+1)-(A062318(n+2)+1)` -/
def P6928418396277923862.Spec : Prop :=
  ∀ n, P6928418396277923862.a n = A107660 n

end A107660

/-! ## A107660.P7870230192829403506

`A168607(n+1)-(A038754(n+1)+2)`
-/

namespace A107660.P7870230192829403506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168607 (n + 1) - (A038754 (n + 1) + 2)

end

end A107660.P7870230192829403506

namespace A107660

/-- `A168607(n+1)-(A038754(n+1)+2)` -/
def P7870230192829403506.Spec : Prop :=
  ∀ n, P7870230192829403506.a n = A107660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7870230192829403506.correct : P7870230192829403506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107660] [A107660.P7870230192829403506.a, A107660.P5646677120306872602.a] [A038754, A038754.P7116722868587840909.a, A167993, A167993.P5991641104029034736.a, A168607, A168607.P9034026260611557504.a]

end A107660

/-!
# A107661: Array read by antidiagonals: T(n,m) = Sum m^max(k,n-k),k=0..n.

The programs for A107661, there is no canonical definition to state claims against.
-/

/-! ## A107661.P9652132278031427507

`A183063(A199407(n+1))+A172431(n+1)`
-/

namespace A107661.P9652132278031427507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (A199407 (n + 1)).toNat + A172431 (n + 1)

end

end A107661.P9652132278031427507

/-! ## A107661.P488238318206450108

`A172431(n+1)+A010893(A200469(n+1))²`
-/

namespace A107661.P488238318206450108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172431 (n + 1) + A010893 ((A200469 (n + 1)).toNat + 13) ^ 2

end

end A107661.P488238318206450108

/-! ## A107661.P7221861557937687492

`A108611(A265656(n+1))+A103406(n)`
-/

namespace A107661.P7221861557937687492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A265656 (n + 1)).toNat + A103406 n

end

end A107661.P7221861557937687492

/-! ## A107661.P3095530336505411964

`A324088(A008313(n))+A172431(n+1)`
-/

namespace A107661.P3095530336505411964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324088 (A008313 n).toNat + A172431 (n + 1)

end

end A107661.P3095530336505411964

/-!
# A107662: -n is the discriminant of cubic polynomials irreducible over Zp for primes p represented by only one binary quadratic form.

The programs for A107662, there is no canonical definition to state claims against.
-/

/-! ## A107662.P13493212370970592967

`filter[A328825(n+1), A344880(#)]`
-/

namespace A107662.P13493212370970592967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328825 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A344880 (f1 j).toNat = 1) n)

end

end A107662.P13493212370970592967

/-! ## A107662.P3317405743572456079

`∩[A328825(n+1), A329780(n+1)]`
-/

namespace A107662.P3317405743572456079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107662.P3317405743572456079

/-! ## A107662.P8344748728579013580

`∩[A328825(n+1), A344000(n+1)]`
-/

namespace A107662.P8344748728579013580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344000 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107662.P8344748728579013580

/-! ## A107662.P10387169824422830038

`∪[A006203(n+1), A328825(A308017(n+2))]`
-/

namespace A107662.P10387169824422830038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328825 (A308017 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A107662.P10387169824422830038

/-! ## A107662.P12620452791760073089

`A328825(lt[A051953(3*n+4), A368254(2*n+1)])`
-/

namespace A107662.P12620452791760073089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368254 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328825 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A107662.P12620452791760073089

/-!
# A107663: a(2n) = 2*4^n-1, a(2n+1) = (2^(n+1)+1)^2; interlaces A083420 with A028400.

The programs for A107663, the canonical program `A107663.P12342641939852836958` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107663 has offset 0).

The definition of A107663 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107663.P5688882673041048726

`ogf((1+8x-6x^2-16x^3)/(1-x-4x^2+2x^3+4x^4))`
-/

namespace A107663.P5688882673041048726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -6, -16] [1, -1, -4, 2, 4] n

end

end A107663.P5688882673041048726

namespace A107663

/-- `ogf((1+8x-6x^2-16x^3)/(1-x-4x^2+2x^3+4x^4))` -/
def P5688882673041048726.Spec : Prop :=
  ∀ n, P5688882673041048726.a n = A107663 n

end A107663

/-! ## A107663.P12342641939852836958

`(-1)^(1+n)+2^(1+n)+2^((1+n)/2)*(1+(-1)^(1+n))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A107663

/-- `(-1)^(1+n)+2^(1+n)+2^((1+n)/2)*(1+(-1)^(1+n))` -/
def P12342641939852836958.Spec : Prop :=
  ∀ n, P12342641939852836958.a n = (A107663 n : ℝ)

end A107663

/-! ## A107663.P17051823527968011348

`a(n-1)+4*a(n-2)-2*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=9, a(2)=7, a(3)=25`
-/

namespace A107663.P17051823527968011348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 7, 25] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 2 * a (n - 3) - 4 * a (n - 4)

end

end A107663.P17051823527968011348

namespace A107663

/-- `a(n-1)+4*a(n-2)-2*a(n-3)-4*a(n-4)` -/
def P17051823527968011348.Spec : Prop :=
  ∀ n, P17051823527968011348.a n = A107663 n

end A107663

/-! ## A107663.P12246347005392378229

`A126646(n)/A085903(n+1)*A126646(n)`
-/

namespace A107663.P12246347005392378229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126646 n : ℚ) / (A085903 (n + 1) : ℚ) * (A126646 n : ℚ)

end

end A107663.P12246347005392378229

namespace A107663

/-- `A126646(n)/A085903(n+1)*A126646(n)` -/
def P12246347005392378229.Spec : Prop :=
  ∀ n, P12246347005392378229.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P16375577925266476305

`A000225(n+1)/A085903(n+1)*A000225(n+1)`
-/

namespace A107663.P16375577925266476305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 (n + 1) : ℚ) / (A085903 (n + 1) : ℚ) * (A000225 (n + 1) : ℚ)

end

end A107663.P16375577925266476305

namespace A107663

/-- `A000225(n+1)/A085903(n+1)*A000225(n+1)` -/
def P16375577925266476305.Spec : Prop :=
  ∀ n, P16375577925266476305.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P7051176685055851254

`Δ[(2^ceil(n/2)+1)*A261723(n+1)]`
-/

namespace A107663.P7051176685055851254
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ) + 1) * (A261723 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A107663.P7051176685055851254

namespace A107663

/-- `Δ[(2^ceil(n/2)+1)*A261723(n+1)]` -/
def P7051176685055851254.Spec : Prop :=
  ∀ n, P7051176685055851254.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P2931173823246759701

`A126646(n)²/A085903(n+1)`
-/

namespace A107663.P2931173823246759701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126646 n ^ 2 : ℚ) / (A085903 (n + 1) : ℚ)

end

end A107663.P2931173823246759701

namespace A107663

/-- `A126646(n)²/A085903(n+1)` -/
def P2931173823246759701.Spec : Prop :=
  ∀ n, P2931173823246759701.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P14099591717701830492

`∑[A165665(n)]/A085903(n+1)`
-/

namespace A107663.P14099591717701830492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165665 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A085903 (n + 1) : ℚ)

end

end A107663.P14099591717701830492

namespace A107663

/-- `∑[A165665(n)]/A085903(n+1)` -/
def P14099591717701830492.Spec : Prop :=
  ∀ n, P14099591717701830492.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P8896666158306459152

`A060867(n+1)/A085903(n+1)`
-/

namespace A107663.P8896666158306459152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060867 (n + 1) : ℚ) / (A085903 (n + 1) : ℚ)

end

end A107663.P8896666158306459152

namespace A107663

/-- `A060867(n+1)/A085903(n+1)` -/
def P8896666158306459152.Spec : Prop :=
  ∀ n, P8896666158306459152.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P7546559469199117388

`A276918(2*n)/A085903(n+1)`
-/

namespace A107663.P7546559469199117388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276918 (2 * n) : ℚ) / (A085903 (n + 1) : ℚ)

end

end A107663.P7546559469199117388

namespace A107663

/-- `A276918(2*n)/A085903(n+1)` -/
def P7546559469199117388.Spec : Prop :=
  ∀ n, P7546559469199117388.a n = (A107663 n : ℚ)

end A107663

/-! ## A107663.P14249496281523121636

`A085903(2*(n+1))/A085903(n+1)`
-/

namespace A107663.P14249496281523121636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085903 (2 * (n + 1)) : ℚ) / (A085903 (n + 1) : ℚ)

end

end A107663.P14249496281523121636

namespace A107663

/-- `A085903(2*(n+1))/A085903(n+1)` -/
def P14249496281523121636.Spec : Prop :=
  ∀ n, P14249496281523121636.a n = (A107663 n : ℚ)

end A107663

/-!
# A107664: The first member p of a triple (p,q,r) of consecutive primes such that a solution to p/q < r/s < q/r or p/q > r/s > q/r with s prime exists.

The programs for A107664, there is no canonical definition to state claims against.
-/

/-! ## A107664.P486059592322208446

`p?[record[A257793(A097449(n+1))]]`
-/

namespace A107664.P486059592322208446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257793 (A097449 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107664.P486059592322208446

/-! ## A107664.P10760779329972293466

`p?[∑[A103817(A035877(n))]]`
-/

namespace A107664.P10760779329972293466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103817 (A035877 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107664.P10760779329972293466

/-! ## A107664.P17405365193734780533

`eq[A016515(n+1), A319916(n)]`
-/

namespace A107664.P17405365193734780533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319916 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A107664.P17405365193734780533

/-!
# A107665: Numbers with semiprime digits (digits 4, 6, 9 only).

The programs for A107665, there is no canonical definition to state claims against.
-/

/-! ## A107665.P5126634006223951283

`A048379(A007932(n+1))+A046034(A023705(n+1))`
-/

namespace A107665.P5126634006223951283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048379 (A007932 (n + 1)).toNat + A046034 (A023705 (n + 1)).toNat

end

end A107665.P5126634006223951283

/-! ## A107665.P15448351622233482343

`record[A004183(A029581(n+1))]`
-/

namespace A107665.P15448351622233482343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004183 (A029581 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107665.P15448351622233482343

/-! ## A107665.P12358226702811863771

`record[A222254(A202262(1+n))]`
-/

namespace A107665.P12358226702811863771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 (A202262 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107665.P12358226702811863771

/-! ## A107665.P10043642957396998106

`A222234(3*A007932(n+1))`
-/

namespace A107665.P10043642957396998106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222234 (3 * A007932 (n + 1)).toNat

end

end A107665.P10043642957396998106

/-! ## A107665.P3321482387133855

`∩[A029581(n+1), A039119(n+1)]`
-/

namespace A107665.P3321482387133855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P3321482387133855

/-! ## A107665.P9718362518746693152

`∩[A029581(n+1), A039126(n+1)]`
-/

namespace A107665.P9718362518746693152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P9718362518746693152

/-! ## A107665.P3544695106621354358

`∩[A029581(n+1), A039133(n+1)]`
-/

namespace A107665.P3544695106621354358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P3544695106621354358

/-! ## A107665.P15041230310334684119

`∩[A029581(n+1), A039139(n+1)]`
-/

namespace A107665.P15041230310334684119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P15041230310334684119

/-! ## A107665.P8767360974351901394

`∩[A029581(n+1), A039148(n+1)]`
-/

namespace A107665.P8767360974351901394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P8767360974351901394

/-! ## A107665.P1123644052798660449

`∩[A029581(n+1), A039153(n+1)]`
-/

namespace A107665.P1123644052798660449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P1123644052798660449

/-! ## A107665.P1442473982673013028

`∩[A029581(n+1), A052421(n+1)]`
-/

namespace A107665.P1442473982673013028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107665.P1442473982673013028

/-! ## A107665.P1652393493152157709

`record[A222217(A029581(A020915(n)))]`
-/

namespace A107665.P1652393493152157709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222217 (A029581 (A020915 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107665.P1652393493152157709

/-!
# A107666: Primes having only {4, 6, 9} as digits.

The programs for A107666, there is no canonical definition to state claims against.
-/

/-! ## A107666.P9930641002671804654

`∩[A051416(n+1), A386073(n+1)]`
-/

namespace A107666.P9930641002671804654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P9930641002671804654

/-! ## A107666.P1165093368407739766

`∩[A051416(n+1), A386189(n+1)]`
-/

namespace A107666.P1165093368407739766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P1165093368407739766

/-! ## A107666.P11796676133591286142

`∩[A386073(n+1), A386189(n+1)]`
-/

namespace A107666.P11796676133591286142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P11796676133591286142

/-! ## A107666.P12566650959519616694

`∩[A051416(n+1), A386156(n+1)]`
-/

namespace A107666.P12566650959519616694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386156 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P12566650959519616694

/-! ## A107666.P12281321493288400610

`∩[A386073(n+1), A386156(n+1)]`
-/

namespace A107666.P12281321493288400610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386156 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P12281321493288400610

/-! ## A107666.P14099432402311315275

`∩[A386156(n+1), A386189(n+1)]`
-/

namespace A107666.P14099432402311315275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P14099432402311315275

/-! ## A107666.P4670807160160931141

`∩[A051416(n+1), A386194(n+1)]`
-/

namespace A107666.P4670807160160931141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P4670807160160931141

/-! ## A107666.P3746690158941369073

`∩[A386073(n+1), A386194(n+1)]`
-/

namespace A107666.P3746690158941369073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P3746690158941369073

/-! ## A107666.P8460879808692527909

`∩[A386156(n+1), A386194(n+1)]`
-/

namespace A107666.P8460879808692527909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P8460879808692527909

/-! ## A107666.P17379836917031465677

`∩[A386189(n+1), A386194(n+1)]`
-/

namespace A107666.P17379836917031465677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386189 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P17379836917031465677

/-! ## A107666.P5669127279202530231

`∩[A051416(n+1), A107665(n+1)]`
-/

namespace A107666.P5669127279202530231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P5669127279202530231

/-! ## A107666.P16764099308915658254

`∩[A107665(n+1), A386073(n+1)]`
-/

namespace A107666.P16764099308915658254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P16764099308915658254

/-! ## A107666.P18151052270713169743

`∩[A107665(n+1), A386156(n+1)]`
-/

namespace A107666.P18151052270713169743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386156 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P18151052270713169743

/-! ## A107666.P11056666533337496961

`∩[A107665(n+1), A386189(n+1)]`
-/

namespace A107666.P11056666533337496961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P11056666533337496961

/-! ## A107666.P3934976016516882416

`∩[A107665(n+1), A386194(n+1)]`
-/

namespace A107666.P3934976016516882416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P3934976016516882416

/-! ## A107666.P915039389791071375

`∩[A051416(n+1), A386125(n+1)]`
-/

namespace A107666.P915039389791071375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P915039389791071375

/-! ## A107666.P604593812563900620

`∩[A051416(n+1), A386175(n+1)]`
-/

namespace A107666.P604593812563900620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P604593812563900620

/-! ## A107666.P13567685075505696379

`∩[A107665(n+1), A386125(n+1)]`
-/

namespace A107666.P13567685075505696379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P13567685075505696379

/-! ## A107666.P5343308880458034437

`∩[A107665(n+1), A386175(n+1)]`
-/

namespace A107666.P5343308880458034437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P5343308880458034437

/-! ## A107666.P17564451064619066178

`∩[A386073(n+1), A386125(n+1)]`
-/

namespace A107666.P17564451064619066178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107666.P17564451064619066178

/-!
# A107668: Column 0 of triangle A107667.

The programs for A107668, there is no canonical definition to state claims against.
-/

/-! ## A107668.P4459243550163372205

`(n+1)²*A107669(n)`
-/

namespace A107668.P4459243550163372205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A107669 n

end

end A107668.P4459243550163372205

/-! ## A107668.P17403233291743033401

`A000290(2*(n+1))*A107669(n)/4`
-/

namespace A107668.P17403233291743033401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 (2 * (n + 1)) * A107669 n : ℚ) / 4

end

end A107668.P17403233291743033401

/-! ## A107668.P8827238947670504154

`A006689(n+1)*A107669(n)/A082166(n+1)`
-/

namespace A107668.P8827238947670504154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006689 (n + 1) * A107669 n : ℚ) / (A082166 (n + 1) : ℚ)

end

end A107668.P8827238947670504154

/-! ## A107668.P4981086063294093238

`A107669(n)*A163990(A000124(n))`
-/

namespace A107668.P4981086063294093238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107669 n * A163990 (A000124 n).toNat

end

end A107668.P4981086063294093238

/-! ## A107668.P6907021536952119328

`A107669(n)*A163990(∑[A028310(n)])`
-/

namespace A107668.P6907021536952119328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107669 n * A163990 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A107668.P6907021536952119328

/-!
# A107669: a(n) = A107668(n)/(n+1)^2.

The programs for A107669, there is no canonical definition to state claims against.
-/

/-! ## A107669.P15116140751102735722

`A107668(n)/(n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A107669.P15116140751102735722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107668 n : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A107669.P15116140751102735722

/-! ## A107669.P5455513694358520461

`A082166(n+1)/A006689(n+1)*A107668(n)`
-/

namespace A107669.P5455513694358520461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082166 (n + 1) : ℚ) / (A006689 (n + 1) : ℚ) * (A107668 n : ℚ)

end

end A107669.P5455513694358520461

/-! ## A107669.P1949539386331294627

`A107667(∑[n])/(n+1)²`
-/

namespace A107669.P1949539386331294627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107667 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A107669.P1949539386331294627

/-!
# A107672: Column 0 of triangle A107671.

The programs for A107672, there is no canonical definition to state claims against.
-/

/-! ## A107672.P16329329550301343895

`(n+1)^3*A107673(n)`
-/

namespace A107672.P16329329550301343895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) * A107673 n

end

end A107672.P16329329550301343895

/-! ## A107672.P3441756582365437606

`(n+1)*A000290(n+1)*A107673(n)`
-/

namespace A107672.P3441756582365437606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A000290 (n + 1) * A107673 n)

end

end A107672.P3441756582365437606

/-! ## A107672.P4734374761603271031

`A006690(n+1)*A107673(n)/A082168(n+1)`
-/

namespace A107672.P4734374761603271031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006690 (n + 1) * A107673 n : ℚ) / (A082168 (n + 1) : ℚ)

end

end A107672.P4734374761603271031

/-! ## A107672.P17874109184067500725

`A107671(∑[n])`
-/

namespace A107672.P17874109184067500725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107671 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A107672.P17874109184067500725

/-!
# A107673: a(n) = A107672(n)/(n+1)^3.

The programs for A107673, there is no canonical definition to state claims against.
-/

/-! ## A107673.P5937680818095847181

`A107672(n)/(n+1)^3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A107673.P5937680818095847181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107672 n : ℚ) / ((n + 1) ^ 3 : ℚ)

end

end A107673.P5937680818095847181

/-! ## A107673.P3103455409037784414

`A082168(n+1)/A006690(n+1)*A107672(n)`
-/

namespace A107673.P3103455409037784414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082168 (n + 1) : ℚ) / (A006690 (n + 1) : ℚ) * (A107672 n : ℚ)

end

end A107673.P3103455409037784414

/-! ## A107673.P4036855936724598159

`A107671(∑[n])/∑[A003215(n)]`
-/

namespace A107673.P4036855936724598159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107671 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

end

end A107673.P4036855936724598159

/-! ## A107673.P2791903064885373151

`A107671(∑[n])/Δ[A000217(n)²]`
-/

namespace A107673.P2791903064885373151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107671 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (f2 (n + 1) - f2 n : ℚ)

end

end A107673.P2791903064885373151

/-!
# A107675: Column 0 of triangle A107674.

The programs for A107675, there is no canonical definition to state claims against.
-/

/-! ## A107675.P2661896265363122400

`(n+1)^3*A394557(n)`
-/

namespace A107675.P2661896265363122400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) * A394557 n

end

end A107675.P2661896265363122400

/-! ## A107675.P1517822993662978699

`A107674(∑[n])`
-/

namespace A107675.P1517822993662978699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107674 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A107675.P1517822993662978699

/-! ## A107675.P8827034793439694952

`record[A107674(n)]`
-/

namespace A107675.P8827034793439694952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107674 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107675.P8827034793439694952

/-!
# A107679: Numbers n such that sum of digits of n^3 is 2^3 = 8.

The programs for A107679, there is no canonical definition to state claims against.
-/

/-! ## A107679.P2753026047436182527

`∩[A055933(n+1), A279773(n+1)]`
-/

namespace A107679.P2753026047436182527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107679.P2753026047436182527

/-! ## A107679.P10285181699237798161

`∩[A080228(n+1), A279773(n+1)]`
-/

namespace A107679.P10285181699237798161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107679.P10285181699237798161

/-! ## A107679.P8623344771242548260

`∩[A237525(n+1), A279773(n+1)]`
-/

namespace A107679.P8623344771242548260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107679.P8623344771242548260

/-! ## A107679.P10695335348732141636

`∩[A237525(n+1), A016789(n)]`
-/

namespace A107679.P10695335348732141636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107679.P10695335348732141636

/-! ## A107679.P10921326825368246781

`∩[A237525(n+1), A031210(n)]`
-/

namespace A107679.P10921326825368246781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031210 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107679.P10921326825368246781

/-!
# A107680: Repeating k-th ternary repunit (A003462) 2^k times, k >= 0.

The programs for A107680, the canonical program `A107680.P2091678372907018845` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107680 has offset 0).

The definition of A107680 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107680.P2091678372907018845

`A003462(A000523(n+1))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A107680

/-- `A003462(A000523(n+1))` -/
def P2091678372907018845.Spec : Prop :=
  ∀ n, P2091678372907018845.a n = A107680 n

theorem P2091678372907018845.correct : P2091678372907018845.Spec := by
  intro n
  simp only [A107680]

end A107680

/-! ## A107680.P13526578384447601409

`floor(3^floor(log2(1+n))/2)`
-/

namespace A107680.P13526578384447601409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 ^ Nat.log 2 (1 + n) : ℚ) / 2⌋

end

end A107680.P13526578384447601409

namespace A107680

/-- `floor(3^floor(log2(1+n))/2)` -/
def P13526578384447601409.Spec : Prop :=
  ∀ n, P13526578384447601409.a n = A107680 n

end A107680

/-! ## A107680.P1273465934255415856

`1+3*a(floor((n-1)/2))` with `a(0)=0`
-/

namespace A107680.P1273465934255415856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + 3 * a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat

end

end A107680.P1273465934255415856

namespace A107680

/-- `1+3*a(floor((n-1)/2))` -/
def P1273465934255415856.Spec : Prop :=
  ∀ n, (P1273465934255415856.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P1804273192332113767

`3*a(round(n/2)-1)+1` with `a(0)=0`
-/

namespace A107680.P1804273192332113767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (SequenceMachineLib.roundAway ((n : ℚ) / 2) - 1).toNat + 1

end

end A107680.P1804273192332113767

namespace A107680

/-- `3*a(round(n/2)-1)+1` -/
def P1804273192332113767.Spec : Prop :=
  ∀ n, (P1804273192332113767.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P2578571582754080298

`lcm(3, a(floor((n-1)/2)))+1` with `a(0)=0`
-/

namespace A107680.P2578571582754080298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 3 (a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat) + 1

end

end A107680.P2578571582754080298

namespace A107680

/-- `lcm(3, a(floor((n-1)/2)))+1` -/
def P2578571582754080298.Spec : Prop :=
  ∀ n, (P2578571582754080298.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P4198224963163427129

`abs(3*a(ceil(n/2)-1))+1` with `a(0)=0`
-/

namespace A107680.P4198224963163427129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (⌈(n : ℚ) / 2⌉ - 1).toNat + 1

end

end A107680.P4198224963163427129

namespace A107680

/-- `abs(3*a(ceil(n/2)-1))+1` -/
def P4198224963163427129.Spec : Prop :=
  ∀ n, (P4198224963163427129.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P14605338448800064082

`A003462(floor(log2(n+1)))`
-/

namespace A107680.P14605338448800064082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (Nat.log 2 (n + 1))

end

end A107680.P14605338448800064082

namespace A107680

/-- `A003462(floor(log2(n+1)))` -/
def P14605338448800064082.Spec : Prop :=
  ∀ n, P14605338448800064082.a n = A107680 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14605338448800064082.correct : P14605338448800064082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A107680] [A107680.P14605338448800064082.a, A107680.P2091678372907018845.a] [A000523, A000523.P3314682526375882520.a, A003462, A003462.P13985754852886705544.a]

end A107680

/-! ## A107680.P4366084941599901937

`max(A085062(n), a(n-1))` with `a(0)=0`
-/

namespace A107680.P4366084941599901937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  max (A085062 n) (a (n - 1))

end

end A107680.P4366084941599901937

namespace A107680

/-- `max(A085062(n), a(n-1))` -/
def P4366084941599901937.Spec : Prop :=
  ∀ n, P4366084941599901937.a n = A107680 n

end A107680

/-! ## A107680.P9223692385151246646

`max(A083904(n+1), a(n-1))` with `a(0)=0`
-/

namespace A107680.P9223692385151246646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  max (A083904 (n + 1)) (a (n - 1))

end

end A107680.P9223692385151246646

namespace A107680

/-- `max(A083904(n+1), a(n-1))` -/
def P9223692385151246646.Spec : Prop :=
  ∀ n, P9223692385151246646.a n = A107680 n

end A107680

/-! ## A107680.P7708012761955325994

`A005836(A053644(n+1))`
-/

namespace A107680.P7708012761955325994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (A053644 (n + 1)).toNat

end

end A107680.P7708012761955325994

namespace A107680

/-- `A005836(A053644(n+1))` -/
def P7708012761955325994.Spec : Prop :=
  ∀ n, P7708012761955325994.a n = A107680 n

end A107680

/-! ## A107680.P11859097853382942696

`A037081(A092323(n+1))`
-/

namespace A107680.P11859097853382942696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037081 (A092323 (n + 1)).toNat

end

end A107680.P11859097853382942696

namespace A107680

/-- `A037081(A092323(n+1))` -/
def P11859097853382942696.Spec : Prop :=
  ∀ n, P11859097853382942696.a n = A107680 n

end A107680

/-! ## A107680.P9618776710213635445

`A191110(n+1)-A147991(n+1)`
-/

namespace A107680.P9618776710213635445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191110 (n + 1) - A147991 (n + 1)

end

end A107680.P9618776710213635445

namespace A107680

/-- `A191110(n+1)-A147991(n+1)` -/
def P9618776710213635445.Spec : Prop :=
  ∀ n, P9618776710213635445.a n = A107680 n

end A107680

/-! ## A107680.P2299429750647272711

`A349571(A062383(n+1))`
-/

namespace A107680.P2299429750647272711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349571 (A062383 (n + 1)).toNat

end

end A107680.P2299429750647272711

namespace A107680

/-- `A349571(A062383(n+1))` -/
def P2299429750647272711.Spec : Prop :=
  ∀ n, P2299429750647272711.a n = A107680 n

end A107680

/-! ## A107680.P8019848626937446322

`A005836(n+2)-A153775(n+1)`
-/

namespace A107680.P8019848626937446322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 2) - A153775 (n + 1)

end

end A107680.P8019848626937446322

namespace A107680

/-- `A005836(n+2)-A153775(n+1)` -/
def P8019848626937446322.Spec : Prop :=
  ∀ n, P8019848626937446322.a n = A107680 n

end A107680

/-! ## A107680.P5904275934741625736

`A191107(n+2)-(A191106(n+2)+A153775(n+1))`
-/

namespace A107680.P5904275934741625736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191107 (n + 2) - (A191106 (n + 2) + A153775 (n + 1))

end

end A107680.P5904275934741625736

namespace A107680

/-- `A191107(n+2)-(A191106(n+2)+A153775(n+1))` -/
def P5904275934741625736.Spec : Prop :=
  ∀ n, P5904275934741625736.a n = A107680 n

end A107680

/-! ## A107680.P2559474677806979476

`A191108(n+2)-(A191107(n+2)+A153775(n+1))`
-/

namespace A107680.P2559474677806979476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191108 (n + 2) - (A191107 (n + 2) + A153775 (n + 1))

end

end A107680.P2559474677806979476

namespace A107680

/-- `A191108(n+2)-(A191107(n+2)+A153775(n+1))` -/
def P2559474677806979476.Spec : Prop :=
  ∀ n, P2559474677806979476.a n = A107680 n

end A107680

/-! ## A107680.P9097765419688620966

`A083904(A280510(n+2))`
-/

namespace A107680.P9097765419688620966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083904 (A280510 (n + 2)).toNat

end

end A107680.P9097765419688620966

namespace A107680

/-- `A083904(A280510(n+2))` -/
def P9097765419688620966.Spec : Prop :=
  ∀ n, P9097765419688620966.a n = A107680 n

end A107680

/-! ## A107680.P1269686486255885066

`fp[fp[A085062(n)]]`
-/

namespace A107680.P1269686486255885066
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085062 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A107680.P1269686486255885066

namespace A107680

/-- `fp[fp[A085062(n)]]` -/
def P1269686486255885066.Spec : Prop :=
  ∀ n, (P1269686486255885066.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P3053256833064859866

`fp[fp[A083904(n+1)]]`
-/

namespace A107680.P3053256833064859866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083904 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A107680.P3053256833064859866

namespace A107680

/-- `fp[fp[A083904(n+1)]]` -/
def P3053256833064859866.Spec : Prop :=
  ∀ n, (P3053256833064859866.a n : ℤ) = A107680 n

end A107680

/-! ## A107680.P17714710827621426544

`A132141(A032924(n+1))-A032924(n+1)`
-/

namespace A107680.P17714710827621426544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132141 (A032924 (n + 1)).toNat - A032924 (n + 1)

end

end A107680.P17714710827621426544

namespace A107680

/-- `A132141(A032924(n+1))-A032924(n+1)` -/
def P17714710827621426544.Spec : Prop :=
  ∀ n, P17714710827621426544.a n = A107680 n

end A107680

/-!
# A107681: Repeat(first 2^k numbers with no 2 in ternary representation) for k>0.

The programs for A107681, the canonical program `A107681.P6693878412057773898` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107681 has offset 1).

The definition of A107681 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107681.P6693878412057773898

`A005836(A062050(n+2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A107681

/-- `A005836(A062050(n+2))` -/
def P6693878412057773898.Spec : Prop :=
  ∀ n, P6693878412057773898.a n = A107681 (n + 1)

theorem P6693878412057773898.correct : P6693878412057773898.Spec := by
  intro n
  simp only [A107681, Nat.add_sub_cancel]

end A107681

/-! ## A107681.P1769172989901379028

`A083904(A054429(2+n))`
-/

namespace A107681.P1769172989901379028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083904 (A054429 (2 + n)).toNat

end

end A107681.P1769172989901379028

namespace A107681

/-- `A083904(A054429(2+n))` -/
def P1769172989901379028.Spec : Prop :=
  ∀ n, P1769172989901379028.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P6500083308678549766

`A032924(n+1)-A107680(n+1)`
-/

namespace A107681.P6500083308678549766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1) - A107680 (n + 1)

end

end A107681.P6500083308678549766

namespace A107681

/-- `A032924(n+1)-A107680(n+1)` -/
def P6500083308678549766.Spec : Prop :=
  ∀ n, P6500083308678549766.a n = A107681 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6500083308678549766.correct : P6500083308678549766.Spec := by
  intro n
  simp only [A107681, Nat.add_sub_cancel, A107681.P6500083308678549766.a, A107681.P6693878412057773898.a, A005836, A005836.P12367569128854000442.a, A032924, A032924.P18310276245285467851.a, A062050, A062050.P17235940281182373868.a, A107680, A107680.P2091678372907018845.a, A000523, A000523.P3314682526375882520.a, A003462, A003462.P13985754852886705544.a, A006257, A006257.P11499791249913637549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A107681

/-! ## A107681.P7294251546835581695

`A147991(n+2)-A153775(n+2)`
-/

namespace A107681.P7294251546835581695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147991 (n + 2) - A153775 (n + 2)

end

end A107681.P7294251546835581695

namespace A107681

/-- `A147991(n+2)-A153775(n+2)` -/
def P7294251546835581695.Spec : Prop :=
  ∀ n, P7294251546835581695.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P4344068165579896724

`A191110(n+2)-A005836(n+3)`
-/

namespace A107681.P4344068165579896724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191110 (n + 2) - A005836 (n + 3)

end

end A107681.P4344068165579896724

namespace A107681

/-- `A191110(n+2)-A005836(n+3)` -/
def P4344068165579896724.Spec : Prop :=
  ∀ n, P4344068165579896724.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P17725307445564085031

`filter[A365459(n+1), A039966(#)]`
-/

namespace A107681.P17725307445564085031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039966 (f1 j).toNat = 1) n)

end

end A107681.P17725307445564085031

namespace A107681

/-- `filter[A365459(n+1), A039966(#)]` -/
def P17725307445564085031.Spec : Prop :=
  ∀ n, P17725307445564085031.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P16072754521207537690

`filter[A082853(n+2), A039966(#)]`
-/

namespace A107681.P16072754521207537690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082853 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039966 (f1 j).toNat = 1) n)

end

end A107681.P16072754521207537690

namespace A107681

/-- `filter[A082853(n+2), A039966(#)]` -/
def P16072754521207537690.Spec : Prop :=
  ∀ n, P16072754521207537690.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P9456134033578152018

`A374362(A153775(n+1))`
-/

namespace A107681.P9456134033578152018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374362 (A153775 (n + 1)).toNat

end

end A107681.P9456134033578152018

namespace A107681

/-- `A374362(A153775(n+1))` -/
def P9456134033578152018.Spec : Prop :=
  ∀ n, P9456134033578152018.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P13437061710411109744

`A374362(A032924(n+1))`
-/

namespace A107681.P13437061710411109744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374362 (A032924 (n + 1)).toNat

end

end A107681.P13437061710411109744

namespace A107681

/-- `A374362(A032924(n+1))` -/
def P13437061710411109744.Spec : Prop :=
  ∀ n, P13437061710411109744.a n = A107681 (n + 1)

end A107681

/-! ## A107681.P13267482834472228366

`A332413(A032926(n+1))`
-/

namespace A107681.P13267482834472228366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332413 (A032926 (n + 1)).toNat

end

end A107681.P13267482834472228366

namespace A107681

/-- `A332413(A032926(n+1))` -/
def P13267482834472228366.Spec : Prop :=
  ∀ n, P13267482834472228366.a n = A107681 (n + 1)

end A107681

/-!
# A107682: The size of every run of identical digits is given by the digit immediately following immediately the said run. There can be no two identical runs in the sequence.

The programs for A107682, there is no canonical definition to state claims against.
-/

/-! ## A107682.P16134981395100667727

`ceil(comp[or(2, n)+n]/A121662(n+3))`
-/

namespace A107682.P16134981395100667727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / (A121662 (n + 3) : ℚ)⌉

end

end A107682.P16134981395100667727

/-! ## A107682.P11693518866377228989

`ceil(comp[or(2, n)+n]/A329940(n+3))`
-/

namespace A107682.P11693518866377228989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / (A329940 (n + 3) : ℚ)⌉

end

end A107682.P11693518866377228989

/-! ## A107682.P14499414845284800330

`ceil(∑[char[∑[n+1]]]/A113988(n+2))`
-/

namespace A107682.P14499414845284800330
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A113988 (n + 2) : ℚ)⌉

end

end A107682.P14499414845284800330

/-! ## A107682.P12131824715296829357

`ceil(∑[char[∑[n+1]]]/A134247(n+2))`
-/

namespace A107682.P12131824715296829357
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A134247 (n + 2) : ℚ)⌉

end

end A107682.P12131824715296829357

/-! ## A107682.P11331784409040104201

`ceil(∑[char[∑[n+1]]]/A188463(n+2))`
-/

namespace A107682.P11331784409040104201
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A188463 (n + 2) : ℚ)⌉

end

end A107682.P11331784409040104201

/-! ## A107682.P5645769838340853672

`ceil(A003056(n)/A134397(n+2))`
-/

namespace A107682.P5645769838340853672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003056 n : ℚ) / (A134397 (n + 2) : ℚ)⌉

end

end A107682.P5645769838340853672

/-! ## A107682.P3382566889764131670

`ceil(A003056(n)/A136217(n+2))`
-/

namespace A107682.P3382566889764131670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003056 n : ℚ) / (A136217 (n + 2) : ℚ)⌉

end

end A107682.P3382566889764131670

/-! ## A107682.P17046359207981505046

`ceil(A003056(n)/A156628(n+2))`
-/

namespace A107682.P17046359207981505046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003056 n : ℚ) / (A156628 (n + 2) : ℚ)⌉

end

end A107682.P17046359207981505046

/-! ## A107682.P11411580255543116543

`ceil(A003056(n)/A224228(n+2))`
-/

namespace A107682.P11411580255543116543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003056 n : ℚ) / (A224228 (n + 2) : ℚ)⌉

end

end A107682.P11411580255543116543

/-! ## A107682.P2797050984740804605

`ceil(A003056(n)/A224798(n+2))`
-/

namespace A107682.P2797050984740804605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003056 n : ℚ) / (A224798 (n + 2) : ℚ)⌉

end

end A107682.P2797050984740804605

/-!
# A107683: Number of perfect Skolem sets.

The programs for A107683, there is no canonical definition to state claims against.
-/

/-! ## A107683.P5224261812614771169

`A128310(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A107683.P5224261812614771169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A128310 (a (n - 1)).toNat

end

end A107683.P5224261812614771169

/-! ## A107683.P15156460753189775648

`A324781(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A107683.P15156460753189775648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A324781 (a (n - 1)).toNat

end

end A107683.P15156460753189775648

/-!
# A107684: Union of sequences 2^k-1, 2^k and 2^k+1.

The programs for A107684, the canonical program `A107684.P13803327719700433589` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107684 has offset 0).

The definition of A107684 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A107684.P13803327719700433589

`ogf((x+3x^2+6x^3+7x^4+6x^5+4x^6+2x^7)/(1+x+x^2-2x^3-2x^4-2x^5))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A107684

/-- `ogf((x+3x^2+6x^3+7x^4+6x^5+4x^6+2x^7)/(1+x+x^2-2x^3-2x^4-2x^5))` -/
def P13803327719700433589.Spec : Prop :=
  ∀ n, P13803327719700433589.a n = A107684 n

theorem P13803327719700433589.correct : P13803327719700433589.Spec := by
  intro n
  simp only [A107684]

end A107684

/-! ## A107684.P10903729212609213626

`record[2^floor(n/4)-A056594(n)]`
-/

namespace A107684.P10903729212609213626
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 4⌋ : ℤ) - (A056594 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107684.P10903729212609213626

namespace A107684

/-- `record[2^floor(n/4)-A056594(n)]` -/
def P10903729212609213626.Spec : Prop :=
  ∀ n, P10903729212609213626.a n = (A107684 n : ℚ)

end A107684

/-! ## A107684.P4941975991234941301

`∪[A097110(n), A127904(n)]`
-/

namespace A107684.P4941975991234941301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097110 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A107684.P4941975991234941301

namespace A107684

/-- `∪[A097110(n), A127904(n)]` -/
def P4941975991234941301.Spec : Prop :=
  ∀ n, (P4941975991234941301.a n : ℤ) = A107684 n

end A107684

/-! ## A107684.P10766233190443365704

`record[A102363(n)-A336707(n)]`
-/

namespace A107684.P10766233190443365704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n - A336707 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107684.P10766233190443365704

namespace A107684

/-- `record[A102363(n)-A336707(n)]` -/
def P10766233190443365704.Spec : Prop :=
  ∀ n, P10766233190443365704.a n = A107684 n

end A107684

/-! ## A107684.P2085244548472801684

`record[A345254(1+n)-1]`
-/

namespace A107684.P2085244548472801684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345254 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A107684.P2085244548472801684

namespace A107684

/-- `record[A345254(1+n)-1]` -/
def P2085244548472801684.Spec : Prop :=
  ∀ n, P2085244548472801684.a n = A107684 n

end A107684

/-! ## A107684.P3248137644579718612

`∩[A108155(n+1), A343857(n)]`
-/

namespace A107684.P3248137644579718612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343857 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107684.P3248137644579718612

namespace A107684

/-- `∩[A108155(n+1), A343857(n)]` -/
def P3248137644579718612.Spec : Prop :=
  ∀ n, (P3248137644579718612.a n : ℤ) = A107684 n

end A107684

/-! ## A107684.P10207630907887122568

`A004743(A259624(n+2))`
-/

namespace A107684.P10207630907887122568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004743 (A259624 (n + 2)).toNat

end

end A107684.P10207630907887122568

namespace A107684

/-- `A004743(A259624(n+2))` -/
def P10207630907887122568.Spec : Prop :=
  ∀ n, P10207630907887122568.a n = A107684 n

end A107684

/-!
# A107685: Swap the order of primes in twin prime pairs. Also, from 5th term (which is 7) on, the primes of A107323.

The programs for A107685, there is no canonical definition to state claims against.
-/

/-! ## A107685.P14153002324551202300

`A099609(-xor(n, C(n, n²)-2))`
-/

namespace A107685.P14153002324551202300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099609 (-Int.xor (n : ℤ) ((Nat.choose n (n ^ 2) : ℤ) - 2)).toNat

end

end A107685.P14153002324551202300

/-! ## A107685.P5617579651121435453

`p?[A292438(n)+A097062(n)]`
-/

namespace A107685.P5617579651121435453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n + A097062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107685.P5617579651121435453

/-! ## A107685.P12089421338436820102

`p?[A168232(n+1)-A175078(n+1)]`
-/

namespace A107685.P12089421338436820102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168232 (n + 1) - A175078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107685.P12089421338436820102

/-! ## A107685.P8657371587379819317

`p?[A292438(n)+A004273(A028242(n))]`
-/

namespace A107685.P8657371587379819317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n + A004273 (A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107685.P8657371587379819317

/-!
# A107686: If n=0 then 0 else smallest number greater than its predecessor and having in binary representation less zeros or more blocks of contiguous zeros.

The programs for A107686, there is no canonical definition to state claims against.
-/

/-! ## A107686.P1756469629401659000

`comp[A107687(1+n)]`
-/

namespace A107686.P1756469629401659000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107687 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107686.P1756469629401659000

/-! ## A107686.P6990617607031451737

`comp[eq[A004200(n)-1, and(2, n+1)]]`
-/

namespace A107686.P6990617607031451737
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004200 n - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A107686.P6990617607031451737

/-! ## A107686.P16872568634333821592

`∑[A107688(n)]-A107688(n)`
-/

namespace A107686.P16872568634333821592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A107688 n

end

end A107686.P16872568634333821592

/-! ## A107686.P18115141168882214754

`comp[eq[A004200(n), A084101(n)]]`
-/

namespace A107686.P18115141168882214754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004200 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084101 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A107686.P18115141168882214754

/-! ## A107686.P7909271342277410925

`comp[comp[A241816(n*(2-n%2))]%A004215(n+1)]`
-/

namespace A107686.P7909271342277410925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 ((n : ℤ) * (2 - ((n % 2 : ℕ) : ℤ))).toNat

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) (A004215 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107686.P7909271342277410925

/-!
# A107687: Complement of A107686.

The programs for A107687, there is no canonical definition to state claims against.
-/

/-! ## A107687.P13734336236634348005

`comp[or(n-and(n, -and(n, n+1))/2, n%4)]`
-/

namespace A107687.P13734336236634348005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((n : ℚ) - (Int.land (n : ℤ) (-(Nat.land n (n + 1) : ℤ)) : ℚ) / 2)) ((n % 4 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107687.P13734336236634348005

/-! ## A107687.P15613470460242379993

`comp[gcd(2, n)*A241816(n)]`
-/

namespace A107687.P15613470460242379993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A241816 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107687.P15613470460242379993

/-! ## A107687.P7135624173368389610

`comp[A241816(n*(2-n%2))]`
-/

namespace A107687.P7135624173368389610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 ((n : ℤ) * (2 - ((n % 2 : ℕ) : ℤ))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107687.P7135624173368389610

/-! ## A107687.P6550476511010389307

`comp[A241816(and(n+1, xor(1, n)))]`
-/

namespace A107687.P6550476511010389307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 (Nat.land (n + 1) (Nat.xor 1 n))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A107687.P6550476511010389307

/-! ## A107687.P125840244215249544

`eq[A004200(n)-1, and(2, n+1)]`
-/

namespace A107687.P125840244215249544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004200 n - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A107687.P125840244215249544

/-! ## A107687.P14771557572654304937

`lt[val(n+1, 2)+1, A125047(or(1, n))]`
-/

namespace A107687.P14771557572654304937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125047 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A107687.P14771557572654304937

/-! ## A107687.P3443648155484166310

`lt[2^val(n+1, 2), A089312(floor(n/2))]`
-/

namespace A107687.P3443648155484166310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089312 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A107687.P3443648155484166310

/-! ## A107687.P7530850757690002738

`lt[2^val(n+1, 2), A125047((n+1)/and(n+1, -(n+1)))]`
-/

namespace A107687.P7530850757690002738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125047 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A107687.P7530850757690002738

/-! ## A107687.P14109020737109769616

`eq[A004200(n), A084101(n)]`
-/

namespace A107687.P14109020737109769616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004200 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084101 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A107687.P14109020737109769616

/-!
# A107688: A107686(n+1) - A107686(n).

The programs for A107688, the canonical program `A107688.P17368198322426988738` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107688 has offset 0).

The definition of A107688 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A107688.P5759846172252246312

`A107686(n+1)-A107686(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A107688.P5759846172252246312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107686 (n + 1) - A107686 n

end

end A107688.P5759846172252246312

namespace A107688

/-- `A107686(n+1)-A107686(n)` -/
def P5759846172252246312.Spec : Prop :=
  ∀ n, P5759846172252246312.a n = A107688 n

end A107688

/-! ## A107688.P17368198322426988738

`runs[or(A005811(n), A038189(n))]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A107688

/-- `runs[or(A005811(n), A038189(n))]` -/
def P17368198322426988738.Spec : Prop :=
  ∀ n, (P17368198322426988738.a n : ℤ) = A107688 n

theorem P17368198322426988738.correct : P17368198322426988738.Spec := by
  intro n
  simp only [A107688]

end A107688

/-! ## A107688.P3672835831469173982

`runs[or(A038189(n), A136004(n))]`
-/

namespace A107688.P3672835831469173982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A038189 n) (A136004 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A107688.P3672835831469173982

namespace A107688

/-- `runs[or(A038189(n), A136004(n))]` -/
def P3672835831469173982.Spec : Prop :=
  ∀ n, (P3672835831469173982.a n : ℤ) = A107688 n

end A107688

/-! ## A107688.P11518621150464884997

`runs[or(A088748(n)+1, A038189(n))]`
-/

namespace A107688.P11518621150464884997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A088748 n + 1) (A038189 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A107688.P11518621150464884997

namespace A107688

/-- `runs[or(A088748(n)+1, A038189(n))]` -/
def P11518621150464884997.Spec : Prop :=
  ∀ n, (P11518621150464884997.a n : ℤ) = A107688 n

end A107688

/-! ## A107688.P15513068370529474894

`runs[or(n, A038189(n))-A236840(n)]`
-/

namespace A107688.P15513068370529474894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A038189 n) - A236840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A107688.P15513068370529474894

namespace A107688

/-- `runs[or(n, A038189(n))-A236840(n)]` -/
def P15513068370529474894.Spec : Prop :=
  ∀ n, (P15513068370529474894.a n : ℤ) = A107688 n

end A107688

/-! ## A107688.P5788180556238579985

`runs[or(A005811(n), A073089(6*n+1))]`
-/

namespace A107688.P5788180556238579985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005811 n) (A073089 (6 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A107688.P5788180556238579985

namespace A107688

/-- `runs[or(A005811(n), A073089(6*n+1))]` -/
def P5788180556238579985.Spec : Prop :=
  ∀ n, (P5788180556238579985.a n : ℤ) = A107688 n

end A107688

/-! ## A107688.P14737435212753468470

`runs[or(n-2*A255070(n), A038189(n))]`
-/

namespace A107688.P14737435212753468470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - 2 * A255070 n) (A038189 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A107688.P14737435212753468470

namespace A107688

/-- `runs[or(n-2*A255070(n), A038189(n))]` -/
def P14737435212753468470.Spec : Prop :=
  ∀ n, (P14737435212753468470.a n : ℤ) = A107688 n

end A107688

/-! ## A107688.P12758877981949248316

`Δ[A107686(n)]`
-/

namespace A107688.P12758877981949248316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A107688.P12758877981949248316

namespace A107688

/-- `Δ[A107686(n)]` -/
def P12758877981949248316.Spec : Prop :=
  ∀ n, P12758877981949248316.a n = A107688 n

end A107688

/-! ## A107688.P17387570039604433996

`A001222(ratio[2^A107686(n)])`
-/

namespace A107688.P17387570039604433996
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A107686 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (f1 (n + 1) / f1 n)).toNat

end

end A107688.P17387570039604433996

namespace A107688

/-- `A001222(ratio[2^A107686(n)])` -/
def P17387570039604433996.Spec : Prop :=
  ∀ n, P17387570039604433996.a n = A107688 n

end A107688

/-! ## A107688.P3617230088227148499

`record[A107686(A008612(n))]-A107686(n)`
-/

namespace A107688.P3617230088227148499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107686 (A008612 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A107686 n

end

end A107688.P3617230088227148499

namespace A107688

/-- `record[A107686(A008612(n))]-A107686(n)` -/
def P3617230088227148499.Spec : Prop :=
  ∀ n, P3617230088227148499.a n = A107688 n

end A107688

/-!
# A107689: Primes with digital product = 3.

The programs for A107689, there is no canonical definition to state claims against.
-/

/-! ## A107689.P15467366894188574017

`A034050(A179302(n)+1)`
-/

namespace A107689.P15467366894188574017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (A179302 n + 1).toNat

end

end A107689.P15467366894188574017

/-! ## A107689.P15807565690283856049

`∩[A034050(n+1), A046703(n+1)]`
-/

namespace A107689.P15807565690283856049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107689.P15807565690283856049

/-! ## A107689.P17400740404291333523

`∩[2*A199986(n+1)-A131664(n+1), A046703(n+1)]`
-/

namespace A107689.P17400740404291333523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199986 (n + 1) - A131664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107689.P17400740404291333523

/-! ## A107689.P10052079610872196358

`∩[A020451(n+1), A028842(n+1)]`
-/

namespace A107689.P10052079610872196358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107689.P10052079610872196358

/-! ## A107689.P10887449615271228215

`∩[A020451(n+1), A034050(n+1)]`
-/

namespace A107689.P10887449615271228215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107689.P10887449615271228215

/-!
# A107690: Primes with digital product = 4.

The programs for A107690, there is no canonical definition to state claims against.
-/

/-! ## A107690.P13499833181010275351

`∩[A199987(n+1), A245382(n+1)]`
-/

namespace A107690.P13499833181010275351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107690.P13499833181010275351

/-! ## A107690.P15643777943471751009

`∩[A030291(n+1), A199987(n+1)]`
-/

namespace A107690.P15643777943471751009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107690.P15643777943471751009

/-! ## A107690.P15931909754913669324

`∩[A199987(n+1), A235154(n+1)]`
-/

namespace A107690.P15931909754913669324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107690.P15931909754913669324

/-! ## A107690.P5202871744599649096

`∩[A199987(n+1), A260267(n+1)]`
-/

namespace A107690.P5202871744599649096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260267 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107690.P5202871744599649096

/-! ## A107690.P11417410180389815429

`∩[A245382(n+1), A260267(n+1)]`
-/

namespace A107690.P11417410180389815429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260267 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107690.P11417410180389815429

/-!
# A107691: Primes with digital product = 5.

The programs for A107691, there is no canonical definition to state claims against.
-/

/-! ## A107691.P12677443273048558354

`∩[A046703(n+1), A199985(n+1)]`
-/

namespace A107691.P12677443273048558354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199985 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107691.P12677443273048558354

/-! ## A107691.P9202659968726876773

`∩[A020453(n+1), A028842(n+1)]`
-/

namespace A107691.P9202659968726876773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107691.P9202659968726876773

/-! ## A107691.P2456157456172844670

`∩[A020453(n+1), A046703(n+1)]`
-/

namespace A107691.P2456157456172844670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107691.P2456157456172844670

/-! ## A107691.P14251652649342799078

`∩[A020453(n+1), A199985(n+1)]`
-/

namespace A107691.P14251652649342799078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199985 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107691.P14251652649342799078

/-!
# A107692: Primes whose product of digits is 6.

The programs for A107692, there is no canonical definition to state claims against.
-/

/-! ## A107692.P3761484555971202505

`∩[A199988(n+1), A245382(n+1)]`
-/

namespace A107692.P3761484555971202505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107692.P3761484555971202505

/-! ## A107692.P9922292127886359126

`∩[A199988(n+1), A386087(n+1)]`
-/

namespace A107692.P9922292127886359126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107692.P9922292127886359126

/-! ## A107692.P1256358389054318006

`∩[A133783(n+1), A199988(n+1)]`
-/

namespace A107692.P1256358389054318006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107692.P1256358389054318006

/-! ## A107692.P10944187828487238606

`∩[A199988(n+1), A201019(n+1)]`
-/

namespace A107692.P10944187828487238606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107692.P10944187828487238606

/-! ## A107692.P3299692299502802038

`∩[A201019(n+1), A245382(n+1)]`
-/

namespace A107692.P3299692299502802038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107692.P3299692299502802038

/-!
# A107693: Primes with digital product = 7.

The programs for A107693, there is no canonical definition to state claims against.
-/

/-! ## A107693.P18097760744792156335

`A034054(A179303(n)+1)`
-/

namespace A107693.P18097760744792156335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034054 (A179303 n + 1).toNat

end

end A107693.P18097760744792156335

/-! ## A107693.P1467866635002894092

`∩[A034054(1+n), A046703(n+1)]`
-/

namespace A107693.P1467866635002894092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034054 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107693.P1467866635002894092

/-! ## A107693.P6072889689140295610

`∩[A020455(n+1), A028842(n+1)]`
-/

namespace A107693.P6072889689140295610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020455 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107693.P6072889689140295610

/-! ## A107693.P379980991646686134

`∩[A020455(n+1), A034054(n+1)]`
-/

namespace A107693.P379980991646686134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020455 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034054 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107693.P379980991646686134

/-! ## A107693.P16852473222369088908

`∩[A020455(n+1), A046703(n+1)]`
-/

namespace A107693.P16852473222369088908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020455 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046703 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107693.P16852473222369088908

/-!
# A107694: Primes with digital product = 8.

The programs for A107694, there is no canonical definition to state claims against.
-/

/-! ## A107694.P9054423734359607359

`∩[A199989(n+1), A383371(n+1)]`
-/

namespace A107694.P9054423734359607359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107694.P9054423734359607359

/-! ## A107694.P1113374561880538392

`∩[A173580(n+1), A199989(n+1)]`
-/

namespace A107694.P1113374561880538392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107694.P1113374561880538392

/-! ## A107694.P7111341860450018623

`∩[A199989(n+1), A386004(n+1)]`
-/

namespace A107694.P7111341860450018623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386004 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107694.P7111341860450018623

/-! ## A107694.P16656123385221474528

`∩[A066593(n+1), A199989(n+1)]`
-/

namespace A107694.P16656123385221474528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107694.P16656123385221474528

/-! ## A107694.P2130175544729097220

`∩[A199989(n+1), A385056(n+1)]`
-/

namespace A107694.P2130175544729097220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107694.P2130175544729097220

/-!
# A107695: Primes with digital product = 9.

The programs for A107695, the canonical program `A107695.P2417400497827237596` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A107695 has offset 1).

The definition of A107695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 356 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A107695.P2417400497827237596

`∩[A034056(n+1), A245382(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A107695

/-- `∩[A034056(n+1), A245382(n+1)]` -/
def P2417400497827237596.Spec : Prop :=
  ∀ n, (P2417400497827237596.a n : ℤ) = A107695 (n + 1)

theorem P2417400497827237596.correct : P2417400497827237596.Spec := by
  intro n
  simp only [A107695, Nat.add_sub_cancel]

end A107695

/-! ## A107695.P16491552437091356853

`∩[A030291(n+1), A034056(n+1)]`
-/

namespace A107695.P16491552437091356853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107695.P16491552437091356853

namespace A107695

/-- `∩[A030291(n+1), A034056(n+1)]` -/
def P16491552437091356853.Spec : Prop :=
  ∀ n, (P16491552437091356853.a n : ℤ) = A107695 (n + 1)

end A107695

/-! ## A107695.P7271207759320145038

`∩[A034056(n+1), A235154(n+1)]`
-/

namespace A107695.P7271207759320145038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107695.P7271207759320145038

namespace A107695

/-- `∩[A034056(n+1), A235154(n+1)]` -/
def P7271207759320145038.Spec : Prop :=
  ∀ n, (P7271207759320145038.a n : ℤ) = A107695 (n + 1)

end A107695

/-! ## A107695.P3457415859695292767

`∩[A034056(n+1), A329761(n+1)]`
-/

namespace A107695.P3457415859695292767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107695.P3457415859695292767

namespace A107695

/-- `∩[A034056(n+1), A329761(n+1)]` -/
def P3457415859695292767.Spec : Prop :=
  ∀ n, (P3457415859695292767.a n : ℤ) = A107695 (n + 1)

end A107695

/-! ## A107695.P2581271109291642683

`∩[A245382(n+1), A329761(n+1)]`
-/

namespace A107695.P2581271109291642683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107695.P2581271109291642683

namespace A107695

/-- `∩[A245382(n+1), A329761(n+1)]` -/
def P2581271109291642683.Spec : Prop :=
  ∀ n, (P2581271109291642683.a n : ℤ) = A107695 (n + 1)

end A107695

/-!
# A107696: Primes with digital product = 10.

The programs for A107696, there is no canonical definition to state claims against.
-/

/-! ## A107696.P1146918244388724116

`∩[A245382(n+1), A328560(n+1)]`
-/

namespace A107696.P1146918244388724116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107696.P1146918244388724116

/-! ## A107696.P1921171001621433594

`∩[A199990(n+1), A245382(n+1)]`
-/

namespace A107696.P1921171001621433594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107696.P1921171001621433594

/-! ## A107696.P15128994940026644488

`∩[A199990(n+1), A385773(n+1)]`
-/

namespace A107696.P15128994940026644488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107696.P15128994940026644488

/-! ## A107696.P8663509747581857822

`∩[A199990(n+1), A386018(n+1)]`
-/

namespace A107696.P8663509747581857822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386018 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107696.P8663509747581857822

/-! ## A107696.P6841231813172076050

`∩[A199990(n+1), A386091(n+1)]`
-/

namespace A107696.P6841231813172076050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107696.P6841231813172076050

/-!
# A107697: Primes with digital product = 12.

The programs for A107697, there is no canonical definition to state claims against.
-/

/-! ## A107697.P1981341436403512838

`∩[A134873(n+1), A316315(n+1)]`
-/

namespace A107697.P1981341436403512838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107697.P1981341436403512838

/-! ## A107697.P155731535913504483

`∩[A117159(n+1), A166565(n+1)]`
-/

namespace A107697.P155731535913504483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166565 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107697.P155731535913504483

/-! ## A107697.P14563581465651526666

`∩[A166565(n+1), A199980(n+1)]`
-/

namespace A107697.P14563581465651526666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107697.P14563581465651526666

/-! ## A107697.P15820957940147590007

`∩[A166565(n+1), A316315(n+1)]`
-/

namespace A107697.P15820957940147590007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107697.P15820957940147590007

/-! ## A107697.P5250458652408374218

`∩[A166566(n+1), A316315(n+1)]`
-/

namespace A107697.P5250458652408374218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166566 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107697.P5250458652408374218

/-!
# A107698: Smallest prime whose digital product = n or 0 if impossible.

The programs for A107698, there is no canonical definition to state claims against.
-/

/-! ## A107698.P2903407074734053323

`char[A061486(n)]*A341634(A071604(n+1))`
-/

namespace A107698.P2903407074734053323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061486 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A341634 (A071604 (n + 1)).toNat

end

end A107698.P2903407074734053323

/-! ## A107698.P8927404584666118583

`A086299(n+1)*A341634(A071604(n+1))`
-/

namespace A107698.P8927404584666118583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086299 (n + 1) * A341634 (A071604 (n + 1)).toNat

end

end A107698.P8927404584666118583

/-! ## A107698.P16966359276728792399

`A086299(n+1)*A341634(∑[A086299(n+1)])`
-/

namespace A107698.P16966359276728792399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086299 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086299 (n + 1) * A341634 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A107698.P16966359276728792399

/-! ## A107698.P6521478539296406924

`A341634(A062399(n+1))`
-/

namespace A107698.P6521478539296406924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341634 (A062399 (n + 1)).toNat

end

end A107698.P6521478539296406924

/-!
# A107699: Bisection (odd-indexed terms) of A107700.

The programs for A107699, there is no canonical definition to state claims against.
-/

/-! ## A107699.P15437600534680336925

`A107700(Δ[n²])`
-/

namespace A107699.P15437600534680336925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107700 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A107699.P15437600534680336925

