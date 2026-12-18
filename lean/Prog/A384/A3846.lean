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
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C028
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B008.C000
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
# A384600: Expansion of (1+x-x^2) / (1-x-4*x^2+2*x^3+2*x^4).

The programs for A384600, the canonical program `A384600.P599682406207582073` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384600 has offset 0).

The definition of A384600 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^2)/(1-x-4x^2+2x^3+2x^4))` (program `A384600.P599682406207582073`, by `A384600.P599682406207582073.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384600.P599682406207582073

`ogf((1+x-x^2)/(1-x-4x^2+2x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384600

/-- `ogf((1+x-x^2)/(1-x-4x^2+2x^3+2x^4))` -/
def P599682406207582073.Spec : Prop :=
  ∀ n, P599682406207582073.a n = A384600 n

theorem P599682406207582073.correct : P599682406207582073.Spec := by
  intro n
  simp only [A384600]

end A384600

/-! ## A384600.P454294843820414412

`∑[A384599(row(A007590(n)))]`
-/

namespace A384600.P454294843820414412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384599 (SequenceMachineLib.triRow (A007590 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384600.P454294843820414412

namespace A384600

/-- `∑[A384599(row(A007590(n)))]` -/
def P454294843820414412.Spec : Prop :=
  ∀ n, P454294843820414412.a n = A384600 n

end A384600

/-! ## A384600.P2514291640357717638

`A384598(n+1)+A384598(n)-1`
-/

namespace A384600.P2514291640357717638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384598 (n + 1) + (A384598 n - 1)

end

end A384600.P2514291640357717638

namespace A384600

/-- `A384598(n+1)+A384598(n)-1` -/
def P2514291640357717638.Spec : Prop :=
  ∀ n, P2514291640357717638.a n = A384600 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2514291640357717638.correct : P2514291640357717638.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384600, Nat.add_sub_cancel, A384600.P2514291640357717638.a, A384600.P599682406207582073.a, A384598, A384598.P18088159735085619859.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, -1] [1, -1, -4, 2, 2] [1] [1, -1, -4, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -3] [1, -1, -4, 2, 2] [1] [1, -1, -4, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -3] [1, -1, -4, 2, 2] [1] [1, -1, -4, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384600

/-! ## A384600.P4534348009278072677

`abs(Δ[A033999(n)*A384598(n)])-1`
-/

namespace A384600.P4534348009278072677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A384598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - 1

end

end A384600.P4534348009278072677

namespace A384600

/-- `abs(Δ[A033999(n)*A384598(n)])-1` -/
def P4534348009278072677.Spec : Prop :=
  ∀ n, P4534348009278072677.a n = A384600 n

end A384600

/-!
# A384601: Numbers k such that T(k, 1) mod 3 = 1 and T(k, 2) mod 3 = 1, where T is the Wythoff array (A035513).

The programs for A384601, the canonical program `A384601.P401348442793772586` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384601 has offset 1).

The definition of A384601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3335 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A384601.P401348442793772586

`∩[2+3*n, A283769(n+1)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A384601

/-- `∩[2+3*n, A283769(n+1)]` -/
def P401348442793772586.Spec : Prop :=
  ∀ n, (P401348442793772586.a n : ℤ) = A384601 (n + 1)

theorem P401348442793772586.correct : P401348442793772586.Spec := by
  intro n
  simp only [A384601, Nat.add_sub_cancel]

end A384601

/-! ## A384601.P16473407319379707780

`∩[A283769(1+n), A016789(n)]`
-/

namespace A384601.P16473407319379707780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283769 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384601.P16473407319379707780

namespace A384601

/-- `∩[A283769(1+n), A016789(n)]` -/
def P16473407319379707780.Spec : Prop :=
  ∀ n, (P16473407319379707780.a n : ℤ) = A384601 (n + 1)

end A384601

/-! ## A384601.P16660794435039964182

`∩[A283774(1+n), A016789(n)]`
-/

namespace A384601.P16660794435039964182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384601.P16660794435039964182

namespace A384601

/-- `∩[A283774(1+n), A016789(n)]` -/
def P16660794435039964182.Spec : Prop :=
  ∀ n, (P16660794435039964182.a n : ℤ) = A384601 (n + 1)

end A384601

/-! ## A384601.P10306888747856256031

`∩[A283769(n+1), A402293(n)]`
-/

namespace A384601.P10306888747856256031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402293 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384601.P10306888747856256031

namespace A384601

/-- `∩[A283769(n+1), A402293(n)]` -/
def P10306888747856256031.Spec : Prop :=
  ∀ n, (P10306888747856256031.a n : ℤ) = A384601 (n + 1)

end A384601

/-! ## A384601.P11010678029190639868

`∩[A283769(n+1), A283774(n+1)]`
-/

namespace A384601.P11010678029190639868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384601.P11010678029190639868

namespace A384601

/-- `∩[A283769(n+1), A283774(n+1)]` -/
def P11010678029190639868.Spec : Prop :=
  ∀ n, (P11010678029190639868.a n : ℤ) = A384601 (n + 1)

end A384601

/-! ## A384601.P4485851070386076133

`∩[A283774(n+1), A287777(n+1)]`
-/

namespace A384601.P4485851070386076133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384601.P4485851070386076133

namespace A384601

/-- `∩[A283774(n+1), A287777(n+1)]` -/
def P4485851070386076133.Spec : Prop :=
  ∀ n, (P4485851070386076133.a n : ℤ) = A384601 (n + 1)

end A384601

/-! ## A384601.P8784845985606009989

`filter[A283774(n+1), A287773(#)]`
-/

namespace A384601.P8784845985606009989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A287773 (f1 j).toNat = 1) n)

end

end A384601.P8784845985606009989

namespace A384601

/-- `filter[A283774(n+1), A287773(#)]` -/
def P8784845985606009989.Spec : Prop :=
  ∀ n, P8784845985606009989.a n = A384601 (n + 1)

end A384601

/-!
# A384602: Numbers k such that T(k, 1) mod 3 = 1 and T(k, 2) mod 3 = 2, where T is the Wythoff array (A035513).

The programs for A384602, the canonical program `A384602.P2543303186612314594` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384602 has offset 1).

The definition of A384602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3335 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A384602.P2543303186612314594

`∩[3*n+1, A283770(n+1)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A384602

/-- `∩[3*n+1, A283770(n+1)]` -/
def P2543303186612314594.Spec : Prop :=
  ∀ n, (P2543303186612314594.a n : ℤ) = A384602 (n + 1)

theorem P2543303186612314594.correct : P2543303186612314594.Spec := by
  intro n
  simp only [A384602, Nat.add_sub_cancel]

end A384602

/-! ## A384602.P15650934729089079448

`∩[A283770(1+n), A016777(n)]`
-/

namespace A384602.P15650934729089079448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283770 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384602.P15650934729089079448

namespace A384602

/-- `∩[A283770(1+n), A016777(n)]` -/
def P15650934729089079448.Spec : Prop :=
  ∀ n, (P15650934729089079448.a n : ℤ) = A384602 (n + 1)

end A384602

/-! ## A384602.P12355267816461504338

`∩[A283774(1+n), A016777(n)]`
-/

namespace A384602.P12355267816461504338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384602.P12355267816461504338

namespace A384602

/-- `∩[A283774(1+n), A016777(n)]` -/
def P12355267816461504338.Spec : Prop :=
  ∀ n, (P12355267816461504338.a n : ℤ) = A384602 (n + 1)

end A384602

/-! ## A384602.P16163042044887214109

`∩[A283770(n+1), A283774(n+1)]`
-/

namespace A384602.P16163042044887214109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384602.P16163042044887214109

namespace A384602

/-- `∩[A283770(n+1), A283774(n+1)]` -/
def P16163042044887214109.Spec : Prop :=
  ∀ n, (P16163042044887214109.a n : ℤ) = A384602 (n + 1)

end A384602

/-! ## A384602.P6716779884224476517

`∩[A283774(n+1), A287803(n+1)]`
-/

namespace A384602.P6716779884224476517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384602.P6716779884224476517

namespace A384602

/-- `∩[A283774(n+1), A287803(n+1)]` -/
def P6716779884224476517.Spec : Prop :=
  ∀ n, (P6716779884224476517.a n : ℤ) = A384602 (n + 1)

end A384602

/-! ## A384602.P7631039858680159188

`filter[A283774(n+1), A287801(#)]`
-/

namespace A384602.P7631039858680159188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A287801 (f1 j).toNat = 1) n)

end

end A384602.P7631039858680159188

namespace A384602

/-- `filter[A283774(n+1), A287801(#)]` -/
def P7631039858680159188.Spec : Prop :=
  ∀ n, P7631039858680159188.a n = A384602 (n + 1)

end A384602

/-! ## A384602.P14758764043900950363

`∩[A026488(n+1), A283774(n+1)]`
-/

namespace A384602.P14758764043900950363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384602.P14758764043900950363

namespace A384602

/-- `∩[A026488(n+1), A283774(n+1)]` -/
def P14758764043900950363.Spec : Prop :=
  ∀ n, (P14758764043900950363.a n : ℤ) = A384602 (n + 1)

end A384602

/-!
# A384603: Primes preceded and followed by gaps whose quotient (value greater or equal to 1) is less than 2.

The programs for A384603, there is no canonical definition to state claims against.
-/

/-! ## A384603.P13021224764606972549

`filter[A214520(n+1), A181632(#)]`
-/

namespace A384603.P13021224764606972549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181632 (f1 j).toNat = 1) n)

end

end A384603.P13021224764606972549

/-! ## A384603.P13611157569529299609

`∩[A214520(n+1), A355890(n)]`
-/

namespace A384603.P13611157569529299609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355890 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384603.P13611157569529299609

/-! ## A384603.P18273656457073093322

`∩[A085714(n+1), A214520(n+1)]`
-/

namespace A384603.P18273656457073093322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085714 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384603.P18273656457073093322

/-! ## A384603.P6216610536327668599

`∩[A113619(n+1), A214520(n+1)]`
-/

namespace A384603.P6216610536327668599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384603.P6216610536327668599

/-! ## A384603.P2584905869066397059

`∩[A175141(n+1), A214520(n+1)]`
-/

namespace A384603.P2584905869066397059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175141 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384603.P2584905869066397059

/-!
# A384604: Expansion of (1-x^2) / (1-x-4*x^2+2*x^3).

The programs for A384604, the canonical program `A384604.P880113992115688430` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384604 has offset 0).

The definition of A384604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-x-4x^2+2x^3))` (program `A384604.P880113992115688430`, by `A384604.P880113992115688430.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384604.P880113992115688430

`ogf((1-x^2)/(1-x-4x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384604

/-- `ogf((1-x^2)/(1-x-4x^2+2x^3))` -/
def P880113992115688430.Spec : Prop :=
  ∀ n, P880113992115688430.a n = A384604 n

theorem P880113992115688430.correct : P880113992115688430.Spec := by
  intro n
  simp only [A384604]

end A384604

/-! ## A384604.P329595996021473554

`a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A384604.P329595996021473554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 2 * a (n - 3)

end

end A384604.P329595996021473554

namespace A384604

/-- `a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P329595996021473554.Spec : Prop :=
  ∀ n, P329595996021473554.a n = A384604 n

/-- Found by the tactic `generating_function`. -/
theorem P329595996021473554.correct : P329595996021473554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384604, Nat.add_sub_cancel, A384604.P329595996021473554.a, A384604.P880113992115688430.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A384604

/-! ## A384604.P3827523400789318152

`A324705(A148051(n))`
-/

namespace A384604.P3827523400789318152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (A148051 n).toNat

end

end A384604.P3827523400789318152

namespace A384604

/-- `A324705(A148051(n))` -/
def P3827523400789318152.Spec : Prop :=
  ∀ n, P3827523400789318152.a n = A384604 n

end A384604

/-!
# A384605: Expansion of (1+x) / (1-x-4*x^2+2*x^3).

The programs for A384605, the canonical program `A384605.P4452811739406627335` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384605 has offset 0).

The definition of A384605 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x-4x^2+2x^3))` (program `A384605.P4452811739406627335`, by `A384605.P4452811739406627335.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384605.P4452811739406627335

`ogf((1+x)/(1-x-4x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384605

/-- `ogf((1+x)/(1-x-4x^2+2x^3))` -/
def P4452811739406627335.Spec : Prop :=
  ∀ n, P4452811739406627335.a n = A384605 n

theorem P4452811739406627335.correct : P4452811739406627335.Spec := by
  intro n
  simp only [A384605]

end A384605

/-! ## A384605.P3812924813707091167

`a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A384605.P3812924813707091167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 2 * a (n - 3)

end

end A384605.P3812924813707091167

namespace A384605

/-- `a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P3812924813707091167.Spec : Prop :=
  ∀ n, P3812924813707091167.a n = A384605 n

/-- Found by the tactic `generating_function`. -/
theorem P3812924813707091167.correct : P3812924813707091167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384605, Nat.add_sub_cancel, A384605.P3812924813707091167.a, A384605.P4452811739406627335.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A384605

/-! ## A384605.P16423259726581381937

`∑[A384604(n)]`
-/

namespace A384605.P16423259726581381937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384605.P16423259726581381937

namespace A384605

/-- `∑[A384604(n)]` -/
def P16423259726581381937.Spec : Prop :=
  ∀ n, P16423259726581381937.a n = A384605 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16423259726581381937.correct : P16423259726581381937.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384605, Nat.add_sub_cancel, A384605.P16423259726581381937.f1, A384605.P16423259726581381937.a, A384605.P4452811739406627335.a, A384604, A384604.P880113992115688430.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -1, -4, 2] [1, -1] [1, -2, -3, 6, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -1, -4, 2] [1] [1, -1, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384605

/-! ## A384605.P11950990534101462844

`A384604(A000027(n))+a(n-1)` with `a(0)=1`
-/

namespace A384605.P11950990534101462844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A384604 (A000027 n).toNat + a (n - 1)

end

end A384605.P11950990534101462844

namespace A384605

/-- `A384604(A000027(n))+a(n-1)` -/
def P11950990534101462844.Spec : Prop :=
  ∀ n, P11950990534101462844.a n = A384605 n

end A384605

/-! ## A384605.P630732437086437184

`Δ[A288476(n)/2]`
-/

namespace A384605.P630732437086437184
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288476 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A384605.P630732437086437184

namespace A384605

/-- `Δ[A288476(n)/2]` -/
def P630732437086437184.Spec : Prop :=
  ∀ n, P630732437086437184.a n = (A384605 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P630732437086437184.correct : P630732437086437184.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384605, Nat.add_sub_cancel, A384605.P630732437086437184.f1, A384605.P630732437086437184.a, A384605.P4452811739406627335.a, A288476, A288476.P13630088843723702482.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -1, -4, 2] [1] [1, -1, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384605

/-!
# A384606: Possible values for the number of groups of order equal to a prime power, in order of first appearance.

The programs for A384606, there is no canonical definition to state claims against.
-/

/-! ## A384606.P11146858929320326595

`record[A066083(1+n)]`
-/

namespace A384606.P11146858929320326595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066083 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A384606.P11146858929320326595

/-! ## A384606.P1812412015930241630

`A066083(2^(n+1))`
-/

namespace A384606.P1812412015930241630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066083 (2 ^ (n + 1))

end

end A384606.P1812412015930241630

/-!
# A384607: Possible values for the number of groups of order equal to a prime power, in order of size.

The programs for A384607, there is no canonical definition to state claims against.
-/

/-! ## A384607.P552154596631591065

`∩[A349150(n+1), A384609(n+1)]`
-/

namespace A384607.P552154596631591065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384607.P552154596631591065

/-!
# A384611: Expansion of (1+2*x-x^3) / (1-5*x^2+2*x^4).

The programs for A384611, the canonical program `A384611.P17716463358878510133` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384611 has offset 0).

The definition of A384611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-x^3)/(1-5x^2+2x^4))` (program `A384611.P17716463358878510133`, by `A384611.P17716463358878510133.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384611.P17716463358878510133

`ogf((1+2x-x^3)/(1-5x^2+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384611

/-- `ogf((1+2x-x^3)/(1-5x^2+2x^4))` -/
def P17716463358878510133.Spec : Prop :=
  ∀ n, P17716463358878510133.a n = A384611 n

theorem P17716463358878510133.correct : P17716463358878510133.Spec := by
  intro n
  simp only [A384611]

end A384611

/-! ## A384611.P8663616739095400439

`A079162(n)+A005824(n+1)`
-/

namespace A384611.P8663616739095400439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079162 n + A005824 (n + 1)

end

end A384611.P8663616739095400439

namespace A384611

/-- `A079162(n)+A005824(n+1)` -/
def P8663616739095400439.Spec : Prop :=
  ∀ n, P8663616739095400439.a n = A384611 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8663616739095400439.correct : P8663616739095400439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384611, Nat.add_sub_cancel, A384611.P8663616739095400439.a, A384611.P17716463358878510133.a, A005824, A005824.P4946524699460849175.a, A079162, A079162.P697791653568111685.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 0, -1] [1, 0, -5, 0, 2] [1] [1, 0, -5, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384611

/-! ## A384611.P679621405783924891

`A079162(n+2)/2`
-/

namespace A384611.P679621405783924891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079162 (n + 2) : ℚ) / 2

end

end A384611.P679621405783924891

namespace A384611

/-- `A079162(n+2)/2` -/
def P679621405783924891.Spec : Prop :=
  ∀ n, P679621405783924891.a n = (A384611 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P679621405783924891.correct : P679621405783924891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384611, Nat.add_sub_cancel, A384611.P679621405783924891.a, A384611.P17716463358878510133.a, A079162, A079162.P697791653568111685.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 0, -1] [1, 0, -5, 0, 2] [1] [1, 0, -5, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384611

/-! ## A384611.P7615908270414666164

`A285600(a(n-2)+1)-2` with `a(0)=1, a(1)=2`
-/

namespace A384611.P7615908270414666164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A285600 (a (n - 2) + 1).toNat - 2

end

end A384611.P7615908270414666164

namespace A384611

/-- `A285600(a(n-2)+1)-2` -/
def P7615908270414666164.Spec : Prop :=
  ∀ n, P7615908270414666164.a n = A384611 n

end A384611

/-! ## A384611.P8221939617372949962

`A014682(A079162(n+2))`
-/

namespace A384611.P8221939617372949962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A079162 (n + 2)).toNat

end

end A384611.P8221939617372949962

namespace A384611

/-- `A014682(A079162(n+2))` -/
def P8221939617372949962.Spec : Prop :=
  ∀ n, P8221939617372949962.a n = A384611 n

end A384611

/-!
# A384613: Number of rooted ordered trees with n non-root nodes such that all leaf nodes can be k different colors where k is the degree of their parent node.

The programs for A384613, there is no canonical definition to state claims against.
-/

/-! ## A384613.P8831388038692307091

`A062108(C(n²+1, n))`
-/

namespace A384613.P8831388038692307091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062108 (Nat.choose (n ^ 2 + 1) n)

end

end A384613.P8831388038692307091

/-!
# A384614: Expansion of (1+x+x^2) / (1-x-3*x^2).

The programs for A384614, the canonical program `A384614.P1186288960258121026` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384614 has offset 0).

The definition of A384614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2)/(1-x-3x^2))` (program `A384614.P1186288960258121026`, by `A384614.P1186288960258121026.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384614.P1186288960258121026

`ogf((1+x+x^2)/(1-x-3x^2))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384614

/-- `ogf((1+x+x^2)/(1-x-3x^2))` -/
def P1186288960258121026.Spec : Prop :=
  ∀ n, P1186288960258121026.a n = A384614 n

theorem P1186288960258121026.correct : P1186288960258121026.Spec := by
  intro n
  simp only [A384614]

end A384614

/-! ## A384614.P14324946771187840351

`3*a(n-2)+a(n-1)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A384614.P14324946771187840351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 * a (n - 2) + a (n - 1)

end

end A384614.P14324946771187840351

namespace A384614

/-- `3*a(n-2)+a(n-1)` -/
def P14324946771187840351.Spec : Prop :=
  ∀ n, (P14324946771187840351.a n : ℤ) = A384614 n

/-- Found by the tactic `generating_function`. -/
theorem P14324946771187840351.correct : P14324946771187840351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384614, Nat.add_sub_cancel, A384614.P14324946771187840351.a, A384614.P1186288960258121026.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A384614

/-! ## A384614.P6737174559517357211

`lcm(3, a(n-2)+a(n-1)/3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A384614.P6737174559517357211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  Int.lcm 3 (SequenceMachineLib.roundAway ((a (n - 2) : ℚ) + (a (n - 1) : ℚ) / 3))

end

end A384614.P6737174559517357211

namespace A384614

/-- `lcm(3, a(n-2)+a(n-1)/3)` -/
def P6737174559517357211.Spec : Prop :=
  ∀ n, (P6737174559517357211.a n : ℤ) = A384614 n

end A384614

/-! ## A384614.P8528366529863496918

`abs(Δ[3*a(n-2)-a(n-1)])` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A384614.P8528366529863496918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  3 * f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A384614.P8528366529863496918

namespace A384614

/-- `abs(Δ[3*a(n-2)-a(n-1)])` -/
def P8528366529863496918.Spec : Prop :=
  ∀ n, P8528366529863496918.a n = A384614 n

end A384614

/-! ## A384614.P6508687849331369472

`3-(3*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A384614.P6508687849331369472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 - (3 * (1 - a (n - 2)) - a (n - 1))

end

end A384614.P6508687849331369472

namespace A384614

/-- `3-(3*(1-a(n-2))-a(n-1))` -/
def P6508687849331369472.Spec : Prop :=
  ∀ n, P6508687849331369472.a n = A384614 n

/-- Found by the tactic `generating_function`. -/
theorem P6508687849331369472.correct : P6508687849331369472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384614, Nat.add_sub_cancel, A384614.P6508687849331369472.a, A384614.P1186288960258121026.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A384614

/-! ## A384614.P4121808088616088052

`A040000(n)*A105476(n)`
-/

namespace A384614.P4121808088616088052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A105476 n

end

end A384614.P4121808088616088052

namespace A384614

/-- `A040000(n)*A105476(n)` -/
def P4121808088616088052.Spec : Prop :=
  ∀ n, P4121808088616088052.a n = A384614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4121808088616088052.correct : P4121808088616088052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384614] [A384614.P4121808088616088052.a, A384614.P1186288960258121026.a] [A040000, A040000.P13981935369101830614.a, A105476, A105476.P5613325516819084270.a]

end A384614

/-! ## A384614.P9374181393299790708

`A036453(n+1)*A105476(n)`
-/

namespace A384614.P9374181393299790708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A105476 n

end

end A384614.P9374181393299790708

namespace A384614

/-- `A036453(n+1)*A105476(n)` -/
def P9374181393299790708.Spec : Prop :=
  ∀ n, P9374181393299790708.a n = A384614 n

end A384614

/-! ## A384614.P7141477504220240520

`A020639(A006093(n+1))*A105476(n)`
-/

namespace A384614.P7141477504220240520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A006093 (n + 1)).toNat * A105476 n

end

end A384614.P7141477504220240520

namespace A384614

/-- `A020639(A006093(n+1))*A105476(n)` -/
def P7141477504220240520.Spec : Prop :=
  ∀ n, P7141477504220240520.a n = A384614 n

end A384614

/-! ## A384614.P13329984283299680640

`A006130(n)+A006138(n)-A105476(n)`
-/

namespace A384614.P13329984283299680640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006130 n + (A006138 n - A105476 n)

end

end A384614.P13329984283299680640

namespace A384614

/-- `A006130(n)+A006138(n)-A105476(n)` -/
def P13329984283299680640.Spec : Prop :=
  ∀ n, P13329984283299680640.a n = A384614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13329984283299680640.correct : P13329984283299680640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384614] [A384614.P13329984283299680640.a, A384614.P1186288960258121026.a] [A006130, A006130.P11919030218141454006.a, A006138, A006138.P15860689588633707279.a, A105476, A105476.P5613325516819084270.a]

end A384614

/-! ## A384614.P518609778377338499

`A105476(n)+A105476(n)-A000007(n)`
-/

namespace A384614.P518609778377338499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105476 n + (A105476 n - A000007 n)

end

end A384614.P518609778377338499

namespace A384614

/-- `A105476(n)+A105476(n)-A000007(n)` -/
def P518609778377338499.Spec : Prop :=
  ∀ n, P518609778377338499.a n = A384614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P518609778377338499.correct : P518609778377338499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384614] [A384614.P518609778377338499.a, A384614.P1186288960258121026.a] [A000007, A000007.P6599383543502402472.a, A105476, A105476.P5613325516819084270.a]

end A384614

/-!
# A384617: E.g.f. A(x) satisfies A(x) = exp( x/A(-x*A(x))^2 ).

The programs for A384617, there is no canonical definition to state claims against.
-/

/-! ## A384617.P2484109864176005353

`A384808(∑[n+1]+n)`
-/

namespace A384617.P2484109864176005353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384808 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A384617.P2484109864176005353

/-!
# A384619: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of (B(x)/x)^k, where B(x) is the g.f. of A213591.

The programs for A384619, there is no canonical definition to state claims against.
-/

/-! ## A384619.P17253184945806577817

`A382019(A396972(n+1))`
-/

namespace A384619.P17253184945806577817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382019 (A396972 (n + 1)).toNat

end

end A384619.P17253184945806577817

/-! ## A384619.P18189842077015366695

`A340798(n)-A178798(A046974(n))`
-/

namespace A384619.P18189842077015366695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340798 n - A178798 (A046974 n).toNat

end

end A384619.P18189842077015366695

/-! ## A384619.P3550800314490982871

`A394901(n)/A279061(A007755(n+1))`
-/

namespace A384619.P3550800314490982871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A394901 n : ℚ) / (A279061 (A007755 (n + 1)).toNat : ℚ)

end

end A384619.P3550800314490982871

/-!
# A384620: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of (B(x)/x)^k, where B(x) is the g.f. of A213639.

The programs for A384620, there is no canonical definition to state claims against.
-/

/-! ## A384620.P6486124506083946528

`A381592(n)+A291652(n)-A000523(2^A392378(n))`
-/

namespace A384620.P6486124506083946528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381592 n + A291652 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384620.P6486124506083946528

/-! ## A384620.P45945260346065319

`A381592(n)+A378320(n)-A000523(2^A392378(n))`
-/

namespace A384620.P45945260346065319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381592 n + A378320 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384620.P45945260346065319

/-! ## A384620.P7216449463676389623

`A381592(n)+A381566(n)-A000523(2^A392378(n))`
-/

namespace A384620.P7216449463676389623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381592 n + A381566 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384620.P7216449463676389623

/-! ## A384620.P5783993360572333626

`A381592(n)+A000523(2^A392378(n))-A384581(n)`
-/

namespace A384620.P5783993360572333626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381592 n + A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat - A384581 n

end

end A384620.P5783993360572333626

/-! ## A384620.P15194509545864826456

`A384864(n)+A381592(n)-A000523(2^A392378(n))`
-/

namespace A384620.P15194509545864826456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384864 n + A381592 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384620.P15194509545864826456

/-!
# A384621: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of (B(x)/x)^k, where B(x) is the g.f. of A376176.

The programs for A384621, there is no canonical definition to state claims against.
-/

/-! ## A384621.P10856407175452231331

`A072088(A384721(n))+A010051(A069535(n+4))`
-/

namespace A384621.P10856407175452231331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A384721 n).toNat + A010051 (A069535 (n + 4)).toNat

end

end A384621.P10856407175452231331

/-! ## A384621.P2423768396297716242

`A316866(A053615(3*n+1))+A072088(A384721(n))`
-/

namespace A384621.P2423768396297716242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316866 (A053615 (3 * n + 1)).toNat + A072088 (A384721 n).toNat

end

end A384621.P2423768396297716242

/-! ## A384621.P6695959653672943452

`A185213(A355427(n))+A118354(n)`
-/

namespace A384621.P6695959653672943452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185213 (A355427 n).toNat + A118354 n

end

end A384621.P6695959653672943452

/-! ## A384621.P7591761106618119633

`A396973(n+1)+A010051(A211561(3*n+4))`
-/

namespace A384621.P7591761106618119633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396973 (n + 1) + A010051 (A211561 (3 * n + 4)).toNat

end

end A384621.P7591761106618119633

/-! ## A384621.P7689195389939765667

`A185213(A111528(n))+A118354(n)`
-/

namespace A384621.P7689195389939765667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185213 (A111528 n).toNat + A118354 n

end

end A384621.P7689195389939765667

/-!
# A384622: G.f. A(x) satisfies A(x) = 1/( 1 - x*A(x) * A(x*A(x))^5 ).

The programs for A384622, there is no canonical definition to state claims against.
-/

/-! ## A384622.P14081891880861928992

`A384623(∑[n+2]-1)`
-/

namespace A384622.P14081891880861928992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384623 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A384622.P14081891880861928992

/-!
# A384623: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A384622.

The programs for A384623, there is no canonical definition to state claims against.
-/

/-! ## A384623.P4382579717222854230

`or(A265521(A355427(n)), A396995(n+1))`
-/

namespace A384623.P4382579717222854230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A265521 (A355427 n).toNat) (A396995 (n + 1))

end

end A384623.P4382579717222854230

/-!
# A384626: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A143426.

The programs for A384626, there is no canonical definition to state claims against.
-/

/-! ## A384626.P1650715066686169803

`A384651(n)-A125005(A326323(n))`
-/

namespace A384626.P1650715066686169803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n - A125005 (A326323 n).toNat

end

end A384626.P1650715066686169803

/-! ## A384626.P12772596287508462418

`A384651(n)-A089311(A094544(n))`
-/

namespace A384626.P12772596287508462418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n - A089311 (A094544 n).toNat

end

end A384626.P12772596287508462418

/-! ## A384626.P7885437306292641503

`A384651(n)-A025469(A163661(n))`
-/

namespace A384626.P7885437306292641503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n - A025469 (A163661 n).toNat

end

end A384626.P7885437306292641503

/-! ## A384626.P6169062942144328013

`A384651(n)-A277160(A156953(n))`
-/

namespace A384626.P6169062942144328013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n - A277160 (A156953 n).toNat

end

end A384626.P6169062942144328013

/-! ## A384626.P8628272218195489296

`A384651(n)-A293162(A384945(n)²)`
-/

namespace A384626.P8628272218195489296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n - A293162 (A384945 n ^ 2).toNat

end

end A384626.P8628272218195489296

/-!
# A384627: Decimal expansion of 1/998001.

The programs for A384627, there is no canonical definition to state claims against.
-/

/-! ## A384627.P10410284434007291654

`∑{d}[5*a(n-3), log2(gcd(2, #))]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=-1, a(5)=2, a(6)=1`
-/

namespace A384627.P10410284434007291654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, -1, 2, 1] fun n f1 =>
  5 * f1 (n - 3)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Real.logb 2 (Nat.gcd 2 d : ℝ)

end

end A384627.P10410284434007291654

/-! ## A384627.P11683336777686964930

`runs[A128046(n+2)]-1`
-/

namespace A384627.P11683336777686964930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128046 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A384627.P11683336777686964930

/-! ## A384627.P3380321387917947862

`Δ[(floor(n/3)*(floor(n/3)-1)/2)%A066730(n+1)]`
-/

namespace A384627.P3380321387917947862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 3⌋ * (⌊(n : ℚ) / 3⌋ - 1) : ℚ) / 2)) (A066730 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A384627.P3380321387917947862

/-! ## A384627.P4607344484439486419

`Δ[A211534(n)%A357862(2*(n+2))]`
-/

namespace A384627.P4607344484439486419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211534 n) (A357862 (2 * (n + 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A384627.P4607344484439486419

/-! ## A384627.P14444236997516270870

`∑{d}[n+1, A085979(#)*A201060((n+1)/#)]`
-/

namespace A384627.P14444236997516270870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A085979 d * A201060 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A384627.P14444236997516270870

/-!
# A384628: a(n) = Sum_{k = 1..n} gcd(n, floor(n / k)).

The programs for A384628, the canonical program `A384628.P13926361255697979705` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384628 has offset 1).

The definition of A384628 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd(n+1, floor((n+1)/(#+1)))]` (program `A384628.P13926361255697979705`, by `A384628.P13926361255697979705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384628.P13926361255697979705

`∑{#}[n, gcd(n+1, floor((n+1)/(#+1)))]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384628

/-- `∑{#}[n, gcd(n+1, floor((n+1)/(#+1)))]` -/
def P13926361255697979705.Spec : Prop :=
  ∀ n, (P13926361255697979705.a n : ℤ) = A384628 (n + 1)

theorem P13926361255697979705.correct : P13926361255697979705.Spec := by
  intro n
  simp only [A384628, Nat.add_sub_cancel]

end A384628

/-! ## A384628.P4402026867135381992

`A018804(1+n)-A400361(n+1)`
-/

namespace A384628.P4402026867135381992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018804 (1 + n) - A400361 (n + 1)

end

end A384628.P4402026867135381992

namespace A384628

/-- `A018804(1+n)-A400361(n+1)` -/
def P4402026867135381992.Spec : Prop :=
  ∀ n, P4402026867135381992.a n = A384628 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4402026867135381992.correct : P4402026867135381992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384628] [A384628.P4402026867135381992.a, A384628.P13926361255697979705.f1, A384628.P13926361255697979705.a] [A018804, A018804.P4748681952283325633.f1, A018804.P4748681952283325633.a, A400361, A400361.P1889396071312864242.a]

end A384628

/-! ## A384628.P13105954084787113115

`Δ[A209981(n)/32]-A400361(n+1)`
-/

namespace A384628.P13105954084787113115
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209981 n : ℚ) / 32

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A400361 (n + 1) : ℚ)

end

end A384628.P13105954084787113115

namespace A384628

/-- `Δ[A209981(n)/32]-A400361(n+1)` -/
def P13105954084787113115.Spec : Prop :=
  ∀ n, P13105954084787113115.a n = (A384628 (n + 1) : ℚ)

end A384628

/-! ## A384628.P10066407315101560252

`∑{d}[n+1, A029935(#)]-A400361(n+1)`
-/

namespace A384628.P10066407315101560252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029935 d - A400361 (n + 1)

end

end A384628.P10066407315101560252

namespace A384628

/-- `∑{d}[n+1, A029935(#)]-A400361(n+1)` -/
def P10066407315101560252.Spec : Prop :=
  ∀ n, P10066407315101560252.a n = A384628 (n + 1)

end A384628

/-! ## A384628.P7710689164711589978

`∑[Δ[A209295(n)]-1]-A400361(n+1)`
-/

namespace A384628.P7710689164711589978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A400361 (n + 1)

end

end A384628.P7710689164711589978

namespace A384628

/-- `∑[Δ[A209295(n)]-1]-A400361(n+1)` -/
def P7710689164711589978.Spec : Prop :=
  ∀ n, P7710689164711589978.a n = A384628 (n + 1)

end A384628

/-! ## A384628.P1614466285884131624

`A006579(n+1)+1+n-A400361(n+1)`
-/

namespace A384628.P1614466285884131624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006579 (n + 1) + 1 + (n : ℤ) - A400361 (n + 1)

end

end A384628.P1614466285884131624

namespace A384628

/-- `A006579(n+1)+1+n-A400361(n+1)` -/
def P1614466285884131624.Spec : Prop :=
  ∀ n, P1614466285884131624.a n = A384628 (n + 1)

end A384628

/-! ## A384628.P9602248789260832979

`A209295(n+1)-(n+1)-A400361(n+1)`
-/

namespace A384628.P9602248789260832979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 (n + 1) - (n + 1 : ℤ) - A400361 (n + 1)

end

end A384628.P9602248789260832979

namespace A384628

/-- `A209295(n+1)-(n+1)-A400361(n+1)` -/
def P9602248789260832979.Spec : Prop :=
  ∀ n, P9602248789260832979.a n = A384628 (n + 1)

end A384628

/-! ## A384628.P12791498972729352261

`(A344598(n+1)+n+1)/2-A400361(n+1)`
-/

namespace A384628.P12791498972729352261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344598 (n + 1) + (n + 1 : ℤ) : ℚ) / 2 - (A400361 (n + 1) : ℚ)

end

end A384628.P12791498972729352261

namespace A384628

/-- `(A344598(n+1)+n+1)/2-A400361(n+1)` -/
def P12791498972729352261.Spec : Prop :=
  ∀ n, P12791498972729352261.a n = (A384628 (n + 1) : ℚ)

end A384628

/-! ## A384628.P12788463146109135383

`A396514(n+1)+A000203(n+1)-A400361(n+1)`
-/

namespace A384628.P12788463146109135383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396514 (n + 1) + A000203 (n + 1) - A400361 (n + 1)

end

end A384628.P12788463146109135383

namespace A384628

/-- `A396514(n+1)+A000203(n+1)-A400361(n+1)` -/
def P12788463146109135383.Spec : Prop :=
  ∀ n, P12788463146109135383.a n = A384628 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12788463146109135383.correct : P12788463146109135383.Spec := by
  intro n
  simp only [A384628, Nat.add_sub_cancel, A384628.P12788463146109135383.a, A384628.P13926361255697979705.f1, A384628.P13926361255697979705.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A396514, A396514.P190034944072554770.a, A400361, A400361.P1889396071312864242.a, A018804, A018804.P4748681952283325633.f1, A018804.P4748681952283325633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A384628

/-! ## A384628.P12818051717852533757

`∑{d}[n+1, #*A000005(#)*A008683((n+1)/#)]-A400361(n+1)`
-/

namespace A384628.P12818051717852533757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A000005 d * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat - A400361 (n + 1)

end

end A384628.P12818051717852533757

namespace A384628

/-- `∑{d}[n+1, #*A000005(#)*A008683((n+1)/#)]-A400361(n+1)` -/
def P12818051717852533757.Spec : Prop :=
  ∀ n, P12818051717852533757.a n = A384628 (n + 1)

end A384628

/-!
# A384629: Instruction-Limited Busy Beaver Sequence: BBi(n). Maximum number of steps that an n-instruction Turing machine (allowing any number of states and symbols) can take on an initially blank tape before eventually halting.

The programs for A384629, there is no canonical definition to state claims against.
-/

/-! ## A384629.P10568060743564951687

`A232194(A151050(n))`
-/

namespace A384629.P10568060743564951687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232194 (A151050 n).toNat

end

end A384629.P10568060743564951687

/-! ## A384629.P7260097841400230483

`A051889(record[A112331(n+1)]*n)`
-/

namespace A384629.P7260097841400230483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112331 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * (n : ℤ)).toNat

end

end A384629.P7260097841400230483

/-! ## A384629.P8481530181914355351

`A028898(A335508(n))+A003136(n+1)`
-/

namespace A384629.P8481530181914355351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028898 (A335508 n).toNat + A003136 (n + 1)

end

end A384629.P8481530181914355351

/-!
# A384630: Number of self-inverse double cosets in Z_n\S_n/Z_n.

The programs for A384630, there is no canonical definition to state claims against.
-/

/-! ## A384630.P3314430002431371629

`A370666(∑[n]+1)`
-/

namespace A384630.P3314430002431371629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370666 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A384630.P3314430002431371629

/-!
# A384631: Number of self-inverse double cosets in D_n\S_n/D_n.

The programs for A384631, there is no canonical definition to state claims against.
-/

/-! ## A384631.P4102141538649161028

`A138099(A330471(n))+n`
-/

namespace A384631.P4102141538649161028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138099 (A330471 n).toNat + (n : ℤ)

end

end A384631.P4102141538649161028

/-! ## A384631.P2328734735816053435

`A391034(n)+A053821(A004642(n))`
-/

namespace A384631.P2328734735816053435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391034 n + A053821 (A004642 n).toNat

end

end A384631.P2328734735816053435

/-! ## A384631.P10328967829441056220

`A369365(n+1)+A280134(A301677(n))`
-/

namespace A384631.P10328967829441056220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369365 (n + 1) + A280134 (A301677 n).toNat

end

end A384631.P10328967829441056220

/-!
# A384633: Expansion of (1+x-2*x^2-2*x^3) / (1-6*x^2-4*x^3+2*x^4).

The programs for A384633, the canonical program `A384633.P11274361467450250246` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384633 has offset 0).

The definition of A384633 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-2x^2-2x^3)/(1-6x^2-4x^3+2x^4))` (program `A384633.P11274361467450250246`, by `A384633.P11274361467450250246.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384633.P11274361467450250246

`ogf((1+x-2x^2-2x^3)/(1-6x^2-4x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384633

/-- `ogf((1+x-2x^2-2x^3)/(1-6x^2-4x^3+2x^4))` -/
def P11274361467450250246.Spec : Prop :=
  ∀ n, P11274361467450250246.a n = A384633 n

theorem P11274361467450250246.correct : P11274361467450250246.Spec := by
  intro n
  simp only [A384633]

end A384633

/-! ## A384633.P2637366036286557065

`A145265(A005962(n+1))`
-/

namespace A384633.P2637366036286557065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145265 (A005962 (n + 1)).toNat

end

end A384633.P2637366036286557065

namespace A384633

/-- `A145265(A005962(n+1))` -/
def P2637366036286557065.Spec : Prop :=
  ∀ n, P2637366036286557065.a n = A384633 n

end A384633

/-!
# A384634: Expansion of (1+2*x+x^2) / (1-6*x^2-4*x^3+2*x^4).

The programs for A384634, the canonical program `A384634.P12909353126095992854` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384634 has offset 0).

The definition of A384634 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+x^2)/(1-6x^2-4x^3+2x^4))` (program `A384634.P12909353126095992854`, by `A384634.P12909353126095992854.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384634.P12909353126095992854

`ogf((1+2x+x^2)/(1-6x^2-4x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384634

/-- `ogf((1+2x+x^2)/(1-6x^2-4x^3+2x^4))` -/
def P12909353126095992854.Spec : Prop :=
  ∀ n, P12909353126095992854.a n = A384634 n

theorem P12909353126095992854.correct : P12909353126095992854.Spec := by
  intro n
  simp only [A384634]

end A384634

/-! ## A384634.P17896617246962288583

`A061392(A013582(n))`
-/

namespace A384634.P17896617246962288583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061392 (A013582 n).toNat

end

end A384634.P17896617246962288583

namespace A384634

/-- `A061392(A013582(n))` -/
def P17896617246962288583.Spec : Prop :=
  ∀ n, P17896617246962288583.a n = A384634 n

end A384634

/-!
# A384635: Expansion of (1+3*x+2*x^2) / (1-6*x^2-4*x^3+2*x^4).

The programs for A384635, the canonical program `A384635.P11004738581685573394` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384635 has offset 0).

The definition of A384635 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+2x^2)/(1-6x^2-4x^3+2x^4))` (program `A384635.P11004738581685573394`, by `A384635.P11004738581685573394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384635.P11004738581685573394

`ogf((1+3x+2x^2)/(1-6x^2-4x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384635

/-- `ogf((1+3x+2x^2)/(1-6x^2-4x^3+2x^4))` -/
def P11004738581685573394.Spec : Prop :=
  ∀ n, P11004738581685573394.a n = A384635 n

theorem P11004738581685573394.correct : P11004738581685573394.Spec := by
  intro n
  simp only [A384635]

end A384635

/-! ## A384635.P12665745235390652927

`A384634(n+1)-A384633(n+1)`
-/

namespace A384635.P12665745235390652927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384634 (n + 1) - A384633 (n + 1)

end

end A384635.P12665745235390652927

namespace A384635

/-- `A384634(n+1)-A384633(n+1)` -/
def P12665745235390652927.Spec : Prop :=
  ∀ n, P12665745235390652927.a n = A384635 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12665745235390652927.correct : P12665745235390652927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384635, Nat.add_sub_cancel, A384635.P12665745235390652927.a, A384635.P11004738581685573394.a, A384633, A384633.P11274361467450250246.a, A384634, A384634.P12909353126095992854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, 2] [1, 0, -6, -4, 2] [1] [1, 0, -6, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 1] [1, 0, -6, -4, 2] [1] [1, 0, -6, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, -2, -2] [1, 0, -6, -4, 2] [1] [1, 0, -6, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384635

/-! ## A384635.P15587426223586259617

`A268236(A364534(n))+A001906(n+1)`
-/

namespace A384635.P15587426223586259617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268236 (A364534 n).toNat + A001906 (n + 1)

end

end A384635.P15587426223586259617

namespace A384635

/-- `A268236(A364534(n))+A001906(n+1)` -/
def P15587426223586259617.Spec : Prop :=
  ∀ n, P15587426223586259617.a n = A384635 n

end A384635

/-!
# A384637: Consecutive states of the linear congruential pseudo-random number generator 5^13*s mod 2^35 when started at s=1.

The programs for A384637, there is no canonical definition to state claims against.
-/

/-! ## A384637.P7086803775711146288

`A384565(A190991(n))`
-/

namespace A384637.P7086803775711146288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384565 (A190991 n).toNat

end

end A384637.P7086803775711146288

/-!
# A384639: Number of equivalence classes (up to graph homeomorphism) of finite graphs that have an embedding in an orientable surface of genus n which minimally separates the surface (that is, no proper subset of the embedding separates the genus n surface).

The programs for A384639, there is no canonical definition to state claims against.
-/

/-! ## A384639.P11002947346970775230

`∑[A387066(n)]`
-/

namespace A384639.P11002947346970775230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387066 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384639.P11002947346970775230

/-!
# A384640: Expansion of (1-3*x^2) / (1-x-5*x^2+x^3+2*x^4).

The programs for A384640, the canonical program `A384640.P13895661277414295081` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384640 has offset 0).

The definition of A384640 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x^2)/(1-x-5x^2+x^3+2x^4))` (program `A384640.P13895661277414295081`, by `A384640.P13895661277414295081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384640.P13895661277414295081

`ogf((1-3x^2)/(1-x-5x^2+x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384640

/-- `ogf((1-3x^2)/(1-x-5x^2+x^3+2x^4))` -/
def P13895661277414295081.Spec : Prop :=
  ∀ n, P13895661277414295081.a n = A384640 n

theorem P13895661277414295081.correct : P13895661277414295081.Spec := by
  intro n
  simp only [A384640]

end A384640

/-! ## A384640.P18173603634289518364

`A087817(A150027(n))`
-/

namespace A384640.P18173603634289518364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087817 (A150027 n).toNat

end

end A384640.P18173603634289518364

namespace A384640

/-- `A087817(A150027(n))` -/
def P18173603634289518364.Spec : Prop :=
  ∀ n, P18173603634289518364.a n = A384640 n

end A384640

/-! ## A384640.P3446743872427070737

`A087843(A150280(n))`
-/

namespace A384640.P3446743872427070737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087843 (A150280 n).toNat

end

end A384640.P3446743872427070737

namespace A384640

/-- `A087843(A150280(n))` -/
def P3446743872427070737.Spec : Prop :=
  ∀ n, P3446743872427070737.a n = A384640 n

end A384640

/-!
# A384641: Expansion of (1+2*x-x^3) / (1-x-5*x^2+x^3+2*x^4).

The programs for A384641, the canonical program `A384641.P883418741015050253` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384641 has offset 0).

The definition of A384641 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-x^3)/(1-x-5x^2+x^3+2x^4))` (program `A384641.P883418741015050253`, by `A384641.P883418741015050253.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384641.P883418741015050253

`ogf((1+2x-x^3)/(1-x-5x^2+x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384641

/-- `ogf((1+2x-x^3)/(1-x-5x^2+x^3+2x^4))` -/
def P883418741015050253.Spec : Prop :=
  ∀ n, P883418741015050253.a n = A384641 n

theorem P883418741015050253.correct : P883418741015050253.Spec := by
  intro n
  simp only [A384641]

end A384641

/-! ## A384641.P17364959832467536200

`A384642(n+1)/2`
-/

namespace A384641.P17364959832467536200
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384642 (n + 1) : ℚ) / 2

end

end A384641.P17364959832467536200

namespace A384641

/-- `A384642(n+1)/2` -/
def P17364959832467536200.Spec : Prop :=
  ∀ n, P17364959832467536200.a n = (A384641 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17364959832467536200.correct : P17364959832467536200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384641, Nat.add_sub_cancel, A384641.P17364959832467536200.a, A384641.P883418741015050253.a, A384642, A384642.P15225620049367970568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 0, -1] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, -1, 1] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384641

/-! ## A384641.P9362425729763896215

`A273943(A384642(n+1))`
-/

namespace A384641.P9362425729763896215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A384642 (n + 1)).toNat

end

end A384641.P9362425729763896215

namespace A384641

/-- `A273943(A384642(n+1))` -/
def P9362425729763896215.Spec : Prop :=
  ∀ n, P9362425729763896215.a n = A384641 n

end A384641

/-! ## A384641.P10777510417831679418

`A014682(A384642(n+1))`
-/

namespace A384641.P10777510417831679418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A384642 (n + 1)).toNat

end

end A384641.P10777510417831679418

namespace A384641

/-- `A014682(A384642(n+1))` -/
def P10777510417831679418.Spec : Prop :=
  ∀ n, P10777510417831679418.a n = A384641 n

end A384641

/-! ## A384641.P18161548848866543870

`∑[A110654(Δ[A384642(n)])]`
-/

namespace A384641.P18161548848866543870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384642 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384641.P18161548848866543870

namespace A384641

/-- `∑[A110654(Δ[A384642(n)])]` -/
def P18161548848866543870.Spec : Prop :=
  ∀ n, P18161548848866543870.a n = A384641 n

end A384641

/-!
# A384642: Expansion of (1+x-x^2+x^3) / (1-x-5*x^2+x^3+2*x^4).

The programs for A384642, the canonical program `A384642.P15225620049367970568` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384642 has offset 0).

The definition of A384642 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^2+x^3)/(1-x-5x^2+x^3+2x^4))` (program `A384642.P15225620049367970568`, by `A384642.P15225620049367970568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384642.P15225620049367970568

`ogf((1+x-x^2+x^3)/(1-x-5x^2+x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384642

/-- `ogf((1+x-x^2+x^3)/(1-x-5x^2+x^3+2x^4))` -/
def P15225620049367970568.Spec : Prop :=
  ∀ n, P15225620049367970568.a n = A384642 n

theorem P15225620049367970568.correct : P15225620049367970568.Spec := by
  intro n
  simp only [A384642]

end A384642

/-! ## A384642.P5665941045203160149

`A384641(n+1)-(A384641(n)+A384640(n+1))`
-/

namespace A384642.P5665941045203160149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384641 (n + 1) - (A384641 n + A384640 (n + 1))

end

end A384642.P5665941045203160149

namespace A384642

/-- `A384641(n+1)-(A384641(n)+A384640(n+1))` -/
def P5665941045203160149.Spec : Prop :=
  ∀ n, P5665941045203160149.a n = A384642 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5665941045203160149.correct : P5665941045203160149.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384642, Nat.add_sub_cancel, A384642.P5665941045203160149.a, A384642.P15225620049367970568.a, A384640, A384640.P13895661277414295081.a, A384641, A384641.P883418741015050253.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, -1, 1] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 0, -1] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -3] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 0, -1] [1, -1, -5, 1, 2] [1] [1, -1, -5, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384642

/-! ## A384642.P15438212466708742162

`A318186(A006727(n))`
-/

namespace A384642.P15438212466708742162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318186 (A006727 n).toNat

end

end A384642.P15438212466708742162

namespace A384642

/-- `A318186(A006727(n))` -/
def P15438212466708742162.Spec : Prop :=
  ∀ n, P15438212466708742162.a n = A384642 n

end A384642

/-!
# A384643: Consecutive states of the linear congruential pseudo-random number generator for Simula on the UNIVAC when started at 1.

The programs for A384643, there is no canonical definition to state claims against.
-/

/-! ## A384643.P4681047395674035232

`A384565(15*n+1)`
-/

namespace A384643.P4681047395674035232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384565 (15 * n + 1)

end

end A384643.P4681047395674035232

/-!
# A384646: Expansion of (1+x) / (1-x-5*x^2-2*x^3).

The programs for A384646, the canonical program `A384646.P16657342197962963062` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384646 has offset 0).

The definition of A384646 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x-5x^2-2x^3))` (program `A384646.P16657342197962963062`, by `A384646.P16657342197962963062.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384646.P16657342197962963062

`ogf((1+x)/(1-x-5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384646

/-- `ogf((1+x)/(1-x-5x^2-2x^3))` -/
def P16657342197962963062.Spec : Prop :=
  ∀ n, P16657342197962963062.a n = A384646 n

theorem P16657342197962963062.correct : P16657342197962963062.Spec := by
  intro n
  simp only [A384646]

end A384646

/-! ## A384646.P819832123781678719

`A384648(n)-a(n-1)` with `a(0)=1`
-/

namespace A384646.P819832123781678719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A384648 n - a (n - 1)

end

end A384646.P819832123781678719

namespace A384646

/-- `A384648(n)-a(n-1)` -/
def P819832123781678719.Spec : Prop :=
  ∀ n, P819832123781678719.a n = A384646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P819832123781678719.correct : P819832123781678719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384646] [A384646.P819832123781678719.a, A384646.P16657342197962963062.a] [A384648, A384648.P5178255457906667526.a]

end A384646

/-! ## A384646.P14553157944436217673

`A353964(n)+A384647(n)-A384648(n)`
-/

namespace A384646.P14553157944436217673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353964 n + (A384647 n - A384648 n)

end

end A384646.P14553157944436217673

namespace A384646

/-- `A353964(n)+A384647(n)-A384648(n)` -/
def P14553157944436217673.Spec : Prop :=
  ∀ n, P14553157944436217673.a n = A384646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14553157944436217673.correct : P14553157944436217673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384646] [A384646.P14553157944436217673.a, A384646.P16657342197962963062.a] [A353964, A353964.P6284179531875313662.a, A384647, A384647.P6222566480754992603.a, A384648, A384648.P5178255457906667526.a]

end A384646

/-! ## A384646.P3890874732480480910

`A384647(n)+A384647(n)-A353964(n+1)`
-/

namespace A384646.P3890874732480480910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384647 n + (A384647 n - A353964 (n + 1))

end

end A384646.P3890874732480480910

namespace A384646

/-- `A384647(n)+A384647(n)-A353964(n+1)` -/
def P3890874732480480910.Spec : Prop :=
  ∀ n, P3890874732480480910.a n = A384646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3890874732480480910.correct : P3890874732480480910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384646] [A384646.P3890874732480480910.a, A384646.P16657342197962963062.a] [A353964, A353964.P6284179531875313662.a, A384647, A384647.P6222566480754992603.a]

end A384646

/-! ## A384646.P15032414867444054525

`A384648(n+1)-(A384648(n)+A384647(n))`
-/

namespace A384646.P15032414867444054525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384648 (n + 1) - (A384648 n + A384647 n)

end

end A384646.P15032414867444054525

namespace A384646

/-- `A384648(n+1)-(A384648(n)+A384647(n))` -/
def P15032414867444054525.Spec : Prop :=
  ∀ n, P15032414867444054525.a n = A384646 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15032414867444054525.correct : P15032414867444054525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384646, Nat.add_sub_cancel, A384646.P15032414867444054525.a, A384646.P16657342197962963062.a, A384647, A384647.P6222566480754992603.a, A384648, A384648.P5178255457906667526.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384646

/-! ## A384646.P16483912582915076934

`A384648(n+1)-(A353964(n+1)+A353964(n))`
-/

namespace A384646.P16483912582915076934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384648 (n + 1) - (A353964 (n + 1) + A353964 n)

end

end A384646.P16483912582915076934

namespace A384646

/-- `A384648(n+1)-(A353964(n+1)+A353964(n))` -/
def P16483912582915076934.Spec : Prop :=
  ∀ n, P16483912582915076934.a n = A384646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16483912582915076934.correct : P16483912582915076934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384646] [A384646.P16483912582915076934.a, A384646.P16657342197962963062.a] [A353964, A353964.P6284179531875313662.a, A384648, A384648.P5178255457906667526.a]

end A384646

/-! ## A384646.P10565493513989682151

`∑{#}[n, (-1)^(n-#)*C(n, #)*A088132(#)]`
-/

namespace A384646.P10565493513989682151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A088132 k : ℚ)

end

end A384646.P10565493513989682151

namespace A384646

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A088132(#)]` -/
def P10565493513989682151.Spec : Prop :=
  ∀ n, P10565493513989682151.a n = (A384646 n : ℚ)

end A384646

/-!
# A384647: Expansion of (1+3*x+x^2) / (1-x-5*x^2-2*x^3).

The programs for A384647, the canonical program `A384647.P6222566480754992603` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384647 has offset 0).

The definition of A384647 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+x^2)/(1-x-5x^2-2x^3))` (program `A384647.P6222566480754992603`, by `A384647.P6222566480754992603.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384647.P6222566480754992603

`ogf((1+3x+x^2)/(1-x-5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384647

/-- `ogf((1+3x+x^2)/(1-x-5x^2-2x^3))` -/
def P6222566480754992603.Spec : Prop :=
  ∀ n, P6222566480754992603.a n = A384647 n

theorem P6222566480754992603.correct : P6222566480754992603.Spec := by
  intro n
  simp only [A384647]

end A384647

/-! ## A384647.P17989879991916249823

`A384646(1+n)-A384648(n)`
-/

namespace A384647.P17989879991916249823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384646 (1 + n) - A384648 n

end

end A384647.P17989879991916249823

namespace A384647

/-- `A384646(1+n)-A384648(n)` -/
def P17989879991916249823.Spec : Prop :=
  ∀ n, P17989879991916249823.a n = A384647 n

end A384647

/-! ## A384647.P15297448348584701566

`A384646(n)-(A353964(n)-A384648(n))`
-/

namespace A384647.P15297448348584701566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384646 n - (A353964 n - A384648 n)

end

end A384647.P15297448348584701566

namespace A384647

/-- `A384646(n)-(A353964(n)-A384648(n))` -/
def P15297448348584701566.Spec : Prop :=
  ∀ n, P15297448348584701566.a n = A384647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15297448348584701566.correct : P15297448348584701566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384647] [A384647.P15297448348584701566.a, A384647.P6222566480754992603.a] [A353964, A353964.P6284179531875313662.a, A384646, A384646.P16657342197962963062.a, A384648, A384648.P5178255457906667526.a]

end A384647

/-! ## A384647.P13033818074466410257

`A353964(n+1)+A353964(n)-A384648(n)`
-/

namespace A384647.P13033818074466410257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353964 (n + 1) + (A353964 n - A384648 n)

end

end A384647.P13033818074466410257

namespace A384647

/-- `A353964(n+1)+A353964(n)-A384648(n)` -/
def P13033818074466410257.Spec : Prop :=
  ∀ n, P13033818074466410257.a n = A384647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13033818074466410257.correct : P13033818074466410257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384647] [A384647.P13033818074466410257.a, A384647.P6222566480754992603.a] [A353964, A353964.P6284179531875313662.a, A384648, A384648.P5178255457906667526.a]

end A384647

/-! ## A384647.P17594703236525209164

`Δ[A384648(n)]-A384646(n)`
-/

namespace A384647.P17594703236525209164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A384646 n

end

end A384647.P17594703236525209164

namespace A384647

/-- `Δ[A384648(n)]-A384646(n)` -/
def P17594703236525209164.Spec : Prop :=
  ∀ n, P17594703236525209164.a n = A384647 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17594703236525209164.correct : P17594703236525209164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384647, Nat.add_sub_cancel, A384647.P17594703236525209164.f1, A384647.P17594703236525209164.a, A384647.P6222566480754992603.a, A384646, A384646.P16657342197962963062.a, A384648, A384648.P5178255457906667526.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384647

/-! ## A384647.P15343829811177979507

`∑{#}[n, (-1)^(n-#)*C(n, #)*A126392(#)]`
-/

namespace A384647.P15343829811177979507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A126392 k : ℚ)

end

end A384647.P15343829811177979507

namespace A384647

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A126392(#)]` -/
def P15343829811177979507.Spec : Prop :=
  ∀ n, P15343829811177979507.a n = (A384647 n : ℚ)

end A384647

/-!
# A384648: Expansion of (1+2*x+x^2) / (1-x-5*x^2-2*x^3).

The programs for A384648, the canonical program `A384648.P5178255457906667526` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384648 has offset 0).

The definition of A384648 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+x^2)/(1-x-5x^2-2x^3))` (program `A384648.P5178255457906667526`, by `A384648.P5178255457906667526.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384648.P5178255457906667526

`ogf((1+2x+x^2)/(1-x-5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384648

/-- `ogf((1+2x+x^2)/(1-x-5x^2-2x^3))` -/
def P5178255457906667526.Spec : Prop :=
  ∀ n, P5178255457906667526.a n = A384648 n

theorem P5178255457906667526.correct : P5178255457906667526.Spec := by
  intro n
  simp only [A384648]

end A384648

/-! ## A384648.P10139597249216834354

`A384646(n+1)-A384647(n)`
-/

namespace A384648.P10139597249216834354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384646 (n + 1) - A384647 n

end

end A384648.P10139597249216834354

namespace A384648

/-- `A384646(n+1)-A384647(n)` -/
def P10139597249216834354.Spec : Prop :=
  ∀ n, P10139597249216834354.a n = A384648 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10139597249216834354.correct : P10139597249216834354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384648, Nat.add_sub_cancel, A384648.P10139597249216834354.a, A384648.P5178255457906667526.a, A384646, A384646.P16657342197962963062.a, A384647, A384647.P6222566480754992603.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -1, -5, -2] [1] [1, -1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384648

/-! ## A384648.P7332836297574722321

`A353964(n)-(A384646(n)-A384647(n))`
-/

namespace A384648.P7332836297574722321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353964 n - (A384646 n - A384647 n)

end

end A384648.P7332836297574722321

namespace A384648

/-- `A353964(n)-(A384646(n)-A384647(n))` -/
def P7332836297574722321.Spec : Prop :=
  ∀ n, P7332836297574722321.a n = A384648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7332836297574722321.correct : P7332836297574722321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384648] [A384648.P7332836297574722321.a, A384648.P5178255457906667526.a] [A353964, A353964.P6284179531875313662.a, A384646, A384646.P16657342197962963062.a, A384647, A384647.P6222566480754992603.a]

end A384648

/-! ## A384648.P18214720030939959328

`A353964(n+1)+A353964(n)-A384647(n)`
-/

namespace A384648.P18214720030939959328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353964 (n + 1) + (A353964 n - A384647 n)

end

end A384648.P18214720030939959328

namespace A384648

/-- `A353964(n+1)+A353964(n)-A384647(n)` -/
def P18214720030939959328.Spec : Prop :=
  ∀ n, P18214720030939959328.a n = A384648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18214720030939959328.correct : P18214720030939959328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384648] [A384648.P18214720030939959328.a, A384648.P5178255457906667526.a] [A353964, A353964.P6284179531875313662.a, A384647, A384647.P6222566480754992603.a]

end A384648

/-! ## A384648.P7356694266292478740

`∑{#}[n, (-1)^(n-#)*C(n, #)*A099503(#)]`
-/

namespace A384648.P7356694266292478740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A099503 k : ℚ)

end

end A384648.P7356694266292478740

namespace A384648

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A099503(#)]` -/
def P7356694266292478740.Spec : Prop :=
  ∀ n, P7356694266292478740.a n = (A384648 n : ℚ)

end A384648

/-!
# A384649: G.f. A(x) satisfies A(x) = 1/( 1 - x*A(x*A(x)^4) ).

The programs for A384649, there is no canonical definition to state claims against.
-/

/-! ## A384649.P12932673255349144791

`A384653(∑[n+2]-1)`
-/

namespace A384649.P12932673255349144791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384653 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A384649.P12932673255349144791

/-!
# A384650: G.f. A(x) satisfies A(x) = 1/( 1 - x*A(x*A(x)^5) ).

The programs for A384650, there is no canonical definition to state claims against.
-/

/-! ## A384650.P1364386883310590818

`A384654(∑[n+2]-1)`
-/

namespace A384650.P1364386883310590818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384654 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A384650.P1364386883310590818

/-!
# A384651: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A162661.

The programs for A384651, there is no canonical definition to state claims against.
-/

/-! ## A384651.P12227070892947475005

`A384626(n)+A125005(A326323(n))`
-/

namespace A384651.P12227070892947475005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384626 n + A125005 (A326323 n).toNat

end

end A384651.P12227070892947475005

/-! ## A384651.P15699317695400187762

`A384626(n)+A089311(A094544(n))`
-/

namespace A384651.P15699317695400187762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384626 n + A089311 (A094544 n).toNat

end

end A384651.P15699317695400187762

/-! ## A384651.P12293956431860853322

`A384626(n)+A025469(A163661(n))`
-/

namespace A384651.P12293956431860853322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384626 n + A025469 (A163661 n).toNat

end

end A384651.P12293956431860853322

/-! ## A384651.P6006145670357431987

`A384626(n)+A277160(A156953(n))`
-/

namespace A384651.P6006145670357431987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384626 n + A277160 (A156953 n).toNat

end

end A384651.P6006145670357431987

/-! ## A384651.P7445367429309420996

`A091063(n)-A025469(A163661(n))`
-/

namespace A384651.P7445367429309420996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091063 n - A025469 (A163661 n).toNat

end

end A384651.P7445367429309420996

/-!
# A384652: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A384145.

The programs for A384652, there is no canonical definition to state claims against.
-/

/-! ## A384652.P8707978666061828268

`(A384653(n)+A384651(n)-A277160(A156953(n)))/2`
-/

namespace A384652.P8707978666061828268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384653 n + (A384651 n - A277160 (A156953 n).toNat) : ℚ) / 2

end

end A384652.P8707978666061828268

/-! ## A384652.P4943407926570079492

`(A384653(n)+A384651(n)-A293162(A384945(n)²))/2`
-/

namespace A384652.P4943407926570079492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384653 n + (A384651 n - A293162 (A384945 n ^ 2).toNat) : ℚ) / 2

end

end A384652.P4943407926570079492

/-! ## A384652.P17100918159120924827

`(A384653(n)+A384651(n)-A293162(A144064(2*n)²))/2`
-/

namespace A384652.P17100918159120924827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384653 n + (A384651 n - A293162 (A144064 (2 * n) ^ 2).toNat) : ℚ) / 2

end

end A384652.P17100918159120924827

/-! ## A384652.P18211392352836369056

`(A384653(n)+A384651(n)-A293162(A384976(2*n)²))/2`
-/

namespace A384652.P18211392352836369056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384653 n + (A384651 n - A293162 (A384976 (2 * n) ^ 2).toNat) : ℚ) / 2

end

end A384652.P18211392352836369056

/-! ## A384652.P13041729597188368727

`(A379599(n)+A000523(2^A392378(n)))/2`
-/

namespace A384652.P13041729597188368727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379599 n + A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat : ℚ) / 2

end

end A384652.P13041729597188368727

/-!
# A384653: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A384649.

The programs for A384653, there is no canonical definition to state claims against.
-/

/-! ## A384653.P7266796507209200234

`2*A384652(n)-(A384651(n)-A277160(A156953(n)))`
-/

namespace A384653.P7266796507209200234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A384652 n - (A384651 n - A277160 (A156953 n).toNat)

end

end A384653.P7266796507209200234

/-! ## A384653.P6783331698630711167

`2*A384652(n)-(A384651(n)-A293162(A384945(n)²))`
-/

namespace A384653.P6783331698630711167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A384652 n - (A384651 n - A293162 (A384945 n ^ 2).toNat)

end

end A384653.P6783331698630711167

/-! ## A384653.P29485995408062792

`2*A384652(n)-(A384651(n)-A293162(A144064(2*n)²))`
-/

namespace A384653.P29485995408062792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A384652 n - (A384651 n - A293162 (A144064 (2 * n) ^ 2).toNat)

end

end A384653.P29485995408062792

/-! ## A384653.P8503552050363542109

`2*A384652(n)-(A384651(n)-A293162(A384976(2*n)²))`
-/

namespace A384653.P8503552050363542109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A384652 n - (A384651 n - A293162 (A384976 (2 * n) ^ 2).toNat)

end

end A384653.P8503552050363542109

/-! ## A384653.P10699738509823510088

`A341935(A091063(n))+A144064(n)-A384899(n)`
-/

namespace A384653.P10699738509823510088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341935 (A091063 n).toNat + A144064 n - A384899 n

end

end A384653.P10699738509823510088

/-!
# A384654: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A384650.

The programs for A384654, there is no canonical definition to state claims against.
-/

/-! ## A384654.P12030154055375732008

`2*A341935(A091063(n))-A385017(n)`
-/

namespace A384654.P12030154055375732008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A341935 (A091063 n).toNat - A385017 n

end

end A384654.P12030154055375732008

/-! ## A384654.P8420801693517521641

`2*A341935(A384626(n))-A385017(n)`
-/

namespace A384654.P8420801693517521641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A341935 (A384626 n).toNat - A385017 n

end

end A384654.P8420801693517521641

/-! ## A384654.P1694439024000345560

`A384626(n)+A341935(A091063(n))-A385017(n)`
-/

namespace A384654.P1694439024000345560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384626 n + A341935 (A091063 n).toNat - A385017 n

end

end A384654.P1694439024000345560

/-! ## A384654.P12683415595871334054

`A384651(n)+A341935(A091063(n))-A385017(n)`
-/

namespace A384654.P12683415595871334054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A341935 (A091063 n).toNat - A385017 n

end

end A384654.P12683415595871334054

/-! ## A384654.P6674056168305947850

`A384651(n)+A341935(A384626(n))-A385017(n)`
-/

namespace A384654.P6674056168305947850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A341935 (A384626 n).toNat - A385017 n

end

end A384654.P6674056168305947850

/-!
# A384655: a(n) = Sum_{k=1..n} A051903(gcd(n,k)).

The programs for A384655, the canonical program `A384655.P3126536140411291701` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384655 has offset 1).

The definition of A384655 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A384655.P3126536140411291701

`∑{#}[n, A051903(gcd(n+1, #))]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A384655

/-- `∑{#}[n, A051903(gcd(n+1, #))]` -/
def P3126536140411291701.Spec : Prop :=
  ∀ n, P3126536140411291701.a n = A384655 (n + 1)

theorem P3126536140411291701.correct : P3126536140411291701.Spec := by
  intro n
  simp only [A384655, Nat.add_sub_cancel]

end A384655

/-! ## A384655.P4160331338810662356

`∑{#}[n, A051903(gcd(n+1, #+1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A384655.P4160331338810662356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A051903 (Nat.gcd (n + 1) (k + 1))

end

end A384655.P4160331338810662356

namespace A384655

/-- `∑{#}[n, A051903(gcd(n+1, #+1))]` -/
def P4160331338810662356.Spec : Prop :=
  ∀ n, P4160331338810662356.a n = A384655 (n + 1)

end A384655

/-! ## A384655.P11515566326129581330

`∑{d}[n+1, A000010(#)*A051903((n+1)/#)]`
-/

namespace A384655.P11515566326129581330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A051903 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A384655.P11515566326129581330

namespace A384655

/-- `∑{d}[n+1, A000010(#)*A051903((n+1)/#)]` -/
def P11515566326129581330.Spec : Prop :=
  ∀ n, P11515566326129581330.a n = A384655 (n + 1)

end A384655

/-! ## A384655.P11715713787307708541

`A383511(A357166(n))+A006022(n+1)`
-/

namespace A384655.P11715713787307708541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383511 (A357166 n).toNat + A006022 (n + 1)

end

end A384655.P11715713787307708541

namespace A384655

/-- `A383511(A357166(n))+A006022(n+1)` -/
def P11715713787307708541.Spec : Prop :=
  ∀ n, P11715713787307708541.a n = A384655 (n + 1)

end A384655

/-! ## A384655.P16696677679013389065

`A307088(n+1)-A095691(A063834(n))`
-/

namespace A384655.P16696677679013389065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307088 (n + 1) - A095691 (A063834 n).toNat

end

end A384655.P16696677679013389065

namespace A384655

/-- `A307088(n+1)-A095691(A063834(n))` -/
def P16696677679013389065.Spec : Prop :=
  ∀ n, P16696677679013389065.a n = A384655 (n + 1)

end A384655

/-!
# A384656: a(n) = Sum_{k=1..n} A051903(ugcd(n,k)), where ugcd(n,k) is the greatest divisor of k that is a unitary divisor of n.

The programs for A384656, there is no canonical definition to state claims against.
-/

/-! ## A384656.P6446222130509137217

`∑{p}[n+1, ceil(n/#)]-A037820(A288594(n))`
-/

namespace A384656.P6446222130509137217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈(n : ℚ) / (p : ℚ)⌉ - A037820 (A288594 n).toNat

end

end A384656.P6446222130509137217

/-! ## A384656.P12564556548008573358

`A051903(A053585(n+1)^A182665(n+1))`
-/

namespace A384656.P12564556548008573358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (SequenceMachineLib.roundAway ((A053585 (n + 1) : ℚ) ^ (A182665 (n + 1) : ℤ))).toNat

end

end A384656.P12564556548008573358

/-! ## A384656.P5446338893538918252

`A320458(A013929(n+1))%A016012(n+1)`
-/

namespace A384656.P5446338893538918252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320458 (A013929 (n + 1)).toNat) (A016012 (n + 1))

end

end A384656.P5446338893538918252

/-! ## A384656.P7575976076294174063

`A163280(A078898(n+1))%A177510(3*n+1)`
-/

namespace A384656.P7575976076294174063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163280 (A078898 (n + 1)).toNat) (A177510 (3 * n + 1))

end

end A384656.P7575976076294174063

/-! ## A384656.P6937526723287176297

`A294927(A288766(2*(n+2)))+A285097(2*(n+2))`
-/

namespace A384656.P6937526723287176297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294927 (A288766 (2 * (n + 2))).toNat + A285097 (2 * (n + 2))

end

end A384656.P6937526723287176297

/-!
# A384657: Numbers k such that A384655(k) > k.

The programs for A384657, the canonical program `A384657.P17476913378836847897` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384657 has offset 1).

The definition of A384657 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 800 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A384657.P17476913378836847897

`lt[n+1, A384655(n+1)]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A384657

/-- `lt[n+1, A384655(n+1)]+1` -/
def P17476913378836847897.Spec : Prop :=
  ∀ n, (P17476913378836847897.a n : ℤ) = A384657 (n + 1)

theorem P17476913378836847897.correct : P17476913378836847897.Spec := by
  intro n
  simp only [A384657, Nat.add_sub_cancel]

end A384657

/-! ## A384657.P9572599992428669108

`lt[n, A384655(A028310(n))]`
-/

namespace A384657.P9572599992428669108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384655 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A384657.P9572599992428669108

namespace A384657

/-- `lt[n, A384655(A028310(n))]` -/
def P9572599992428669108.Spec : Prop :=
  ∀ n, (P9572599992428669108.a n : ℤ) = A384657 (n + 1)

end A384657

/-! ## A384657.P2757870323436549206

`∩[A317534(n+1), A327945(n+1)]`
-/

namespace A384657.P2757870323436549206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384657.P2757870323436549206

namespace A384657

/-- `∩[A317534(n+1), A327945(n+1)]` -/
def P2757870323436549206.Spec : Prop :=
  ∀ n, (P2757870323436549206.a n : ℤ) = A384657 (n + 1)

end A384657

/-! ## A384657.P3617691707539368882

`∩[A327945(n+1), A297531(n)]`
-/

namespace A384657.P3617691707539368882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297531 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384657.P3617691707539368882

namespace A384657

/-- `∩[A327945(n+1), A297531(n)]` -/
def P3617691707539368882.Spec : Prop :=
  ∀ n, (P3617691707539368882.a n : ℤ) = A384657 (n + 1)

end A384657

/-! ## A384657.P5443980601831206526

`∩[A327945(n+1), A340681(n+1)]`
-/

namespace A384657.P5443980601831206526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384657.P5443980601831206526

namespace A384657

/-- `∩[A327945(n+1), A340681(n+1)]` -/
def P5443980601831206526.Spec : Prop :=
  ∀ n, (P5443980601831206526.a n : ℤ) = A384657 (n + 1)

end A384657

/-!
# A384658: Primitive terms in A384657: numbers k such that A384655(k) > k and A384655(d) <= d for every proper divisor d of k.

The programs for A384658, there is no canonical definition to state claims against.
-/

/-! ## A384658.P8318431659394583258

`A061775(A128344(n+3))*A390731(n+1)`
-/

namespace A384658.P8318431659394583258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (A128344 (n + 3)).toNat * A390731 (n + 1)

end

end A384658.P8318431659394583258

/-!
# A384659: Numbers k such that A384655(k)/k > A384655(m)/m for all m < k.

The programs for A384659, there is no canonical definition to state claims against.
-/

/-! ## A384659.P1373283386762606565

`∩[A084094(n+1), A087980(n+1)]`
-/

namespace A384659.P1373283386762606565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084094 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384659.P1373283386762606565

/-! ## A384659.P9238532742820609590

`A200219(A307252(n+2))`
-/

namespace A384659.P9238532742820609590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200219 (A307252 (n + 2)).toNat

end

end A384659.P9238532742820609590

/-! ## A384659.P7221502210947939966

`∩[A002093(n+1), A322447(n+1)]`
-/

namespace A384659.P7221502210947939966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384659.P7221502210947939966

/-! ## A384659.P10056215113784331271

`∩[A067023(n+1), A322447(n+1)]`
-/

namespace A384659.P10056215113784331271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067023 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384659.P10056215113784331271

/-! ## A384659.P9510586367659298971

`∩[A309943(n+1), A322447(n+1)]`
-/

namespace A384659.P9510586367659298971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309943 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A384659.P9510586367659298971

/-!
# A384660: a(1) = 1. Thereafter a(n) = a(a(n-1)) if a(n-1) is a novel term, or n - S(n) if a(n-1) is a repeat term. S(n) is the sum of distinct terms in multiset {a(1),a(2),..a(n-1)}.

The programs for A384660, there is no canonical definition to state claims against.
-/

/-! ## A384660.P7016256536336767610

`A329221(n)+1`
-/

namespace A384660.P7016256536336767610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329221 n + 1

end

end A384660.P7016256536336767610

/-! ## A384660.P10055933151495019340

`A000005(2^A329221(n))`
-/

namespace A384660.P10055933151495019340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A329221 n : ℤ))).toNat

end

end A384660.P10055933151495019340

/-! ## A384660.P3573511195064928209

`A001222(2*2^A329221(n))`
-/

namespace A384660.P3573511195064928209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ (A329221 n : ℤ))).toNat

end

end A384660.P3573511195064928209

/-! ## A384660.P8525004378698438713

`A001511(2^A329221(n))`
-/

namespace A384660.P8525004378698438713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A329221 n : ℤ))).toNat

end

end A384660.P8525004378698438713

/-! ## A384660.P7901280300983963735

`A029931(2^A329221(n))`
-/

namespace A384660.P7901280300983963735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A329221 n : ℤ))).toNat

end

end A384660.P7901280300983963735

/-! ## A384660.P3914509963511136931

`A070939(2^A329221(n))`
-/

namespace A384660.P3914509963511136931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A329221 n : ℤ))).toNat

end

end A384660.P3914509963511136931

/-!
# A384661: Solution of the complementary equation b(n)=a(a(n))+a(n)+2 with a(1)=1; this is the sequence a(n).

The programs for A384661, there is no canonical definition to state claims against.
-/

/-! ## A384661.P8368170094243078969

`eq[floor(1/(n+1)), char[A384662(n+1)]]`
-/

namespace A384661.P8368170094243078969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (n + 1 : ℚ)⌋

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384662 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A384661.P8368170094243078969

/-! ## A384661.P6485841286975103708

`eq[char[A384662(n+1)], A151933(n)]`
-/

namespace A384661.P6485841286975103708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384662 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A384661.P6485841286975103708

/-! ## A384661.P14738396668154569144

`∑[A107751(A023499(n+2)+A003329(3*n+2))]`
-/

namespace A384661.P14738396668154569144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107751 (A023499 (n + 2) + A003329 (3 * n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384661.P14738396668154569144

/-!
# A384662: Solution of the complementary equation b(n)=a(a(n))+a(n)+2 with a(1)=1; this is the sequence b.

The programs for A384662, there is no canonical definition to state claims against.
-/

/-! ## A384662.P5389311485214040970

`comp[A384661(n+1)-2]+2`
-/

namespace A384662.P5389311485214040970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384661 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A384662.P5389311485214040970

/-! ## A384662.P3420266173755210662

`eq[char[A384661(n+1)], A151933(n)]`
-/

namespace A384662.P3420266173755210662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384661 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A384662.P3420266173755210662

/-!
# A384663: Solution of the complementary equation b(n)=a(a(n))+a(n)+3 with a(1)=1; this is the sequence a. Sequence b is A384664.

The programs for A384663, there is no canonical definition to state claims against.
-/

/-! ## A384663.P8893265294125932908

`comp[A384664(n+1)-1]+1`
-/

namespace A384663.P8893265294125932908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384664 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A384663.P8893265294125932908

/-! ## A384663.P17359163473881443328

`eq[char[A384664(n+1)], A000007(n)]`
-/

namespace A384663.P17359163473881443328
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384664 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A384663.P17359163473881443328

/-! ## A384663.P6857815996084404919

`eq[char[A384664(n+1)], A151933(n)]`
-/

namespace A384663.P6857815996084404919
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384664 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A384663.P6857815996084404919

/-!
# A384664: Solution of the complementary equation b(n)=a(a(n))+a(n)+3 with a(1)=1; this is the sequence b. Sequence a is A384663.

The programs for A384664, there is no canonical definition to state claims against.
-/

/-! ## A384664.P18389307732428425193

`comp[A384663(n+1)-2]+2`
-/

namespace A384664.P18389307732428425193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384663 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A384664.P18389307732428425193

/-! ## A384664.P16360367807992243713

`eq[char[A384663(n+1)], A151933(n)]`
-/

namespace A384664.P16360367807992243713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384663 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A384664.P16360367807992243713

/-! ## A384664.P14041216459181877307

`A305391(A000111(n))+A275624(n+1)`
-/

namespace A384664.P14041216459181877307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305391 (A000111 n).toNat + A275624 (n + 1)

end

end A384664.P14041216459181877307

/-!
# A384667: Characteristic function of powers of squarefree numbers (A072774).

The programs for A384667, the canonical program `A384667.P10362112052039593468` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384667 has offset 1).

The definition of A384667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A384667.P4241966866936855916

`Δ[fp[A072774(n+1)]]`
-/

namespace A384667.P4241966866936855916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A384667.P4241966866936855916

namespace A384667

/-- `Δ[fp[A072774(n+1)]]` -/
def P4241966866936855916.Spec : Prop :=
  ∀ n, P4241966866936855916.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P5343186368740534089

`char[fp[A062759(n+1)]]`
-/

namespace A384667.P5343186368740534089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062759 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A384667.P5343186368740534089

namespace A384667

/-- `char[fp[A062759(n+1)]]` -/
def P5343186368740534089.Spec : Prop :=
  ∀ n, (P5343186368740534089.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P11472491056914323263

`char[fp[A072778(n+1)]]`
-/

namespace A384667.P11472491056914323263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072778 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A384667.P11472491056914323263

namespace A384667

/-- `char[fp[A072778(n+1)]]` -/
def P11472491056914323263.Spec : Prop :=
  ∀ n, (P11472491056914323263.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P13390964048338860802

`char[fp[A327526(n+1)]]`
-/

namespace A384667.P13390964048338860802
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327526 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A384667.P13390964048338860802

namespace A384667

/-- `char[fp[A327526(n+1)]]` -/
def P13390964048338860802.Spec : Prop :=
  ∀ n, (P13390964048338860802.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P487858365850670616

`char[fp[A375931(n+1)]]`
-/

namespace A384667.P487858365850670616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375931 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A384667.P487858365850670616

namespace A384667

/-- `char[fp[A375931(n+1)]]` -/
def P487858365850670616.Spec : Prop :=
  ∀ n, (P487858365850670616.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P15228938963621439325

`A328400(1+n)²%3`
-/

namespace A384667.P15228938963621439325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328400 (1 + n) ^ 2) 3

end

end A384667.P15228938963621439325

namespace A384667

/-- `A328400(1+n)²%3` -/
def P15228938963621439325.Spec : Prop :=
  ∀ n, P15228938963621439325.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P12119296872629990570

`floor(1/A062760(1+n))`
-/

namespace A384667.P12119296872629990570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A062760 (1 + n) : ℚ)⌋

end

end A384667.P12119296872629990570

namespace A384667

/-- `floor(1/A062760(1+n))` -/
def P12119296872629990570.Spec : Prop :=
  ∀ n, P12119296872629990570.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P9704995895463558382

`floor(1/A066636(n+1))`
-/

namespace A384667.P9704995895463558382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A066636 (n + 1) : ℚ)⌋

end

end A384667.P9704995895463558382

namespace A384667

/-- `floor(1/A066636(n+1))` -/
def P9704995895463558382.Spec : Prop :=
  ∀ n, P9704995895463558382.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P3375288774766333963

`floor(1/A309004(1+n))`
-/

namespace A384667.P3375288774766333963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A309004 (1 + n) : ℚ)⌋

end

end A384667.P3375288774766333963

namespace A384667

/-- `floor(1/A309004(1+n))` -/
def P3375288774766333963.Spec : Prop :=
  ∀ n, P3375288774766333963.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P11078156161661191704

`floor(1/A327528(n+1))`
-/

namespace A384667.P11078156161661191704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A327528 (n + 1) : ℚ)⌋

end

end A384667.P11078156161661191704

namespace A384667

/-- `floor(1/A327528(n+1))` -/
def P11078156161661191704.Spec : Prop :=
  ∀ n, P11078156161661191704.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P464194825903027728

`A309004(n+1)!%2`
-/

namespace A384667.P464194825903027728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A309004 (n + 1)).toNat % 2

end

end A384667.P464194825903027728

namespace A384667

/-- `A309004(n+1)!%2` -/
def P464194825903027728.Spec : Prop :=
  ∀ n, (P464194825903027728.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P14023964696662264337

`and(1, A071625(n+1)!)`
-/

namespace A384667.P14023964696662264337
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.factorial (A071625 (n + 1)).toNat)

end

end A384667.P14023964696662264337

namespace A384667

/-- `and(1, A071625(n+1)!)` -/
def P14023964696662264337.Spec : Prop :=
  ∀ n, (P14023964696662264337.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P5472009162378765805

`char[lt[A304455(n+1), 3]]`
-/

namespace A384667.P5472009162378765805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A384667.P5472009162378765805

namespace A384667

/-- `char[lt[A304455(n+1), 3]]` -/
def P5472009162378765805.Spec : Prop :=
  ∀ n, (P5472009162378765805.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P6511983899753638462

`C(n+1, A066638(n+1))`
-/

namespace A384667.P6511983899753638462
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A066638 (n + 1)).toNat

end

end A384667.P6511983899753638462

namespace A384667

/-- `C(n+1, A066638(n+1))` -/
def P6511983899753638462.Spec : Prop :=
  ∀ n, (P6511983899753638462.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P14081602139854859878

`A008966(A052410(n+1))`
-/

namespace A384667.P14081602139854859878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A052410 (n + 1)).toNat

end

end A384667.P14081602139854859878

namespace A384667

/-- `A008966(A052410(n+1))` -/
def P14081602139854859878.Spec : Prop :=
  ∀ n, P14081602139854859878.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P1965979346464079792

`A000007(A062977(n+1))`
-/

namespace A384667.P1965979346464079792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A062977 (n + 1)).toNat

end

end A384667.P1965979346464079792

namespace A384667

/-- `A000007(A062977(n+1))` -/
def P1965979346464079792.Spec : Prop :=
  ∀ n, P1965979346464079792.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P10362112052039593468

`A354353(n+1)+A010055(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A384667

/-- `A354353(n+1)+A010055(n+1)` -/
def P10362112052039593468.Spec : Prop :=
  ∀ n, P10362112052039593468.a n = A384667 (n + 1)

theorem P10362112052039593468.correct : P10362112052039593468.Spec := by
  intro n
  simp only [A384667, Nat.add_sub_cancel]

end A384667

/-! ## A384667.P6170489056692296430

`∑{d}[n+1, A008683(#)*A327527((n+1)/#)]`
-/

namespace A384667.P6170489056692296430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A327527 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A384667.P6170489056692296430

namespace A384667

/-- `∑{d}[n+1, A008683(#)*A327527((n+1)/#)]` -/
def P6170489056692296430.Spec : Prop :=
  ∀ n, P6170489056692296430.a n = A384667 (n + 1)

end A384667

/-! ## A384667.P6464886784242867526

`char[A066638(n+1)-1]`
-/

namespace A384667.P6464886784242867526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066638 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A384667.P6464886784242867526

namespace A384667

/-- `char[A066638(n+1)-1]` -/
def P6464886784242867526.Spec : Prop :=
  ∀ n, (P6464886784242867526.a n : ℤ) = A384667 (n + 1)

end A384667

/-! ## A384667.P15258078818084908514

`A382883(A304404(n+1))²`
-/

namespace A384667.P15258078818084908514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382883 (A304404 (n + 1)).toNat ^ 2

end

end A384667.P15258078818084908514

namespace A384667

/-- `A382883(A304404(n+1))²` -/
def P15258078818084908514.Spec : Prop :=
  ∀ n, P15258078818084908514.a n = A384667 (n + 1)

end A384667

/-!
# A384671: Expansion of (1-x^2) / (1-2*x-5*x^2+2*x^3).

The programs for A384671, the canonical program `A384671.P2341892804254635137` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384671 has offset 0).

The definition of A384671 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-2x-5x^2+2x^3))` (program `A384671.P2341892804254635137`, by `A384671.P2341892804254635137.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384671.P2341892804254635137

`ogf((1-x^2)/(1-2x-5x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384671

/-- `ogf((1-x^2)/(1-2x-5x^2+2x^3))` -/
def P2341892804254635137.Spec : Prop :=
  ∀ n, P2341892804254635137.a n = A384671 n

theorem P2341892804254635137.correct : P2341892804254635137.Spec := by
  intro n
  simp only [A384671]

end A384671

/-! ## A384671.P11564173385734606366

`A133443(A001096(n))`
-/

namespace A384671.P11564173385734606366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133443 (A001096 n).toNat

end

end A384671.P11564173385734606366

namespace A384671

/-- `A133443(A001096(n))` -/
def P11564173385734606366.Spec : Prop :=
  ∀ n, P11564173385734606366.a n = A384671 n

end A384671

/-!
# A384672: Expansion of (1+2*x-x^2) / (1-2*x-5*x^2+2*x^3).

The programs for A384672, the canonical program `A384672.P16009796501396644033` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384672 has offset 0).

The definition of A384672 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-x^2)/(1-2x-5x^2+2x^3))` (program `A384672.P16009796501396644033`, by `A384672.P16009796501396644033.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384672.P16009796501396644033

`ogf((1+2x-x^2)/(1-2x-5x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384672

/-- `ogf((1+2x-x^2)/(1-2x-5x^2+2x^3))` -/
def P16009796501396644033.Spec : Prop :=
  ∀ n, P16009796501396644033.a n = A384672 n

theorem P16009796501396644033.correct : P16009796501396644033.Spec := by
  intro n
  simp only [A384672]

end A384672

/-! ## A384672.P2292211621980220246

`A384671(n+1)/2`
-/

namespace A384672.P2292211621980220246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384671 (n + 1) : ℚ) / 2

end

end A384672.P2292211621980220246

namespace A384672

/-- `A384671(n+1)/2` -/
def P2292211621980220246.Spec : Prop :=
  ∀ n, P2292211621980220246.a n = (A384672 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2292211621980220246.correct : P2292211621980220246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384672, Nat.add_sub_cancel, A384672.P2292211621980220246.a, A384672.P16009796501396644033.a, A384671, A384671.P2341892804254635137.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384672

/-! ## A384672.P5945702803647108175

`Δ[A384673(n)/2]`
-/

namespace A384672.P5945702803647108175
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384673 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A384672.P5945702803647108175

namespace A384672

/-- `Δ[A384673(n)/2]` -/
def P5945702803647108175.Spec : Prop :=
  ∀ n, P5945702803647108175.a n = (A384672 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5945702803647108175.correct : P5945702803647108175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384672, Nat.add_sub_cancel, A384672.P5945702803647108175.f1, A384672.P5945702803647108175.a, A384672.P16009796501396644033.a, A384673, A384673.P14419565022815265075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384672

/-! ## A384672.P6542299103559426505

`A014682(A384671(n+1))`
-/

namespace A384672.P6542299103559426505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A384671 (n + 1)).toNat

end

end A384672.P6542299103559426505

namespace A384672

/-- `A014682(A384671(n+1))` -/
def P6542299103559426505.Spec : Prop :=
  ∀ n, P6542299103559426505.a n = A384672 n

end A384672

/-!
# A384673: Expansion of (1+x) / (1-2*x-5*x^2+2*x^3).

The programs for A384673, the canonical program `A384673.P14419565022815265075` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384673 has offset 0).

The definition of A384673 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-2x-5x^2+2x^3))` (program `A384673.P14419565022815265075`, by `A384673.P14419565022815265075.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384673.P14419565022815265075

`ogf((1+x)/(1-2x-5x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384673

/-- `ogf((1+x)/(1-2x-5x^2+2x^3))` -/
def P14419565022815265075.Spec : Prop :=
  ∀ n, P14419565022815265075.a n = A384673 n

theorem P14419565022815265075.correct : P14419565022815265075.Spec := by
  intro n
  simp only [A384673]

end A384673

/-! ## A384673.P15577609001173583121

`∑[A384671(n)]`
-/

namespace A384673.P15577609001173583121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384671 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384673.P15577609001173583121

namespace A384673

/-- `∑[A384671(n)]` -/
def P15577609001173583121.Spec : Prop :=
  ∀ n, P15577609001173583121.a n = A384673 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15577609001173583121.correct : P15577609001173583121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384673, Nat.add_sub_cancel, A384673.P15577609001173583121.f1, A384673.P15577609001173583121.a, A384673.P14419565022815265075.a, A384671, A384671.P2341892804254635137.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -2, -5, 2] [1, -1] [1, -3, -3, 7, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -2, -5, 2] [1] [1, -2, -5, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384673

/-!
# A384674: Lexicographically smallest sequence of distinct primes whose inverse binomial transform consists only of primes.

The programs for A384674, there is no canonical definition to state claims against.
-/

/-! ## A384674.P3317217999461187482

`∑{#}[n, C(n, #)*A384768(#)]`
-/

namespace A384674.P3317217999461187482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A384768 k

end

end A384674.P3317217999461187482

/-! ## A384674.P12467318257540321666

`A144573(A047081(n))`
-/

namespace A384674.P12467318257540321666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144573 (A047081 n).toNat

end

end A384674.P12467318257540321666

/-! ## A384674.P9141710198459544393

`A102348(A061556(n+1))`
-/

namespace A384674.P9141710198459544393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102348 (A061556 (n + 1)).toNat

end

end A384674.P9141710198459544393

/-!
# A384676: Binomial transform of A111107.

The programs for A384676, there is no canonical definition to state claims against.
-/

/-! ## A384676.P16620039458918868345

`∑{#}[n, A111107(n-#)*C(n, #)]`
-/

namespace A384676.P16620039458918868345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A111107 (n - k) * (Nat.choose n k : ℤ)

end

end A384676.P16620039458918868345

/-! ## A384676.P1840373674015662401

`∑{#}[n, C(n, #)*A111107(#)]`
-/

namespace A384676.P1840373674015662401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A111107 k

end

end A384676.P1840373674015662401

/-! ## A384676.P2151373931740520112

`A076272(A131569(n+2))`
-/

namespace A384676.P2151373931740520112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076272 (A131569 (n + 2)).toNat

end

end A384676.P2151373931740520112

/-!
# A384677: Expansion of (1-x-2*x^2) / (1-2*x-4*x^2+2*x^3).

The programs for A384677, the canonical program `A384677.P6933609243300286926` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384677 has offset 0).

The definition of A384677 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-2x^2)/(1-2x-4x^2+2x^3))` (program `A384677.P6933609243300286926`, by `A384677.P6933609243300286926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384677.P6933609243300286926

`ogf((1-x-2x^2)/(1-2x-4x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384677

/-- `ogf((1-x-2x^2)/(1-2x-4x^2+2x^3))` -/
def P6933609243300286926.Spec : Prop :=
  ∀ n, P6933609243300286926.a n = A384677 n

theorem P6933609243300286926.correct : P6933609243300286926.Spec := by
  intro n
  simp only [A384677]

end A384677

/-! ## A384677.P13539314689826419813

`2*a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A384677.P13539314689826419813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  2 * a (n - 1) + 4 * a (n - 2) - 2 * a (n - 3)

end

end A384677.P13539314689826419813

namespace A384677

/-- `2*a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P13539314689826419813.Spec : Prop :=
  ∀ n, P13539314689826419813.a n = A384677 n

/-- Found by the tactic `generating_function`. -/
theorem P13539314689826419813.correct : P13539314689826419813.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384677, Nat.add_sub_cancel, A384677.P13539314689826419813.a, A384677.P6933609243300286926.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A384677

/-! ## A384677.P1095876484264601620

`Δ[A091141(n+2)]%A091141(n+2)`
-/

namespace A384677.P1095876484264601620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091141 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A091141 (n + 2))

end

end A384677.P1095876484264601620

namespace A384677

/-- `Δ[A091141(n+2)]%A091141(n+2)` -/
def P1095876484264601620.Spec : Prop :=
  ∀ n, P1095876484264601620.a n = A384677 n

end A384677

/-!
# A384678: Expansion of (1+x) / (1-2*x-4*x^2+2*x^3).

The programs for A384678, the canonical program `A384678.P2397942481497600429` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384678 has offset 0).

The definition of A384678 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-2x-4x^2+2x^3))` (program `A384678.P2397942481497600429`, by `A384678.P2397942481497600429.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384678.P2397942481497600429

`ogf((1+x)/(1-2x-4x^2+2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384678

/-- `ogf((1+x)/(1-2x-4x^2+2x^3))` -/
def P2397942481497600429.Spec : Prop :=
  ∀ n, P2397942481497600429.a n = A384678 n

theorem P2397942481497600429.correct : P2397942481497600429.Spec := by
  intro n
  simp only [A384678]

end A384678

/-! ## A384678.P9823503404961978861

`∑[A396473(1+n)/2]`
-/

namespace A384678.P9823503404961978861
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A396473 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A384678.P9823503404961978861

namespace A384678

/-- `∑[A396473(1+n)/2]` -/
def P9823503404961978861.Spec : Prop :=
  ∀ n, P9823503404961978861.a n = (A384678 n : ℚ)

end A384678

/-! ## A384678.P5999415325744850305

`A091141(1+n)-a(n-1)` with `a(0)=1`
-/

namespace A384678.P5999415325744850305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A091141 (1 + n) - a (n - 1)

end

end A384678.P5999415325744850305

namespace A384678

/-- `A091141(1+n)-a(n-1)` -/
def P5999415325744850305.Spec : Prop :=
  ∀ n, P5999415325744850305.a n = A384678 n

end A384678

/-! ## A384678.P16392070761597066448

`A384677(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A384678.P16392070761597066448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A384677 n + 2 * a (n - 1)

end

end A384678.P16392070761597066448

namespace A384678

/-- `A384677(n)+2*a(n-1)` -/
def P16392070761597066448.Spec : Prop :=
  ∀ n, P16392070761597066448.a n = A384678 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16392070761597066448.correct : P16392070761597066448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384678] [A384678.P16392070761597066448.a, A384678.P2397942481497600429.a] [A384677, A384677.P6933609243300286926.a]

end A384678

/-! ## A384678.P12641213701728362813

`a(n-2)+3*A091140(n)` with `a(0)=1, a(1)=3`
-/

namespace A384678.P12641213701728362813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 3 * A091140 n

end

end A384678.P12641213701728362813

namespace A384678

/-- `a(n-2)+3*A091140(n)` -/
def P12641213701728362813.Spec : Prop :=
  ∀ n, P12641213701728362813.a n = A384678 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12641213701728362813.correct : P12641213701728362813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A384678] [A384678.P12641213701728362813.a, A384678.P2397942481497600429.a] [A091140, A091140.P587042715601345519.a]

end A384678

/-! ## A384678.P614967231608230103

`A091141(n+1)+A091142(n+1)-A091140(n+1)`
-/

namespace A384678.P614967231608230103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091141 (n + 1) + (A091142 (n + 1) - A091140 (n + 1))

end

end A384678.P614967231608230103

namespace A384678

/-- `A091141(n+1)+A091142(n+1)-A091140(n+1)` -/
def P614967231608230103.Spec : Prop :=
  ∀ n, P614967231608230103.a n = A384678 n

/-- Found by the tactic `common_recurrence`. -/
theorem P614967231608230103.correct : P614967231608230103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384678, Nat.add_sub_cancel, A384678.P614967231608230103.a, A384678.P2397942481497600429.a, A091140, A091140.P587042715601345519.a, A091141, A091141.P1282894558408962365.a, A091142, A091142.P17986835963942788074.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -4, 2] [1] [1, -2, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384678

/-! ## A384678.P13522873421801524223

`A091140(n+2)-A091142(n+2)`
-/

namespace A384678.P13522873421801524223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 2) - A091142 (n + 2)

end

end A384678.P13522873421801524223

namespace A384678

/-- `A091140(n+2)-A091142(n+2)` -/
def P13522873421801524223.Spec : Prop :=
  ∀ n, P13522873421801524223.a n = A384678 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13522873421801524223.correct : P13522873421801524223.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384678, Nat.add_sub_cancel, A384678.P13522873421801524223.a, A384678.P2397942481497600429.a, A091140, A091140.P587042715601345519.a, A091142, A091142.P17986835963942788074.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -4, 2] [1] [1, -2, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384678

/-! ## A384678.P7425749290943583496

`Δ[A091140(n+1)]-A091140(n+1)`
-/

namespace A384678.P7425749290943583496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091140 (n + 1)

end

end A384678.P7425749290943583496

namespace A384678

/-- `Δ[A091140(n+1)]-A091140(n+1)` -/
def P7425749290943583496.Spec : Prop :=
  ∀ n, P7425749290943583496.a n = A384678 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7425749290943583496.correct : P7425749290943583496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384678, Nat.add_sub_cancel, A384678.P7425749290943583496.f1, A384678.P7425749290943583496.a, A384678.P2397942481497600429.a, A091140, A091140.P587042715601345519.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -4, 2] [1] [1, -2, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384678

/-! ## A384678.P15737293076974003003

`A091140(n+2)-(A091140(n+1)+A091140(n+1))`
-/

namespace A384678.P15737293076974003003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 2) - (A091140 (n + 1) + A091140 (n + 1))

end

end A384678.P15737293076974003003

namespace A384678

/-- `A091140(n+2)-(A091140(n+1)+A091140(n+1))` -/
def P15737293076974003003.Spec : Prop :=
  ∀ n, P15737293076974003003.a n = A384678 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15737293076974003003.correct : P15737293076974003003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A384678, Nat.add_sub_cancel, A384678.P15737293076974003003.a, A384678.P2397942481497600429.a, A091140, A091140.P587042715601345519.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -4, 2] [1] [1, -2, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A384678

/-!
# A384679: Number of edge-connected components on the faces of a tetrakis square tiling where the degree-8 vertices have been truncated, up to translation, rotation and reflection of the tiling.

The programs for A384679, there is no canonical definition to state claims against.
-/

/-! ## A384679.P13646571656661668750

`A002260(A185113(n))`
-/

namespace A384679.P13646571656661668750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A185113 n).toNat

end

end A384679.P13646571656661668750

/-! ## A384679.P12142324739622064886

`A187041(A121908(n))`
-/

namespace A384679.P12142324739622064886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (A121908 n).toNat

end

end A384679.P12142324739622064886

/-!
# A384680: G.f. A(x) satisfies A(x) = 1/( 1 - x*A(x)*A(x*A(x)^3) ).

The programs for A384680, there is no canonical definition to state claims against.
-/

/-! ## A384680.P11546457562150482471

`A384681(∑[n+2]-1)`
-/

namespace A384680.P11546457562150482471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384681 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A384680.P11546457562150482471

/-!
# A384681: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of B(x)^k, where B(x) is the g.f. of A384680.

The programs for A384681, there is no canonical definition to state claims against.
-/

/-! ## A384681.P939358142272091200

`2*A384653(n)-A000523(2^A392378(n))`
-/

namespace A384681.P939358142272091200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A384653 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384681.P939358142272091200

/-! ## A384681.P5800021206409814609

`A384654(n)+A384652(n)-A000523(2^A392378(n))`
-/

namespace A384681.P5800021206409814609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384654 n + A384652 n - A000523 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A392378 n : ℤ))).toNat

end

end A384681.P5800021206409814609

/-! ## A384681.P13462097576463375999

`A384652(n)-(A001222(3^A392378(n))-A384654(n))`
-/

namespace A384681.P13462097576463375999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384652 n - (A001222 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A392378 n : ℤ))).toNat - A384654 n)

end

end A384681.P13462097576463375999

/-! ## A384681.P7854015122522772375

`A072088(A384777(n)^A124778(n))`
-/

namespace A384681.P7854015122522772375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (SequenceMachineLib.roundAway ((A384777 n : ℚ) ^ (A124778 n : ℤ))).toNat

end

end A384681.P7854015122522772375

/-! ## A384681.P13076865272770569207

`C(A255961(n), A091063(A094544(n)))`
-/

namespace A384681.P13076865272770569207
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A255961 n).toNat (A091063 (A094544 n).toNat).toNat

end

end A384681.P13076865272770569207

/-!
# A384685: Triangle read by rows: T(n,k) is the number of rooted ordered trees with node weights summing to n, where the root has weight 0, all internal nodes have weight 1, and leaf nodes have weights in {1,...,k}.

The programs for A384685, there is no canonical definition to state claims against.
-/

/-! ## A384685.P16620086262178723257

`A123110(n)*A135225(n)*A132399(A055775(n))`
-/

namespace A384685.P16620086262178723257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123110 n * A135225 n * A132399 (A055775 n).toNat

end

end A384685.P16620086262178723257

/-!
# A384686: a(n) = 2^(n-4)*(5*binomial(n,5) + 6*binomial(n,4)).

The programs for A384686, the canonical program `A384686.P16921245346159621725` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384686 has offset 0).

The definition of A384686 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A384686.anchor (n : ℕ) : (A384686 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ) * (5 * Nat.choose n 5 + 6 * Nat.choose n 4 : ℚ)` in `Proof.A384.A384686`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A384686.P16921245346159621725

`2^(n-4)*(5*C(n, 5)+6*C(n, 4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384686

/-- `2^(n-4)*(5*C(n, 5)+6*C(n, 4))` -/
def P16921245346159621725.Spec : Prop :=
  ∀ n, P16921245346159621725.a n = (A384686 n : ℚ)

end A384686

/-! ## A384686.P10543734879396707127

`1/3*2^(n-7)*(n-3)*(n-2)*(n-1)*n*(n+2)`
-/

namespace A384686.P10543734879396707127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (2 : ℚ) ^ ((n : ℤ) - 7 : ℤ) * ((n : ℤ) - 3 : ℚ) * ((n : ℤ) - 2 : ℚ) * ((n : ℤ) - 1 : ℚ) * (n : ℚ) * (n + 2 : ℚ)

end

end A384686.P10543734879396707127

namespace A384686

/-- `1/3*2^(n-7)*(n-3)*(n-2)*(n-1)*n*(n+2)` -/
def P10543734879396707127.Spec : Prop :=
  ∀ n, P10543734879396707127.a n = (A384686 n : ℚ)

end A384686

/-! ## A384686.P2502892852864768245

`ogf((6x^4-2x^5)/(1-12x+60x^2-160x^3+240x^4-192x^5+64x^6))`
-/

namespace A384686.P2502892852864768245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 6, -2] [1, -12, 60, -160, 240, -192, 64] n

end

end A384686.P2502892852864768245

namespace A384686

/-- `ogf((6x^4-2x^5)/(1-12x+60x^2-160x^3+240x^4-192x^5+64x^6))` -/
def P2502892852864768245.Spec : Prop :=
  ∀ n, P2502892852864768245.a n = A384686 n

end A384686

/-!
# A384688: Runs of t in the range 0 <= t <= k and the same parity as k, for successive k >= 0.

The programs for A384688, the canonical program `A384688.P10707158175314299968` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384688 has offset 0).

The definition of A384688 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A384688.P459208798538108930

`2*A055087(n)+A079813(n+1)`
-/

namespace A384688.P459208798538108930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055087 n + A079813 (n + 1)

end

end A384688.P459208798538108930

namespace A384688

/-- `2*A055087(n)+A079813(n+1)` -/
def P459208798538108930.Spec : Prop :=
  ∀ n, P459208798538108930.a n = A384688 n

end A384688

/-! ## A384688.P7747950099807516149

`A055086(n)-2*A216607(n+1)`
-/

namespace A384688.P7747950099807516149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 n - 2 * A216607 (n + 1)

end

end A384688.P7747950099807516149

namespace A384688

/-- `A055086(n)-2*A216607(n+1)` -/
def P7747950099807516149.Spec : Prop :=
  ∀ n, P7747950099807516149.a n = A384688 n

end A384688

/-! ## A384688.P10707158175314299968

`ceil(A053186(4*n+1)/2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A384688

/-- `ceil(A053186(4*n+1)/2)` -/
def P10707158175314299968.Spec : Prop :=
  ∀ n, P10707158175314299968.a n = A384688 n

theorem P10707158175314299968.correct : P10707158175314299968.Spec := by
  intro n
  simp only [A384688]

end A384688

/-! ## A384688.P11012535548842359088

`col(eq[0, 1-T(n-1,k)])` with `a(0)=1`
-/

namespace A384688.P11012535548842359088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  1 - SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A384688.P11012535548842359088

namespace A384688

/-- `col(eq[0, 1-T(n-1,k)])` -/
def P11012535548842359088.Spec : Prop :=
  ∀ n, (P11012535548842359088.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P836563808872727470

`col(lt[1, C(2, T(n-1,k))])` with `a(0)=1`
-/

namespace A384688.P836563808872727470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  Nat.choose 2 (SequenceMachineLib.triUp f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A384688.P836563808872727470

namespace A384688

/-- `col(lt[1, C(2, T(n-1,k))])` -/
def P836563808872727470.Spec : Prop :=
  ∀ n, (P836563808872727470.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P12740532714713126573

`col(lt[1, T(n-1,k-1)+T(n-1,k+1)])` with `a(0)=2`
-/

namespace A384688.P12740532714713126573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUpRight f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A384688.P12740532714713126573

namespace A384688

/-- `col(lt[1, T(n-1,k-1)+T(n-1,k+1)])` -/
def P12740532714713126573.Spec : Prop :=
  ∀ n, (P12740532714713126573.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P10598642208289839192

`col(lt[1, T(n-1,k-1)-T(n-1,k)])` with `a(0)=2`
-/

namespace A384688.P10598642208289839192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n - SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A384688.P10598642208289839192

namespace A384688

/-- `col(lt[1, T(n-1,k-1)-T(n-1,k)])` -/
def P10598642208289839192.Spec : Prop :=
  ∀ n, (P10598642208289839192.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P11336055689307057116

`Δ[a(round(n-sqrt(n)))+n]-1` with `a(0)=-1, a(1)=0`
-/

namespace A384688.P11336055689307057116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f1 =>
  f1 (SequenceMachineLib.roundAway ((n : ℝ) - Real.sqrt (n : ℝ))).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A384688.P11336055689307057116

namespace A384688

/-- `Δ[a(round(n-sqrt(n)))+n]-1` -/
def P11336055689307057116.Spec : Prop :=
  ∀ n, P11336055689307057116.a n = A384688 n

end A384688

/-! ## A384688.P8778473473870421664

`col(A016777(n)-(n-floor(sqrt(n))))`
-/

namespace A384688.P8778473473870421664
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A016777 n - ((n : ℤ) - (Nat.sqrt n : ℤ))).toNat

end

end A384688.P8778473473870421664

namespace A384688

/-- `col(A016777(n)-(n-floor(sqrt(n))))` -/
def P8778473473870421664.Spec : Prop :=
  ∀ n, (P8778473473870421664.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P1109195889053934176

`A322832(n)-A216607(n+1)`
-/

namespace A384688.P1109195889053934176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322832 n - A216607 (n + 1)

end

end A384688.P1109195889053934176

namespace A384688

/-- `A322832(n)-A216607(n+1)` -/
def P1109195889053934176.Spec : Prop :=
  ∀ n, P1109195889053934176.a n = A384688 n

end A384688

/-! ## A384688.P15530361427188662135

`A001650(n+1)-A122196(n+1)`
-/

namespace A384688.P15530361427188662135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (n + 1) - A122196 (n + 1)

end

end A384688.P15530361427188662135

namespace A384688

/-- `A001650(n+1)-A122196(n+1)` -/
def P15530361427188662135.Spec : Prop :=
  ∀ n, P15530361427188662135.a n = A384688 n

end A384688

/-! ## A384688.P10279437155375291591

`val(A173195(n+1), 2)`
-/

namespace A384688.P10279437155375291591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A173195 (n + 1)).toNat 2

end

end A384688.P10279437155375291591

namespace A384688

/-- `val(A173195(n+1), 2)` -/
def P10279437155375291591.Spec : Prop :=
  ∀ n, (P10279437155375291591.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P7495142433678771151

`A053186(A094761(n)+1)`
-/

namespace A384688.P7495142433678771151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A094761 n + 1).toNat

end

end A384688.P7495142433678771151

namespace A384688

/-- `A053186(A094761(n)+1)` -/
def P7495142433678771151.Spec : Prop :=
  ∀ n, P7495142433678771151.a n = A384688 n

end A384688

/-! ## A384688.P6703674156244100983

`A171746(A049068(n+1))-1`
-/

namespace A384688.P6703674156244100983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171746 (A049068 (n + 1)).toNat - 1

end

end A384688.P6703674156244100983

namespace A384688

/-- `A171746(A049068(n+1))-1` -/
def P6703674156244100983.Spec : Prop :=
  ∀ n, P6703674156244100983.a n = A384688 n

end A384688

/-! ## A384688.P15005537256996565129

`col(eq[0, A053121(n)])`
-/

namespace A384688.P15005537256996565129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A384688.P15005537256996565129

namespace A384688

/-- `col(eq[0, A053121(n)])` -/
def P15005537256996565129.Spec : Prop :=
  ∀ n, (P15005537256996565129.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P1620027281328518011

`A002262(2*n+1-A000194(n+1))`
-/

namespace A384688.P1620027281328518011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 ((2 * n + 1 : ℤ) - A000194 (n + 1)).toNat

end

end A384688.P1620027281328518011

namespace A384688

/-- `A002262(2*n+1-A000194(n+1))` -/
def P1620027281328518011.Spec : Prop :=
  ∀ n, P1620027281328518011.a n = A384688 n

end A384688

/-! ## A384688.P16921651739713593795

`2*n+1-A000982(A103128(2*n+1))`
-/

namespace A384688.P16921651739713593795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A000982 (A103128 (2 * n + 1)).toNat

end

end A384688.P16921651739713593795

namespace A384688

/-- `2*n+1-A000982(A103128(2*n+1))` -/
def P16921651739713593795.Spec : Prop :=
  ∀ n, P16921651739713593795.a n = A384688 n

end A384688

/-! ## A384688.P2611991302009746619

`col(eq[0, A049310(n)])`
-/

namespace A384688.P2611991302009746619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A384688.P2611991302009746619

namespace A384688

/-- `col(eq[0, A049310(n)])` -/
def P2611991302009746619.Spec : Prop :=
  ∀ n, (P2611991302009746619.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P475134683980564535

`col(eq[0, A053120(n)])`
-/

namespace A384688.P475134683980564535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A384688.P475134683980564535

namespace A384688

/-- `col(eq[0, A053120(n)])` -/
def P475134683980564535.Spec : Prop :=
  ∀ n, (P475134683980564535.a n : ℤ) = A384688 n

end A384688

/-! ## A384688.P16421919810033587595

`A002262(A000196(n)+2*n+1)`
-/

namespace A384688.P16421919810033587595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A000196 n + (2 * n + 1 : ℤ)).toNat

end

end A384688.P16421919810033587595

namespace A384688

/-- `A002262(A000196(n)+2*n+1)` -/
def P16421919810033587595.Spec : Prop :=
  ∀ n, P16421919810033587595.a n = A384688 n

end A384688

/-!
# A384689: E.g.f. A(x) satisfies A(x) = exp( x*A(x)^2 * A(x*A(x)) ).

The programs for A384689, there is no canonical definition to state claims against.
-/

/-! ## A384689.P7715939601262573494

`A384690(∑[n+1]+n)`
-/

namespace A384689.P7715939601262573494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384690 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A384689.P7715939601262573494

/-!
# A384690: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of e.g.f. B(x)^k, where B(x) is the e.g.f. of A384689.

The programs for A384690, there is no canonical definition to state claims against.
-/

/-! ## A384690.P9588366542210305176

`A005843(A384692(n))-A384722(n)`
-/

namespace A384690.P9588366542210305176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A384692 n).toNat - A384722 n

end

end A384690.P9588366542210305176

/-! ## A384690.P3989528331489088772

`A384692(n)+A379168(n)-A072088(A379168(n))`
-/

namespace A384690.P3989528331489088772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384692 n + A379168 n - A072088 (A379168 n).toNat

end

end A384690.P3989528331489088772

/-! ## A384690.P15193519455825372499

`A379168(n)+A072088(A379168(n))-A384801(n)`
-/

namespace A384690.P15193519455825372499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379168 n + A072088 (A379168 n).toNat - A384801 n

end

end A384690.P15193519455825372499

/-! ## A384690.P8599988757355437935

`A384722(n)+A384718(n)-A072088(A379168(n))`
-/

namespace A384690.P8599988757355437935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384722 n + A384718 n - A072088 (A379168 n).toNat

end

end A384690.P8599988757355437935

/-! ## A384690.P8143559034866404194

`A384722(n)+A072088(A379168(n))-A384751(n)`
-/

namespace A384690.P8143559034866404194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384722 n + A072088 (A379168 n).toNat - A384751 n

end

end A384690.P8143559034866404194

/-!
# A384691: E.g.f. A(x) satisfies A(x) = exp( x*A(x) * A(x*A(x))^2 ).

The programs for A384691, there is no canonical definition to state claims against.
-/

/-! ## A384691.P5319589215515587399

`A384692(∑[n+1]+n)`
-/

namespace A384691.P5319589215515587399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384692 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A384691.P5319589215515587399

/-!
# A384692: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of e.g.f. B(x)^k, where B(x) is the e.g.f. of A384691.

The programs for A384692, there is no canonical definition to state claims against.
-/

/-! ## A384692.P3052100271020140231

`A004526(A384722(n)+A384690(n))`
-/

namespace A384692.P3052100271020140231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A384722 n + A384690 n).toNat

end

end A384692.P3052100271020140231

/-! ## A384692.P6618924978737409124

`A006370(A384722(n)+A384690(n))`
-/

namespace A384692.P6618924978737409124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A384722 n + A384690 n).toNat

end

end A384692.P6618924978737409124

/-! ## A384692.P1747666443565091122

`A142150(A384722(n)+A384690(n))`
-/

namespace A384692.P1747666443565091122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A384722 n + A384690 n).toNat

end

end A384692.P1747666443565091122

/-! ## A384692.P11089788801220165987

`2*A072088(A379168(n))-A384801(n)`
-/

namespace A384692.P11089788801220165987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072088 (A379168 n).toNat - A384801 n

end

end A384692.P11089788801220165987

/-! ## A384692.P16234381916751750431

`A072088(A385062(n))*A226048(A384801(n))`
-/

namespace A384692.P16234381916751750431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A385062 n).toNat * A226048 (A384801 n).toNat

end

end A384692.P16234381916751750431

/-!
# A384694: Sum of the number of cells alive after 2 generations of Conway's game of life for initial 1 X n cells taken in all 2^n combinations of alive or dead.

The programs for A384694, the canonical program `A384694.P6283803004892063302` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A384694 has offset 0).

The definition of A384694 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A384694.P6283803004892063302

`ogf((3x^2-x^4)/(1-4x+4x^2))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A384694

/-- `ogf((3x^2-x^4)/(1-4x+4x^2))` -/
def P6283803004892063302.Spec : Prop :=
  ∀ n, P6283803004892063302.a n = A384694 n

theorem P6283803004892063302.correct : P6283803004892063302.Spec := by
  intro n
  simp only [A384694]

end A384694

/-!
# A384697: Primes of the form floor(2^k / 5).

The programs for A384697, there is no canonical definition to state claims against.
-/

/-! ## A384697.P10740188691736489618

`floor(2^A383966(n+1)/5)`
-/

namespace A384697.P10740188691736489618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (A383966 (n + 1) : ℤ) / 5⌋

end

end A384697.P10740188691736489618

