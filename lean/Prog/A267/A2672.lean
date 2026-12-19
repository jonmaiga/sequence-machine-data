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
import Seq.B000.C014
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A267200: Number of nX(n+4) arrays of permutations of n+4 copies of 0..n-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267200, there is no canonical definition to state claims against.
-/

/-! ## A267200.P12145194758646169648

`A267197(eq[7, A249900(n)])`
-/

namespace A267200.P12145194758646169648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A267200.P12145194758646169648

/-!
# A267201: Number of n X (n+5) arrays of permutations of n+5 copies of 0..n-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267201, there is no canonical definition to state claims against.
-/

/-! ## A267201.P2962032971222866999

`A267197(eq[13, A249900(n)])`
-/

namespace A267201.P2962032971222866999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A267201.P2962032971222866999

/-!
# A267202: Number of 4Xn arrays containing n copies of 0..4-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo 4 and the upper left element equal to 0.

The programs for A267202, there is no canonical definition to state claims against.
-/

/-! ## A267202.P7167375964309294517

`A267197(∑[n+3]+7)`
-/

namespace A267202.P7167375964309294517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A267202.P7167375964309294517

/-!
# A267203: Number of 5Xn arrays containing n copies of 0..5-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo 5 and the upper left element equal to 0.

The programs for A267203, there is no canonical definition to state claims against.
-/

/-! ## A267203.P14069981973734584217

`A267197(∑[n+4]+11)`
-/

namespace A267203.P14069981973734584217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A267203.P14069981973734584217

/-!
# A267204: Number of 6Xn arrays containing n copies of 0..6-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo 6 and the upper left element equal to 0.

The programs for A267204, there is no canonical definition to state claims against.
-/

/-! ## A267204.P12758888549593193979

`A267197(A056115(n)+21)`
-/

namespace A267204.P12758888549593193979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (A056115 n + 21).toNat

end

end A267204.P12758888549593193979

/-!
# A267205: Number of 7 X n arrays containing n copies of 0..7-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo 7 and the upper left element equal to 0.

The programs for A267205, there is no canonical definition to state claims against.
-/

/-! ## A267205.P5559770519146295069

`A267197(A167487(n+5))`
-/

namespace A267205.P5559770519146295069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (A167487 (n + 5)).toNat

end

end A267205.P5559770519146295069

/-! ## A267205.P6262951378394693818

`A339242(A374403(n+1))`
-/

namespace A267205.P6262951378394693818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339242 (A374403 (n + 1)).toNat

end

end A267205.P6262951378394693818

/-!
# A267206: Binary representation of the n-th iteration of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267206, there is no canonical definition to state claims against.
-/

/-! ## A267206.P6779736664022673922

`A007088(A267207(n))`
-/

namespace A267206.P6779736664022673922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267207 n).toNat

end

end A267206.P6779736664022673922

/-! ## A267206.P4868270974008398162

`A185544(2*A267207(n))`
-/

namespace A267206.P4868270974008398162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267207 n).toNat

end

end A267206.P4868270974008398162

/-!
# A267207: Decimal representation of the n-th iteration of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267207, the canonical program `A267207.P10375750185810251519` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267207 has offset 0).

The definition of A267207 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267207.P10375750185810251519

`or(A000079(n)*A282105(n), A282106(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267207

/-- `or(A000079(n)*A282105(n), A282106(n))` -/
def P10375750185810251519.Spec : Prop :=
  ∀ n, P10375750185810251519.a n = A267207 n

theorem P10375750185810251519.correct : P10375750185810251519.Spec := by
  intro n
  simp only [A267207]

end A267207

/-!
# A267208: Middle column of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267208, the canonical program `A267208.P2281753971340839585` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267208 has offset 0).

The definition of A267208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267208.P2281753971340839585

`(n²%3)^n`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267208

/-- `(n²%3)^n` -/
def P2281753971340839585.Spec : Prop :=
  ∀ n, (P2281753971340839585.a n : ℤ) = A267208 n

theorem P2281753971340839585.correct : P2281753971340839585.Spec := by
  intro n
  simp only [A267208]

end A267208

/-!
# A267209: Binary representation of the middle column of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267209, the canonical program `A267209.P15384435344150244872` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267209 has offset 0).

The definition of A267209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267209.P11405709087179267257

`ogf((1+x+x^2-x^3)/(1-10x-x^3+10x^4))`
-/

namespace A267209.P11405709087179267257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -1] [1, -10, 0, -1, 10] n

end

end A267209.P11405709087179267257

namespace A267209

/-- `ogf((1+x+x^2-x^3)/(1-10x-x^3+10x^4))` -/
def P11405709087179267257.Spec : Prop :=
  ∀ n, P11405709087179267257.a n = A267209 n

/-- Found by the tactic `generating_function`. -/
theorem P11405709087179267257.correct : P11405709087179267257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267209, Nat.add_sub_cancel, A267209.P11405709087179267257.a, A267209.P15384435344150244872.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267209

/-! ## A267209.P15384435344150244872

`n²%3+10*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267209

/-- `n²%3+10*a(n-1)` -/
def P15384435344150244872.Spec : Prop :=
  ∀ n, (P15384435344150244872.a n : ℤ) = A267209 n

theorem P15384435344150244872.correct : P15384435344150244872.Spec := by
  intro n
  simp only [A267209]

end A267209

/-! ## A267209.P5696376255381228660

`10*a(n-1)+1-char[3*n]` with `a(0)=1`
-/

namespace A267209.P5696376255381228660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + 1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A267209.P5696376255381228660

namespace A267209

/-- `10*a(n-1)+1-char[3*n]` -/
def P5696376255381228660.Spec : Prop :=
  ∀ n, P5696376255381228660.a n = A267209 n

end A267209

/-! ## A267209.P9467745572307461044

`10*a(n-1)+A011655(n)` with `a(0)=1`
-/

namespace A267209.P9467745572307461044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + A011655 n

end

end A267209.P9467745572307461044

namespace A267209

/-- `10*a(n-1)+A011655(n)` -/
def P9467745572307461044.Spec : Prop :=
  ∀ n, P9467745572307461044.a n = A267209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9467745572307461044.correct : P9467745572307461044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267209] [A267209.P9467745572307461044.a, A267209.P15384435344150244872.a] [A011655, A011655.P15232422005463079339.a]

end A267209

/-! ## A267209.P16210392782534558081

`and(1, A000032(n))+10*a(n-1)` with `a(0)=1`
-/

namespace A267209.P16210392782534558081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 (A000032 n) + 10 * a (n - 1)

end

end A267209.P16210392782534558081

namespace A267209

/-- `and(1, A000032(n))+10*a(n-1)` -/
def P16210392782534558081.Spec : Prop :=
  ∀ n, P16210392782534558081.a n = A267209 n

end A267209

/-! ## A267209.P17845268184048150570

`xor(10*a(n-1), abs(A010892(n+2)))` with `a(0)=1`
-/

namespace A267209.P17845268184048150570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (10 * a (n - 1)) |A010892 (n + 2)|

end

end A267209.P17845268184048150570

namespace A267209

/-- `xor(10*a(n-1), abs(A010892(n+2)))` -/
def P17845268184048150570.Spec : Prop :=
  ∀ n, P17845268184048150570.a n = A267209 n

end A267209

/-! ## A267209.P13772518424244779168

`xor(10*a(n-1), Δ[A002264(2*n)])` with `a(0)=1`
-/

namespace A267209.P13772518424244779168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (10 * a (n - 1)) (f1 (n + 1) - f1 n)

end

end A267209.P13772518424244779168

namespace A267209

/-- `xor(10*a(n-1), Δ[A002264(2*n)])` -/
def P13772518424244779168.Spec : Prop :=
  ∀ n, P13772518424244779168.a n = A267209 n

end A267209

/-! ## A267209.P11797424579267543316

`or(10*a(n-1), Δ[A103221(4*n)])` with `a(0)=1`
-/

namespace A267209.P11797424579267543316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (10 * a (n - 1)) (f1 (n + 1) - f1 n)

end

end A267209.P11797424579267543316

namespace A267209

/-- `or(10*a(n-1), Δ[A103221(4*n)])` -/
def P11797424579267543316.Spec : Prop :=
  ∀ n, P11797424579267543316.a n = A267209 n

end A267209

/-! ## A267209.P13047776640037091177

`or(10*a(n-1), char[A001651(n+1)])` with `a(0)=1`
-/

namespace A267209.P13047776640037091177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (10 * a (n - 1)) (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A267209.P13047776640037091177

namespace A267209

/-- `or(10*a(n-1), char[A001651(n+1)])` -/
def P13047776640037091177.Spec : Prop :=
  ∀ n, (P13047776640037091177.a n : ℤ) = A267209 n

end A267209

/-!
# A267210: Decimal representation of the middle column of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267210, the canonical program `A267210.P6211933300778176822` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267210 has offset 0).

The definition of A267210 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267210.P11751215997829006025

`ogf((1+x+x^2-x^3)/(1-2x-x^3+2x^4))`
-/

namespace A267210.P11751215997829006025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, -1] [1, -2, 0, -1, 2] n

end

end A267210.P11751215997829006025

namespace A267210

/-- `ogf((1+x+x^2-x^3)/(1-2x-x^3+2x^4))` -/
def P11751215997829006025.Spec : Prop :=
  ∀ n, P11751215997829006025.a n = A267210 n

/-- Found by the tactic `generating_function`. -/
theorem P11751215997829006025.correct : P11751215997829006025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267210, Nat.add_sub_cancel, A267210.P11751215997829006025.a, A267210.P6211933300778176822.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267210

/-! ## A267210.P6211933300778176822

`2*a(n-1)+a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=14`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267210

/-- `2*a(n-1)+a(n-3)-2*a(n-4)` -/
def P6211933300778176822.Spec : Prop :=
  ∀ n, P6211933300778176822.a n = A267210 n

theorem P6211933300778176822.correct : P6211933300778176822.Spec := by
  intro n
  simp only [A267210]

end A267210

/-! ## A267210.P15772769562924405317

`2*a(n-1)+n²%3` with `a(0)=1`
-/

namespace A267210.P15772769562924405317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + n ^ 2 % 3

end

end A267210.P15772769562924405317

namespace A267210

/-- `2*a(n-1)+n²%3` -/
def P15772769562924405317.Spec : Prop :=
  ∀ n, (P15772769562924405317.a n : ℤ) = A267210 n

end A267210

/-! ## A267210.P6168521613490413506

`row(n%3)+2*a(n-1)` with `a(0)=1`
-/

namespace A267210.P6168521613490413506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow (n % 3) + 2 * a (n - 1)

end

end A267210.P6168521613490413506

namespace A267210

/-- `row(n%3)+2*a(n-1)` -/
def P6168521613490413506.Spec : Prop :=
  ∀ n, (P6168521613490413506.a n : ℤ) = A267210 n

end A267210

/-! ## A267210.P15183291153354467529

`gcd(3, n)%3+2*a(n-1)` with `a(0)=1`
-/

namespace A267210.P15183291153354467529
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd 3 n % 3 + 2 * a (n - 1)

end

end A267210.P15183291153354467529

namespace A267210

/-- `gcd(3, n)%3+2*a(n-1)` -/
def P15183291153354467529.Spec : Prop :=
  ∀ n, (P15183291153354467529.a n : ℤ) = A267210 n

end A267210

/-! ## A267210.P7893901186784464754

`(n*n)%3+2*a(n-1)` with `a(0)=1`
-/

namespace A267210.P7893901186784464754
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * n % 3 + 2 * a (n - 1)

end

end A267210.P7893901186784464754

namespace A267210

/-- `(n*n)%3+2*a(n-1)` -/
def P7893901186784464754.Spec : Prop :=
  ∀ n, (P7893901186784464754.a n : ℤ) = A267210 n

end A267210

/-! ## A267210.P8124139990713806814

`1+2*a(n-1)-char[3*n]` with `a(0)=1`
-/

namespace A267210.P8124139990713806814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + (2 * a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A267210.P8124139990713806814

namespace A267210

/-- `1+2*a(n-1)-char[3*n]` -/
def P8124139990713806814.Spec : Prop :=
  ∀ n, P8124139990713806814.a n = A267210 n

end A267210

/-! ## A267210.P10922489486442250031

`A033129(n)+2^n`
-/

namespace A267210.P10922489486442250031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033129 n + (2 ^ n : ℤ)

end

end A267210.P10922489486442250031

namespace A267210

/-- `A033129(n)+2^n` -/
def P10922489486442250031.Spec : Prop :=
  ∀ n, P10922489486442250031.a n = A267210 n

end A267210

/-! ## A267210.P1664862306918628767

`and(1, A000032(n))+2*a(n-1)` with `a(0)=1`
-/

namespace A267210.P1664862306918628767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 (A000032 n) + 2 * a (n - 1)

end

end A267210.P1664862306918628767

namespace A267210

/-- `and(1, A000032(n))+2*a(n-1)` -/
def P1664862306918628767.Spec : Prop :=
  ∀ n, P1664862306918628767.a n = A267210 n

end A267210

/-! ## A267210.P9258039551639444617

`and(1, A000045(n))+2*a(n-1)` with `a(0)=1`
-/

namespace A267210.P9258039551639444617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 (A000045 n) + 2 * a (n - 1)

end

end A267210.P9258039551639444617

namespace A267210

/-- `and(1, A000045(n))+2*a(n-1)` -/
def P9258039551639444617.Spec : Prop :=
  ∀ n, P9258039551639444617.a n = A267210 n

end A267210

/-! ## A267210.P9825338564194939022

`a(n-1)+A011655(n)+a(n-1)` with `a(0)=1`
-/

namespace A267210.P9825338564194939022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A011655 n + a (n - 1))

end

end A267210.P9825338564194939022

namespace A267210

/-- `a(n-1)+A011655(n)+a(n-1)` -/
def P9825338564194939022.Spec : Prop :=
  ∀ n, P9825338564194939022.a n = A267210 n

end A267210

/-! ## A267210.P1884432284056282975

`a(n-1)+A267208(n)+a(n-1)` with `a(0)=1`
-/

namespace A267210.P1884432284056282975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A267208 n + a (n - 1))

end

end A267210.P1884432284056282975

namespace A267210

/-- `a(n-1)+A267208(n)+a(n-1)` -/
def P1884432284056282975.Spec : Prop :=
  ∀ n, P1884432284056282975.a n = A267210 n

end A267210

/-! ## A267210.P9283294884592298065

`A057744(n)+A000225(n)`
-/

namespace A267210.P9283294884592298065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057744 n + A000225 n

end

end A267210.P9283294884592298065

namespace A267210

/-- `A057744(n)+A000225(n)` -/
def P9283294884592298065.Spec : Prop :=
  ∀ n, P9283294884592298065.a n = A267210 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9283294884592298065.correct : P9283294884592298065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267210] [A267210.P9283294884592298065.a, A267210.P6211933300778176822.a] [A000225, A000225.P6535533121115206393.a, A057744, A057744.P10807636201568550256.a]

end A267210

/-! ## A267210.P2720215811553932535

`A126646(n)-A155803(n)`
-/

namespace A267210.P2720215811553932535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A155803 n

end

end A267210.P2720215811553932535

namespace A267210

/-- `A126646(n)-A155803(n)` -/
def P2720215811553932535.Spec : Prop :=
  ∀ n, P2720215811553932535.a n = A267210 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2720215811553932535.correct : P2720215811553932535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267210] [A267210.P2720215811553932535.a, A267210.P6211933300778176822.a] [A126646, A126646.P3746310572697910447.a, A155803, A155803.P2682710491917119782.a]

end A267210

/-! ## A267210.P12167918517603732261

`or(A003945(n), A033129(n))`
-/

namespace A267210.P12167918517603732261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003945 n) (A033129 n)

end

end A267210.P12167918517603732261

namespace A267210

/-- `or(A003945(n), A033129(n))` -/
def P12167918517603732261.Spec : Prop :=
  ∀ n, P12167918517603732261.a n = A267210 n

end A267210

/-! ## A267210.P11101560324746840222

`or(A033129(n), A290859(n))`
-/

namespace A267210.P11101560324746840222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A033129 n) (A290859 n)

end

end A267210.P11101560324746840222

namespace A267210

/-- `or(A033129(n), A290859(n))` -/
def P11101560324746840222.Spec : Prop :=
  ∀ n, P11101560324746840222.a n = A267210 n

end A267210

/-! ## A267210.P9001149182954384560

`xor(A000079(n), A033129(n))`
-/

namespace A267210.P9001149182954384560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000079 n) (A033129 n)

end

end A267210.P9001149182954384560

namespace A267210

/-- `xor(A000079(n), A033129(n))` -/
def P9001149182954384560.Spec : Prop :=
  ∀ n, P9001149182954384560.a n = A267210 n

end A267210

/-! ## A267210.P12884373482474197789

`A000225(n)+A033129(n)+1`
-/

namespace A267210.P12884373482474197789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (A033129 n + 1)

end

end A267210.P12884373482474197789

namespace A267210

/-- `A000225(n)+A033129(n)+1` -/
def P12884373482474197789.Spec : Prop :=
  ∀ n, P12884373482474197789.a n = A267210 n

end A267210

/-! ## A267210.P6319148041133979479

`A294627(n)+A033120(n+1)`
-/

namespace A267210.P6319148041133979479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294627 n + A033120 (n + 1)

end

end A267210.P6319148041133979479

namespace A267210

/-- `A294627(n)+A033120(n+1)` -/
def P6319148041133979479.Spec : Prop :=
  ∀ n, P6319148041133979479.a n = A267210 n

end A267210

/-! ## A267210.P5775802724575482021

`A000079(n)+A057744(n)-1`
-/

namespace A267210.P5775802724575482021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A057744 n - 1)

end

end A267210.P5775802724575482021

namespace A267210

/-- `A000079(n)+A057744(n)-1` -/
def P5775802724575482021.Spec : Prop :=
  ∀ n, P5775802724575482021.a n = A267210 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5775802724575482021.correct : P5775802724575482021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267210] [A267210.P5775802724575482021.a, A267210.P6211933300778176822.a] [A000079, A000079.P10855139691139572931.a, A057744, A057744.P10807636201568550256.a]

end A267210

/-!
# A267211: Number of ON (black) cells in the n-th iteration of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267211, the canonical program `A267211.P11283807270020127973` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267211 has offset 0).

The definition of A267211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267211.P66189300824143587

`ogf((1+x+5x^2+x^3+5x^4+x^5+3x^6-3x^7)/(1-x^3-x^4+x^7))`
-/

namespace A267211.P66189300824143587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 5, 1, 5, 1, 3, -3] [1, 0, 0, -1, -1, 0, 0, 1] n

end

end A267211.P66189300824143587

namespace A267211

/-- `ogf((1+x+5x^2+x^3+5x^4+x^5+3x^6-3x^7)/(1-x^3-x^4+x^7))` -/
def P66189300824143587.Spec : Prop :=
  ∀ n, P66189300824143587.a n = A267211 n

/-- Found by the tactic `generating_function`. -/
theorem P66189300824143587.correct : P66189300824143587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267211, Nat.add_sub_cancel, A267211.P66189300824143587.a, A267211.P11283807270020127973.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267211

/-! ## A267211.P11283807270020127973

`a(n-3)+a(n-4)-a(n-7)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=2, a(4)=7, a(5)=7, a(6)=10, a(7)=5`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267211

/-- `a(n-3)+a(n-4)-a(n-7)` -/
def P11283807270020127973.Spec : Prop :=
  ∀ n, P11283807270020127973.a n = A267211 n

theorem P11283807270020127973.correct : P11283807270020127973.Spec := by
  intro n
  simp only [A267211]

end A267211

/-! ## A267211.P12325479921919876848

`Δ[n²]-A267213(n)`
-/

namespace A267211.P12325479921919876848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267213 n

end

end A267211.P12325479921919876848

namespace A267211

/-- `Δ[n²]-A267213(n)` -/
def P12325479921919876848.Spec : Prop :=
  ∀ n, P12325479921919876848.a n = A267211 n

end A267211

/-! ## A267211.P1072186173672356236

`n+1-A267213(n%(n+1))+n`
-/

namespace A267211.P1072186173672356236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A267213 (n % (n + 1)) + (n : ℤ)

end

end A267211.P1072186173672356236

namespace A267211

/-- `n+1-A267213(n%(n+1))+n` -/
def P1072186173672356236.Spec : Prop :=
  ∀ n, P1072186173672356236.a n = A267211 n

end A267211

/-! ## A267211.P7110197679853928555

`A000290(n+1)-(A267213(n)+A000290(n))`
-/

namespace A267211.P7110197679853928555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A267213 n + A000290 n)

end

end A267211.P7110197679853928555

namespace A267211

/-- `A000290(n+1)-(A267213(n)+A000290(n))` -/
def P7110197679853928555.Spec : Prop :=
  ∀ n, P7110197679853928555.a n = A267211 n

end A267211

/-! ## A267211.P14291975525925296981

`2*n+1-Δ[A267214(A000007(n)-1+n)]`
-/

namespace A267211.P14291975525925296981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267214 (A000007 n - 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - (f1 (n + 1) - f1 n)

end

end A267211.P14291975525925296981

namespace A267211

/-- `2*n+1-Δ[A267214(A000007(n)-1+n)]` -/
def P14291975525925296981.Spec : Prop :=
  ∀ n, P14291975525925296981.a n = A267211 n

end A267211

/-! ## A267211.P13215820112351058481

`A005408(n)-Δ[A267214(n-(1-A000007(n)))]`
-/

namespace A267211.P13215820112351058481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267214 ((n : ℤ) - (1 - A000007 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - (f1 (n + 1) - f1 n)

end

end A267211.P13215820112351058481

namespace A267211

/-- `A005408(n)-Δ[A267214(n-(1-A000007(n)))]` -/
def P13215820112351058481.Spec : Prop :=
  ∀ n, P13215820112351058481.a n = A267211 n

end A267211

/-! ## A267211.P3367975601798935549

`∑{digits}[A267206(n), #]`
-/

namespace A267211.P3367975601798935549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A267211.P3367975601798935549

namespace A267211

/-- `∑{digits}[A267206(n), #]` -/
def P3367975601798935549.Spec : Prop :=
  ∀ n, (P3367975601798935549.a n : ℤ) = A267211 n

end A267211

/-!
# A267212: Total number of ON (black) cells after n iterations of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267212, the canonical program `A267212.P5567742225151797128` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267212 has offset 0).

The definition of A267212 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267212.P17758666763680819687

`ogf((1+x+5x^2+x^3+5x^4+x^5+3x^6-3x^7)/(1-x-x^3+x^5+x^7-x^8))`
-/

namespace A267212.P17758666763680819687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 5, 1, 5, 1, 3, -3] [1, -1, 0, -1, 0, 1, 0, 1, -1] n

end

end A267212.P17758666763680819687

namespace A267212

/-- `ogf((1+x+5x^2+x^3+5x^4+x^5+3x^6-3x^7)/(1-x-x^3+x^5+x^7-x^8))` -/
def P17758666763680819687.Spec : Prop :=
  ∀ n, P17758666763680819687.a n = A267212 n

/-- Found by the tactic `generating_function`. -/
theorem P17758666763680819687.correct : P17758666763680819687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267212, Nat.add_sub_cancel, A267212.P17758666763680819687.a, A267212.P5567742225151797128.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267212

/-! ## A267212.P5567742225151797128

`a(n-1)+a(n-3)-a(n-5)-a(n-7)+a(n-8)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=9, a(4)=16, a(5)=23, a(6)=33, a(7)=38`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267212

/-- `a(n-1)+a(n-3)-a(n-5)-a(n-7)+a(n-8)` -/
def P5567742225151797128.Spec : Prop :=
  ∀ n, P5567742225151797128.a n = A267212 n

theorem P5567742225151797128.correct : P5567742225151797128.Spec := by
  intro n
  simp only [A267212]

end A267212

/-! ## A267212.P18084819597987666010

`∑[A267211(n)]`
-/

namespace A267212.P18084819597987666010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267212.P18084819597987666010

namespace A267212

/-- `∑[A267211(n)]` -/
def P18084819597987666010.Spec : Prop :=
  ∀ n, P18084819597987666010.a n = A267212 n

end A267212

/-! ## A267212.P18143568830665848434

`(n+1)²-A267214(n)`
-/

namespace A267212.P18143568830665848434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A267214 n

end

end A267212.P18143568830665848434

namespace A267212

/-- `(n+1)²-A267214(n)` -/
def P18143568830665848434.Spec : Prop :=
  ∀ n, P18143568830665848434.a n = A267212 n

end A267212

/-! ## A267212.P8350469392886308127

`∑[Δ[n²]-A267213(n)]`
-/

namespace A267212.P8350469392886308127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267212.P8350469392886308127

namespace A267212

/-- `∑[Δ[n²]-A267213(n)]` -/
def P8350469392886308127.Spec : Prop :=
  ∀ n, P8350469392886308127.a n = A267212 n

end A267212

/-! ## A267212.P3314899469303193365

`A267211(n%A151800(n))+a(n-1)` with `a(0)=1`
-/

namespace A267212.P3314899469303193365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A267211 (Int.tmod (n : ℤ) (A151800 n)).toNat + a (n - 1)

end

end A267212.P3314899469303193365

namespace A267212

/-- `A267211(n%A151800(n))+a(n-1)` -/
def P3314899469303193365.Spec : Prop :=
  ∀ n, P3314899469303193365.a n = A267212 n

end A267212

/-! ## A267212.P18272476326556228932

`a(n-1)+A317439(n+1)-A267213(n)` with `a(0)=1, a(1)=2`
-/

namespace A267212.P18272476326556228932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (A317439 (n + 1) - A267213 n)

end

end A267212.P18272476326556228932

namespace A267212

/-- `a(n-1)+A317439(n+1)-A267213(n)` -/
def P18272476326556228932.Spec : Prop :=
  ∀ n, P18272476326556228932.a n = A267212 n

end A267212

/-! ## A267212.P16669887606614275252

`∑[∑{digits}[A267206(n), #]]`
-/

namespace A267212.P16669887606614275252
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267206 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267212.P16669887606614275252

namespace A267212

/-- `∑[∑{digits}[A267206(n), #]]` -/
def P16669887606614275252.Spec : Prop :=
  ∀ n, (P16669887606614275252.a n : ℤ) = A267212 n

end A267212

/-!
# A267213: Number of OFF (white) cells in the n-th iteration of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267213, the canonical program `A267213.P2053160139325835647` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267213 has offset 0).

The definition of A267213 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267213.P13541207964518904334

`ogf((2x+5x^3+2x^5-2x^6+3x^7)/(1-x^3-x^4+x^7))`
-/

namespace A267213.P13541207964518904334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 0, 5, 0, 2, -2, 3] [1, 0, 0, -1, -1, 0, 0, 1] n

end

end A267213.P13541207964518904334

namespace A267213

/-- `ogf((2x+5x^3+2x^5-2x^6+3x^7)/(1-x^3-x^4+x^7))` -/
def P13541207964518904334.Spec : Prop :=
  ∀ n, P13541207964518904334.a n = A267213 n

/-- Found by the tactic `generating_function`. -/
theorem P13541207964518904334.correct : P13541207964518904334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267213, Nat.add_sub_cancel, A267213.P13541207964518904334.a, A267213.P2053160139325835647.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267213

/-! ## A267213.P2053160139325835647

`a(n-3)+a(n-4)-a(n-7)` with `a(0)=0, a(1)=2, a(2)=0, a(3)=5, a(4)=2, a(5)=4, a(6)=3, a(7)=10`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267213

/-- `a(n-3)+a(n-4)-a(n-7)` -/
def P2053160139325835647.Spec : Prop :=
  ∀ n, P2053160139325835647.a n = A267213 n

theorem P2053160139325835647.correct : P2053160139325835647.Spec := by
  intro n
  simp only [A267213]

end A267213

/-! ## A267213.P1913341187532772235

`Δ[n²]-A267211(n)`
-/

namespace A267213.P1913341187532772235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267211 n

end

end A267213.P1913341187532772235

namespace A267213

/-- `Δ[n²]-A267211(n)` -/
def P1913341187532772235.Spec : Prop :=
  ∀ n, P1913341187532772235.a n = A267213 n

end A267213

/-! ## A267213.P6532600244887485235

`A000027(n+1)+n-A267211(n)`
-/

namespace A267213.P6532600244887485235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A267211 n)

end

end A267213.P6532600244887485235

namespace A267213

/-- `A000027(n+1)+n-A267211(n)` -/
def P6532600244887485235.Spec : Prop :=
  ∀ n, P6532600244887485235.a n = A267213 n

end A267213

/-! ## A267213.P8290604024253839739

`n+1-A267211(n%A151800(n))+n`
-/

namespace A267213.P8290604024253839739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A267211 (Int.tmod (n : ℤ) (A151800 n)).toNat + (n : ℤ)

end

end A267213.P8290604024253839739

namespace A267213

/-- `n+1-A267211(n%A151800(n))+n` -/
def P8290604024253839739.Spec : Prop :=
  ∀ n, P8290604024253839739.a n = A267213 n

end A267213

/-! ## A267213.P11771617456025309022

`Δ[A267214(A000007(n)-1+n)]`
-/

namespace A267213.P11771617456025309022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267214 (A000007 n - 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A267213.P11771617456025309022

namespace A267213

/-- `Δ[A267214(A000007(n)-1+n)]` -/
def P11771617456025309022.Spec : Prop :=
  ∀ n, P11771617456025309022.a n = A267213 n

end A267213

/-! ## A267213.P5684545846542936479

`Δ[A267214(n-(1-A000007(n)))]`
-/

namespace A267213.P5684545846542936479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267214 ((n : ℤ) - (1 - A000007 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A267213.P5684545846542936479

namespace A267213

/-- `Δ[A267214(n-(1-A000007(n)))]` -/
def P5684545846542936479.Spec : Prop :=
  ∀ n, P5684545846542936479.a n = A267213 n

end A267213

/-! ## A267213.P14994197834500478626

`A244321(A244322(n+1))+n-A267211(n)`
-/

namespace A267213.P14994197834500478626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244321 (A244322 (n + 1)).toNat + ((n : ℤ) - A267211 n)

end

end A267213.P14994197834500478626

namespace A267213

/-- `A244321(A244322(n+1))+n-A267211(n)` -/
def P14994197834500478626.Spec : Prop :=
  ∀ n, P14994197834500478626.a n = A267213 n

end A267213

/-! ## A267213.P10373706664489511721

`A004736(∑[n]+1)+n-A267211(n)`
-/

namespace A267213.P10373706664489511721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + ((n : ℤ) - A267211 n)

end

end A267213.P10373706664489511721

namespace A267213

/-- `A004736(∑[n]+1)+n-A267211(n)` -/
def P10373706664489511721.Spec : Prop :=
  ∀ n, P10373706664489511721.a n = A267213 n

end A267213

/-!
# A267214: Total number of OFF (white) cells after n iterations of the "Rule 109" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267214, the canonical program `A267214.P18272378131960014545` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267214 has offset 0).

The definition of A267214 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267214.P2254316521393194764

`ogf((2x+5x^3+2x^5-2x^6+3x^7)/(1-x-x^3+x^5+x^7-x^8))`
-/

namespace A267214.P2254316521393194764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 0, 5, 0, 2, -2, 3] [1, -1, 0, -1, 0, 1, 0, 1, -1] n

end

end A267214.P2254316521393194764

namespace A267214

/-- `ogf((2x+5x^3+2x^5-2x^6+3x^7)/(1-x-x^3+x^5+x^7-x^8))` -/
def P2254316521393194764.Spec : Prop :=
  ∀ n, P2254316521393194764.a n = A267214 n

/-- Found by the tactic `generating_function`. -/
theorem P2254316521393194764.correct : P2254316521393194764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267214, Nat.add_sub_cancel, A267214.P2254316521393194764.a, A267214.P18272378131960014545.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267214

/-! ## A267214.P18272378131960014545

`a(n-1)+a(n-3)-a(n-5)-a(n-7)+a(n-8)` with `a(0)=0, a(1)=2, a(2)=2, a(3)=7, a(4)=9, a(5)=13, a(6)=16, a(7)=26`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267214

/-- `a(n-1)+a(n-3)-a(n-5)-a(n-7)+a(n-8)` -/
def P18272378131960014545.Spec : Prop :=
  ∀ n, P18272378131960014545.a n = A267214 n

theorem P18272378131960014545.correct : P18272378131960014545.Spec := by
  intro n
  simp only [A267214]

end A267214

/-! ## A267214.P16925127444290568404

`∑[A267213(n)]`
-/

namespace A267214.P16925127444290568404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267214.P16925127444290568404

namespace A267214

/-- `∑[A267213(n)]` -/
def P16925127444290568404.Spec : Prop :=
  ∀ n, P16925127444290568404.a n = A267214 n

end A267214

/-! ## A267214.P17768858314942897157

`(n+1)²-A267212(n)`
-/

namespace A267214.P17768858314942897157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A267212 n

end

end A267214.P17768858314942897157

namespace A267214

/-- `(n+1)²-A267212(n)` -/
def P17768858314942897157.Spec : Prop :=
  ∀ n, P17768858314942897157.a n = A267214 n

end A267214

/-! ## A267214.P9062331958217676042

`∑[Δ[n²]-A267211(n)]`
-/

namespace A267214.P9062331958217676042
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267214.P9062331958217676042

namespace A267214

/-- `∑[Δ[n²]-A267211(n)]` -/
def P9062331958217676042.Spec : Prop :=
  ∀ n, P9062331958217676042.a n = A267214 n

end A267214

/-! ## A267214.P4781115607031341712

`A000027(n+1)²-∑[A267211(n)]`
-/

namespace A267214.P4781115607031341712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267214.P4781115607031341712

namespace A267214

/-- `A000027(n+1)²-∑[A267211(n)]` -/
def P4781115607031341712.Spec : Prop :=
  ∀ n, P4781115607031341712.a n = A267214 n

end A267214

/-! ## A267214.P1899155286249548430

`A000217(n+1)+∑[n-A267211(n)]`
-/

namespace A267214.P1899155286249548430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A267211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267214.P1899155286249548430

namespace A267214

/-- `A000217(n+1)+∑[n-A267211(n)]` -/
def P1899155286249548430.Spec : Prop :=
  ∀ n, P1899155286249548430.a n = A267214 n

end A267214

/-!
# A267215: Integers k such that k! is the sum of 3 squares.

The programs for A267215, there is no canonical definition to state claims against.
-/

/-! ## A267215.P5962274007037196706

`comp[A084953(1+n)]`
-/

namespace A267215.P5962274007037196706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084953 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A267215.P5962274007037196706

/-! ## A267215.P9449063955235052656

`lt[char[A084953(A344180(n))], 1]`
-/

namespace A267215.P9449063955235052656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084953 (A344180 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A267215.P9449063955235052656

/-! ## A267215.P11466623640011346452

`lt[char[A084953(n+1)], A353801(n+1)]`
-/

namespace A267215.P11466623640011346452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084953 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A267215.P11466623640011346452

/-! ## A267215.P385869413793342970

`lt[2%(char[A084953(n+1)]*A213564(n+1)+1), 2]`
-/

namespace A267215.P385869413793342970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084953 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 2 (((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A213564 (n + 1) + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A267215.P385869413793342970

/-!
# A267216: Numbers D such that D^2 = A^2 + B^3 + C^4 has more than two solutions in positive integers (A, B, C).

The programs for A267216, there is no canonical definition to state claims against.
-/

/-! ## A267216.P780026091401726557

`lt[2, A180243(1+n)]+1`
-/

namespace A267216.P780026091401726557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180243 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A267216.P780026091401726557

/-! ## A267216.P11948806615986782602

`lt[14, a(A180243(n))²]` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A267216.P11948806615986782602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2] fun n f2 =>
  f2 (A180243 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A267216.P11948806615986782602

/-! ## A267216.P8498666929248691572

`lt[2, A180243(A028310(n))]`
-/

namespace A267216.P8498666929248691572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180243 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267216.P8498666929248691572

/-! ## A267216.P4783373470604531988

`eq[1, A216228(a(A180243(n)))]` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A267216.P4783373470604531988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n f2 =>
  A216228 (f2 (A180243 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267216.P4783373470604531988

/-! ## A267216.P6358044853723295128

`eq[1, A000009(a(A180243(n)))]` with `a(0)=3, a(1)=3, a(2)=3`
-/

namespace A267216.P6358044853723295128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 3] fun n f2 =>
  A000009 (f2 (A180243 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267216.P6358044853723295128

/-! ## A267216.P2898996264277515028

`eq[1, A000010(a(A180243(n)))]` with `a(0)=3, a(1)=3, a(2)=3`
-/

namespace A267216.P2898996264277515028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 3] fun n f2 =>
  A000010 (f2 (A180243 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267216.P2898996264277515028

/-! ## A267216.P15545107891903721592

`eq[1, A000045(a(A180243(n)))]` with `a(0)=3, a(1)=3, a(2)=3`
-/

namespace A267216.P15545107891903721592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 3] fun n f2 =>
  A000045 (f2 (A180243 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267216.P15545107891903721592

/-!
# A267217: 10-gonal (or decagonal) numbers with prime indices.

The programs for A267217, the canonical program `A267217.P10913398264968307580` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267217 has offset 1).

The definition of A267217 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A267217.P9129549233355916005

`A000040(n+1)*(4*A000040(n+1)-3)`
-/

namespace A267217.P9129549233355916005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (4 * A000040 (n + 1) - 3)

end

end A267217.P9129549233355916005

namespace A267217

/-- `A000040(n+1)*(4*A000040(n+1)-3)` -/
def P9129549233355916005.Spec : Prop :=
  ∀ n, P9129549233355916005.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9129549233355916005.correct : P9129549233355916005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P9129549233355916005.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a]

end A267217

/-! ## A267217.P10913398264968307580

`A001107(A000040(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267217

/-- `A001107(A000040(n+1))` -/
def P10913398264968307580.Spec : Prop :=
  ∀ n, P10913398264968307580.a n = A267217 (n + 1)

theorem P10913398264968307580.correct : P10913398264968307580.Spec := by
  intro n
  simp only [A267217, Nat.add_sub_cancel]

end A267217

/-! ## A267217.P15419689181484927532

`A267144(1+n)+A036689(n+1)`
-/

namespace A267217.P15419689181484927532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267144 (1 + n) + A036689 (n + 1)

end

end A267217.P15419689181484927532

namespace A267217

/-- `A267144(1+n)+A036689(n+1)` -/
def P15419689181484927532.Spec : Prop :=
  ∀ n, P15419689181484927532.a n = A267217 (n + 1)

end A267217

/-! ## A267217.P8143980076194001259

`A069262(n+1)-A001748(n+1)`
-/

namespace A267217.P8143980076194001259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069262 (n + 1) - A001748 (n + 1)

end

end A267217.P8143980076194001259

namespace A267217

/-- `A069262(n+1)-A001748(n+1)` -/
def P8143980076194001259.Spec : Prop :=
  ∀ n, P8143980076194001259.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8143980076194001259.correct : P8143980076194001259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P8143980076194001259.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001748, A001748.P16019639290970068825.a, A069262, A069262.P1637468412186767431.a]

end A267217

/-! ## A267217.P17323109983301260572

`A133064(n+1)%A181149(n+1)`
-/

namespace A267217.P17323109983301260572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133064 (n + 1)) (A181149 (n + 1))

end

end A267217.P17323109983301260572

namespace A267217

/-- `A133064(n+1)%A181149(n+1)` -/
def P17323109983301260572.Spec : Prop :=
  ∀ n, P17323109983301260572.a n = A267217 (n + 1)

end A267217

/-! ## A267217.P14221869004474046711

`A100484(n+1)²-A001748(n+1)`
-/

namespace A267217.P14221869004474046711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) ^ 2 - A001748 (n + 1)

end

end A267217.P14221869004474046711

namespace A267217

/-- `A100484(n+1)²-A001748(n+1)` -/
def P14221869004474046711.Spec : Prop :=
  ∀ n, P14221869004474046711.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14221869004474046711.correct : P14221869004474046711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P14221869004474046711.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001748, A001748.P16019639290970068825.a, A100484, A100484.P9678625670825099636.a]

end A267217

/-! ## A267217.P3166162587859907764

`A117961(n+1)+2*A036689(n+1)`
-/

namespace A267217.P3166162587859907764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117961 (n + 1) + 2 * A036689 (n + 1)

end

end A267217.P3166162587859907764

namespace A267217

/-- `A117961(n+1)+2*A036689(n+1)` -/
def P3166162587859907764.Spec : Prop :=
  ∀ n, P3166162587859907764.a n = A267217 (n + 1)

end A267217

/-! ## A267217.P9781319300087562108

`2*A117961(n+1)-A000040(n+1)`
-/

namespace A267217.P9781319300087562108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117961 (n + 1) - A000040 (n + 1)

end

end A267217.P9781319300087562108

namespace A267217

/-- `2*A117961(n+1)-A000040(n+1)` -/
def P9781319300087562108.Spec : Prop :=
  ∀ n, P9781319300087562108.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9781319300087562108.correct : P9781319300087562108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P9781319300087562108.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A117961, A117961.P13445040666802526157.a, A000384, A000384.P5392390561999168282.a]

end A267217

/-! ## A267217.P13008655928989332823

`2*A267144(n+1)-A117961(n+1)`
-/

namespace A267217.P13008655928989332823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A267144 (n + 1) - A117961 (n + 1)

end

end A267217.P13008655928989332823

namespace A267217

/-- `2*A267144(n+1)-A117961(n+1)` -/
def P13008655928989332823.Spec : Prop :=
  ∀ n, P13008655928989332823.a n = A267217 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13008655928989332823.correct : P13008655928989332823.Spec := by
  intro n
  simp only [A267217, Nat.add_sub_cancel, A267217.P13008655928989332823.a, A267217.P10913398264968307580.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A117961, A117961.P13445040666802526157.a, A267144, A267144.P16510657683815295351.a, A000384, A000384.P5392390561999168282.a, A000567, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267217

/-! ## A267217.P15543986824180023343

`A006093(n+1)+(A131426(n+1)+2)²`
-/

namespace A267217.P15543986824180023343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A131426 (n + 1) + 2) ^ 2

end

end A267217.P15543986824180023343

namespace A267217

/-- `A006093(n+1)+(A131426(n+1)+2)²` -/
def P15543986824180023343.Spec : Prop :=
  ∀ n, P15543986824180023343.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15543986824180023343.correct : P15543986824180023343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P15543986824180023343.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A006093, A006093.P2906174024863549003.a, A131426, A131426.P1992533446428371945.a]

end A267217

/-! ## A267217.P8639758564621703557

`A006093(n+1)+(2-A072055(n+1))²`
-/

namespace A267217.P8639758564621703557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (2 - A072055 (n + 1)) ^ 2

end

end A267217.P8639758564621703557

namespace A267217

/-- `A006093(n+1)+(2-A072055(n+1))²` -/
def P8639758564621703557.Spec : Prop :=
  ∀ n, P8639758564621703557.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8639758564621703557.correct : P8639758564621703557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P8639758564621703557.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A006093, A006093.P2906174024863549003.a, A072055, A072055.P8252801676711237860.a]

end A267217

/-! ## A267217.P16840701819322937573

`A000040(n+1)²+2*A179545(n+1)`
-/

namespace A267217.P16840701819322937573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 + 2 * A179545 (n + 1)

end

end A267217.P16840701819322937573

namespace A267217

/-- `A000040(n+1)²+2*A179545(n+1)` -/
def P16840701819322937573.Spec : Prop :=
  ∀ n, P16840701819322937573.a n = A267217 (n + 1)

end A267217

/-! ## A267217.P14042983153899344787

`(2*A000040(n+1))²-A001748(n+1)`
-/

namespace A267217.P14042983153899344787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A000040 (n + 1)) ^ 2 - A001748 (n + 1)

end

end A267217.P14042983153899344787

namespace A267217

/-- `(2*A000040(n+1))²-A001748(n+1)` -/
def P14042983153899344787.Spec : Prop :=
  ∀ n, P14042983153899344787.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14042983153899344787.correct : P14042983153899344787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P14042983153899344787.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001748, A001748.P16019639290970068825.a]

end A267217

/-! ## A267217.P17873590419234045163

`(A001749(n+1)/2)²-A001748(n+1)`
-/

namespace A267217.P17873590419234045163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001749 (n + 1) : ℚ) / 2) ^ 2 - (A001748 (n + 1) : ℚ)

end

end A267217.P17873590419234045163

namespace A267217

/-- `(A001749(n+1)/2)²-A001748(n+1)` -/
def P17873590419234045163.Spec : Prop :=
  ∀ n, P17873590419234045163.a n = (A267217 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17873590419234045163.correct : P17873590419234045163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P17873590419234045163.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001748, A001748.P16019639290970068825.a, A001749, A001749.P16106244962881767471.a]

end A267217

/-! ## A267217.P5126270673250785219

`A001248(n+1)+A267144(n+1)-A000040(n+1)`
-/

namespace A267217.P5126270673250785219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + (A267144 (n + 1) - A000040 (n + 1))

end

end A267217.P5126270673250785219

namespace A267217

/-- `A001248(n+1)+A267144(n+1)-A000040(n+1)` -/
def P5126270673250785219.Spec : Prop :=
  ∀ n, P5126270673250785219.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5126270673250785219.correct : P5126270673250785219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P5126270673250785219.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001248, A001248.P16278241061688229202.a, A267144, A267144.P16510657683815295351.a, A000567, A000567.P17850767079432249295.a]

end A267217

/-! ## A267217.P17407370101000866011

`A117961(n+1)+A267144(n+1)-A001248(n+1)`
-/

namespace A267217.P17407370101000866011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117961 (n + 1) + (A267144 (n + 1) - A001248 (n + 1))

end

end A267217.P17407370101000866011

namespace A267217

/-- `A117961(n+1)+A267144(n+1)-A001248(n+1)` -/
def P17407370101000866011.Spec : Prop :=
  ∀ n, P17407370101000866011.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17407370101000866011.correct : P17407370101000866011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P17407370101000866011.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A001248, A001248.P16278241061688229202.a, A117961, A117961.P13445040666802526157.a, A267144, A267144.P16510657683815295351.a, A000384, A000384.P5392390561999168282.a, A000567, A000567.P17850767079432249295.a]

end A267217

/-! ## A267217.P3800571258439725128

`A116995(n+1)+A267144(n+1)-A034953(n+1)`
-/

namespace A267217.P3800571258439725128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116995 (n + 1) + (A267144 (n + 1) - A034953 (n + 1))

end

end A267217.P3800571258439725128

namespace A267217

/-- `A116995(n+1)+A267144(n+1)-A034953(n+1)` -/
def P3800571258439725128.Spec : Prop :=
  ∀ n, P3800571258439725128.a n = A267217 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3800571258439725128.correct : P3800571258439725128.Spec := by
  intro n
  simp only [A267217, Nat.add_sub_cancel, A267217.P3800571258439725128.a, A267217.P10913398264968307580.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A034953, A034953.P12568728140146877898.a, A116995, A116995.P12832703324765891542.a, A267144, A267144.P16510657683815295351.a, A000217, A000217.P10269402890581615239.a, A000326, A000326.P15785277619453972366.a, A000567, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A267217

/-! ## A267217.P12236440695119889238

`A006093(n+1)+(A006093(n+1)+A000040(n+1))²`
-/

namespace A267217.P12236440695119889238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A006093 (n + 1) + A000040 (n + 1)) ^ 2

end

end A267217.P12236440695119889238

namespace A267217

/-- `A006093(n+1)+(A006093(n+1)+A000040(n+1))²` -/
def P12236440695119889238.Spec : Prop :=
  ∀ n, P12236440695119889238.a n = A267217 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12236440695119889238.correct : P12236440695119889238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267217] [A267217.P12236440695119889238.a, A267217.P10913398264968307580.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001107, A001107.P15766833630772781234.a, A006093, A006093.P2906174024863549003.a]

end A267217

/-! ## A267217.P7123722551626247228

`A001747(n+2)²-A112773(n+2)`
-/

namespace A267217.P7123722551626247228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 2) ^ 2 - A112773 (n + 2)

end

end A267217.P7123722551626247228

namespace A267217

/-- `A001747(n+2)²-A112773(n+2)` -/
def P7123722551626247228.Spec : Prop :=
  ∀ n, P7123722551626247228.a n = A267217 (n + 1)

end A267217

/-! ## A267217.P17260974879747019910

`A001749(n+1)*A008578(n+2)-A001748(n+1)`
-/

namespace A267217.P17260974879747019910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (n + 1) * A008578 (n + 2) - A001748 (n + 1)

end

end A267217.P17260974879747019910

namespace A267217

/-- `A001749(n+1)*A008578(n+2)-A001748(n+1)` -/
def P17260974879747019910.Spec : Prop :=
  ∀ n, P17260974879747019910.a n = A267217 (n + 1)

end A267217

/-!
# A267218: a(n) is the a(n-1)-st a(n-2)-dimensional orthoplex number, starting with the terms 1, 2.

The programs for A267218, there is no canonical definition to state claims against.
-/

/-! ## A267218.P4791592398145715129

`∑[A328533(a(n-1)+a(n-2))]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=2`
-/

namespace A267218.P4791592398145715129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 2] fun n f1 =>
  A328533 (f1 (n - 1) + f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267218.P4791592398145715129

/-!
# A267219: Expansion of exp( Sum_{n >= 1} A002895(n)*x^n/n ).

The programs for A267219, there is no canonical definition to state claims against.
-/

/-! ## A267219.P6291817450617776464

`A008620((n+2)!*∑[∑[1/(n+2)]])+n`
-/

namespace A267219.P6291817450617776464
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 2 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (SequenceMachineLib.roundAway ((Nat.factorial (n + 2) : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))).toNat + (n : ℤ)

end

end A267219.P6291817450617776464

/-!
# A267221: Number of nX2 arrays containing 2 copies of 0..n-1 with no element 1 greater than its west, northeast or southeast neighbor modulo n and the upper left element equal to 0.

The programs for A267221, there is no canonical definition to state claims against.
-/

/-! ## A267221.P13478576004521009316

`A267222(∑[2+n])`
-/

namespace A267221.P13478576004521009316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267222 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A267221.P13478576004521009316

/-!
# A267223: Number of 3Xn arrays containing n copies of 0..3-1 with no element 1 greater than its west, northeast or southeast neighbor modulo 3 and the upper left element equal to 0.

The programs for A267223, there is no canonical definition to state claims against.
-/

/-! ## A267223.P922724844552694187

`A267222(∑[n+2]+4)`
-/

namespace A267223.P922724844552694187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267222 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A267223.P922724844552694187

/-!
# A267224: Number of 4Xn arrays containing n copies of 0..4-1 with no element 1 greater than its west, northeast or southeast neighbor modulo 4 and the upper left element equal to 0.

The programs for A267224, there is no canonical definition to state claims against.
-/

/-! ## A267224.P18195238054875557674

`A267222(A141214(n)+7)`
-/

namespace A267224.P18195238054875557674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267222 (A141214 n + 7).toNat

end

end A267224.P18195238054875557674

/-!
# A267225: Number of length-n 0..n arrays with no following elements greater than or equal to the first repeated value.

The programs for A267225, there is no canonical definition to state claims against.
-/

/-! ## A267225.P11691747189921824885

`A267232((n+1)²+n²)`
-/

namespace A267225.P11691747189921824885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 ((n + 1) ^ 2 + n ^ 2)

end

end A267225.P11691747189921824885

/-! ## A267225.P13162558558256690713

`record[gcd(A114327(n), A267232(n+1))]`
-/

namespace A267225.P13162558558256690713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A267232 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267225.P13162558558256690713

/-!
# A267226: Number of length-n 0..2 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267226, the canonical program `A267226.P18270701815590286394` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267226 has offset 1).

The definition of A267226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267226.P18265894482997752725

`ogf((3-6x+2x^3)/(1-5x+8x^2-4x^3))`
-/

namespace A267226.P18265894482997752725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, 0, 2] [1, -5, 8, -4] n

end

end A267226.P18265894482997752725

namespace A267226

/-- `ogf((3-6x+2x^3)/(1-5x+8x^2-4x^3))` -/
def P18265894482997752725.Spec : Prop :=
  ∀ n, P18265894482997752725.a n = A267226 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P18265894482997752725.correct : P18265894482997752725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267226, Nat.add_sub_cancel, A267226.P18265894482997752725.a, A267226.P18270701815590286394.f1, A267226.P18270701815590286394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, -6, 0, 2] [1, -5, 8, -4] [1] [1, -5, 8, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, -6, 0, 2] [1, -4, 4] [1] [1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267226

/-! ## A267226.P953590305864985531

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=3, a(1)=9, a(2)=21, a(3)=47`
-/

namespace A267226.P953590305864985531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 21, 47] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A267226.P953590305864985531

namespace A267226

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P953590305864985531.Spec : Prop :=
  ∀ n, P953590305864985531.a n = A267226 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P953590305864985531.correct : P953590305864985531.Spec := by
  sequence_tactic Tactics.keepers_merged [A267226] [A267226.P953590305864985531.a, A267226.P18270701815590286394.f1, A267226.P18270701815590286394.a] []

end A267226

/-! ## A267226.P18270701815590286394

`∑[ogf((3-6x+2x^3)/(1-4x+4x^2))]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267226

/-- `∑[ogf((3-6x+2x^3)/(1-4x+4x^2))]` -/
def P18270701815590286394.Spec : Prop :=
  ∀ n, P18270701815590286394.a n = A267226 (n + 1)

theorem P18270701815590286394.correct : P18270701815590286394.Spec := by
  intro n
  simp only [A267226, Nat.add_sub_cancel]

end A267226

/-! ## A267226.P12896425379469992632

`floor((n+9)*2^(n-1))-1`
-/

namespace A267226.P12896425379469992632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 9 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - 1

end

end A267226.P12896425379469992632

namespace A267226

/-- `floor((n+9)*2^(n-1))-1` -/
def P12896425379469992632.Spec : Prop :=
  ∀ n, P12896425379469992632.a n = A267226 (n + 1)

end A267226

/-! ## A267226.P8925140829356546847

`∑[A000079(n)+2*A109975(n)]`
-/

namespace A267226.P8925140829356546847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + 2 * A109975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267226.P8925140829356546847

namespace A267226

/-- `∑[A000079(n)+2*A109975(n)]` -/
def P8925140829356546847.Spec : Prop :=
  ∀ n, P8925140829356546847.a n = A267226 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8925140829356546847.correct : P8925140829356546847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267226] [A267226.P8925140829356546847.f1, A267226.P8925140829356546847.a, A267226.P18270701815590286394.f1, A267226.P18270701815590286394.a] [A000079, A000079.P10855139691139572931.a, A109975, A109975.P7256895854397243308.a]

end A267226

/-! ## A267226.P16163739502356552935

`ceil(A047861(n+1)/2)`
-/

namespace A267226.P16163739502356552935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A047861 (n + 1) : ℚ) / 2⌉

end

end A267226.P16163739502356552935

namespace A267226

/-- `ceil(A047861(n+1)/2)` -/
def P16163739502356552935.Spec : Prop :=
  ∀ n, P16163739502356552935.a n = A267226 (n + 1)

end A267226

/-! ## A267226.P15260639144573703315

`A267232(∑[n+2])`
-/

namespace A267226.P15260639144573703315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A267226.P15260639144573703315

namespace A267226

/-- `A267232(∑[n+2])` -/
def P15260639144573703315.Spec : Prop :=
  ∀ n, P15260639144573703315.a n = A267226 (n + 1)

end A267226

/-!
# A267227: Number of length-n 0..3 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267227, the canonical program `A267227.P10424677277622638478` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267227 has offset 1).

The definition of A267227 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267227.P16683308977579298467

`ogf((4-20x+26x^2-2x^3-6x^4)/(1-9x+29x^2-39x^3+18x^4))`
-/

namespace A267227.P16683308977579298467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -20, 26, -2, -6] [1, -9, 29, -39, 18] n

end

end A267227.P16683308977579298467

namespace A267227

/-- `ogf((4-20x+26x^2-2x^3-6x^4)/(1-9x+29x^2-39x^3+18x^4))` -/
def P16683308977579298467.Spec : Prop :=
  ∀ n, P16683308977579298467.a n = A267227 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16683308977579298467.correct : P16683308977579298467.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267227, Nat.add_sub_cancel, A267227.P16683308977579298467.a, A267227.P10424677277622638478.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267227

/-! ## A267227.P10424677277622638478

`9*a(n-1)-29*a(n-2)+39*a(n-3)-18*a(n-4)` with `a(0)=4, a(1)=16, a(2)=54, a(3)=176, a(4)=564`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267227

/-- `9*a(n-1)-29*a(n-2)+39*a(n-3)-18*a(n-4)` -/
def P10424677277622638478.Spec : Prop :=
  ∀ n, P10424677277622638478.a n = A267227 (n + 1)

theorem P10424677277622638478.correct : P10424677277622638478.Spec := by
  intro n
  simp only [A267227, Nat.add_sub_cancel]

end A267227

/-! ## A267227.P2061412406286442369

`A267232(∑[n+3]+1)`
-/

namespace A267227.P2061412406286442369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A267227.P2061412406286442369

namespace A267227

/-- `A267232(∑[n+3]+1)` -/
def P2061412406286442369.Spec : Prop :=
  ∀ n, P2061412406286442369.a n = A267227 (n + 1)

end A267227

/-!
# A267228: Number of length-n 0..4 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267228, the canonical program `A267228.P10667976067640142788` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267228 has offset 1).

The definition of A267228 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 162 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267228.P10667976067640142788

`ogf((5-45x+135x^2-145x^3+20x^4+24x^5)/(1-14x+75x^2-190x^3+224x^4-96x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267228

/-- `ogf((5-45x+135x^2-145x^3+20x^4+24x^5)/(1-14x+75x^2-190x^3+224x^4-96x^5))` -/
def P10667976067640142788.Spec : Prop :=
  ∀ n, P10667976067640142788.a n = A267228 (n + 1)

theorem P10667976067640142788.correct : P10667976067640142788.Spec := by
  intro n
  simp only [A267228, Nat.add_sub_cancel]

end A267228

/-! ## A267228.P8591997919871747295

`A267232(A027379(n+2))`
-/

namespace A267228.P8591997919871747295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A027379 (n + 2)).toNat

end

end A267228.P8591997919871747295

namespace A267228

/-- `A267232(A027379(n+2))` -/
def P8591997919871747295.Spec : Prop :=
  ∀ n, P8591997919871747295.a n = A267228 (n + 1)

end A267228

/-!
# A267229: Number of length-n 0..5 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267229, there is no canonical definition to state claims against.
-/

/-! ## A267229.P3295585873378692059

`A267232(A046691(n+3))`
-/

namespace A267229.P3295585873378692059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A046691 (n + 3)).toNat

end

end A267229.P3295585873378692059

/-!
# A267230: Number of length-n 0..6 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267230, there is no canonical definition to state claims against.
-/

/-! ## A267230.P16787129167699559870

`A267232(A052905(n+3))`
-/

namespace A267230.P16787129167699559870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A052905 (n + 3)).toNat

end

end A267230.P16787129167699559870

/-!
# A267231: Number of length-n 0..7 arrays with no following elements greater than or equal to the first repeated value.

The programs for A267231, there is no canonical definition to state claims against.
-/

/-! ## A267231.P12910039011615437149

`A267232(A055999(n+4))`
-/

namespace A267231.P12910039011615437149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A055999 (n + 4)).toNat

end

end A267231.P12910039011615437149

/-!
# A267233: Number of length-4 0..n arrays with no following elements greater than or equal to the first repeated value.

The programs for A267233, the canonical program `A267233.P1805163709548342581` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267233 has offset 1).

The definition of A267233 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267233.P1805163709548342581

`ogf((6+17x+x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267233

/-- `ogf((6+17x+x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1805163709548342581.Spec : Prop :=
  ∀ n, P1805163709548342581.a n = A267233 (n + 1)

theorem P1805163709548342581.correct : P1805163709548342581.Spec := by
  intro n
  simp only [A267233, Nat.add_sub_cancel]

end A267233

/-! ## A267233.P6423184819992377127

`(n+1)^4+17/6*(n+1)^3+2*(n+1)²+1/6*(n+1)`
-/

namespace A267233.P6423184819992377127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℚ) + (17 : ℚ) / 6 * ((n + 1) ^ 3 : ℚ) + (2 * (n + 1) ^ 2 : ℚ) + (1 : ℚ) / 6 * (n + 1 : ℚ)

end

end A267233.P6423184819992377127

namespace A267233

/-- `(n+1)^4+17/6*(n+1)^3+2*(n+1)²+1/6*(n+1)` -/
def P6423184819992377127.Spec : Prop :=
  ∀ n, P6423184819992377127.a n = (A267233 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6423184819992377127.correct : P6423184819992377127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267233, Nat.add_sub_cancel, A267233.P6423184819992377127.a, A267233.P1805163709548342581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267233

/-!
# A267234: Number of length-5 0..n arrays with no following elements greater than or equal to the first repeated value.

The programs for A267234, the canonical program `A267234.P2830985789986895469` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267234 has offset 1).

The definition of A267234 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267234.P16412327506472822671

`ogf((7+61x+51x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A267234.P16412327506472822671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 61, 51, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A267234.P16412327506472822671

namespace A267234

/-- `ogf((7+61x+51x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P16412327506472822671.Spec : Prop :=
  ∀ n, P16412327506472822671.a n = A267234 (n + 1)

end A267234

/-! ## A267234.P2830985789986895469

`(n+1)^5+37/12*(n+1)^4+5/2*(n+1)^3+5/12*(n+1)²`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267234

/-- `(n+1)^5+37/12*(n+1)^4+5/2*(n+1)^3+5/12*(n+1)²` -/
def P2830985789986895469.Spec : Prop :=
  ∀ n, P2830985789986895469.a n = (A267234 (n + 1) : ℚ)

end A267234

/-! ## A267234.P2557052867280630095

`A267232(A167499(n+3))`
-/

namespace A267234.P2557052867280630095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A167499 (n + 3)).toNat

end

end A267234.P2557052867280630095

namespace A267234

/-- `A267232(A167499(n+3))` -/
def P2557052867280630095.Spec : Prop :=
  ∀ n, P2557052867280630095.a n = A267234 (n + 1)

end A267234

/-!
# A267235: Number of length-6 0..n arrays with no following elements greater than or equal to the first repeated value.

The programs for A267235, the canonical program `A267235.P14074192395594473466` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267235 has offset 1).

The definition of A267235 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267235.P14074192395594473466

`ogf((8+167x+397x^2+147x^3+x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267235

/-- `ogf((8+167x+397x^2+147x^3+x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14074192395594473466.Spec : Prop :=
  ∀ n, P14074192395594473466.a n = A267235 (n + 1)

theorem P14074192395594473466.correct : P14074192395594473466.Spec := by
  intro n
  simp only [A267235, Nat.add_sub_cancel]

end A267235

/-! ## A267235.P6770901703693305450

`(n+1)^6+197/60*(n+1)^5+3*(n+1)^4+3/4*(n+1)^3-1/30*(n+1)`
-/

namespace A267235.P6770901703693305450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 6 : ℚ) + (197 : ℚ) / 60 * ((n + 1) ^ 5 : ℚ) + (3 * (n + 1) ^ 4 : ℚ) + (3 : ℚ) / 4 * ((n + 1) ^ 3 : ℚ) - (1 : ℚ) / 30 * (n + 1 : ℚ)

end

end A267235.P6770901703693305450

namespace A267235

/-- `(n+1)^6+197/60*(n+1)^5+3*(n+1)^4+3/4*(n+1)^3-1/30*(n+1)` -/
def P6770901703693305450.Spec : Prop :=
  ∀ n, P6770901703693305450.a n = (A267235 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6770901703693305450.correct : P6770901703693305450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267235, Nat.add_sub_cancel, A267235.P6770901703693305450.a, A267235.P14074192395594473466.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267235

/-! ## A267235.P7714530274901060261

`A267232(A167499(n+4)+1)`
-/

namespace A267235.P7714530274901060261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A167499 (n + 4) + 1).toNat

end

end A267235.P7714530274901060261

namespace A267235

/-- `A267232(A167499(n+4)+1)` -/
def P7714530274901060261.Spec : Prop :=
  ∀ n, P7714530274901060261.a n = A267235 (n + 1)

end A267235

/-!
# A267236: Number of length-7 0..n arrays with no following elements greater than or equal to the first repeated value.

The programs for A267236, there is no canonical definition to state claims against.
-/

/-! ## A267236.P1690556774968373405

`A267232(A167487(n+5))`
-/

namespace A267236.P1690556774968373405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267232 (A167487 (n + 5)).toNat

end

end A267236.P1690556774968373405

/-!
# A267238: Sum of the triangular numbers whose indices are the digits of n.

The programs for A267238, there is no canonical definition to state claims against.
-/

/-! ## A267238.P2901550188802521109

`∑{digits}[1+n, C(#+1, 2)]`
-/

namespace A267238.P2901550188802521109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose (x + 1) 2).sum

end

end A267238.P2901550188802521109

/-! ## A267238.P5228028341691273548

`∑{digits}[1+n, #²+#]/2`
-/

namespace A267238.P5228028341691273548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ 2 + x).sum : ℕ) : ℚ) / 2

end

end A267238.P5228028341691273548

/-! ## A267238.P564032854014452459

`floor(cosh(log(∑{digits}[n+1, #²+#])))`
-/

namespace A267238.P564032854014452459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ 2 + x).sum : ℕ) : ℝ))⌋

end

end A267238.P564032854014452459

/-! ## A267238.P12360873410654750835

`round(cosh(log(∑{digits}[n+1, #²+#])))`
-/

namespace A267238.P12360873410654750835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ 2 + x).sum : ℕ) : ℝ)))

end

end A267238.P12360873410654750835

/-! ## A267238.P11150155842787131070

`A077253(n+1)/2`
-/

namespace A267238.P11150155842787131070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077253 (n + 1) : ℚ) / 2

end

end A267238.P11150155842787131070

/-! ## A267238.P11550474168640159169

`∑{digits}[n+1, A000217(#)]`
-/

namespace A267238.P11550474168640159169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A000217 x).sum

end

end A267238.P11550474168640159169

/-! ## A267238.P6657035154871940388

`∑{digits}[n+1, A037123(#)]`
-/

namespace A267238.P6657035154871940388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A037123 x).sum

end

end A267238.P6657035154871940388

/-! ## A267238.P2708603539614247046

`∑{digits}[n+1, A054632(#)]`
-/

namespace A267238.P2708603539614247046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A054632 x).sum

end

end A267238.P2708603539614247046

/-! ## A267238.P7843467878648893548

`∑{digits}[n+1, A105335(#)]`
-/

namespace A267238.P7843467878648893548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A105335 x).sum

end

end A267238.P7843467878648893548

/-! ## A267238.P18282542699339683091

`∑{digits}[n+1, A105336(#)]`
-/

namespace A267238.P18282542699339683091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A105336 x).sum

end

end A267238.P18282542699339683091

/-!
# A267239: Number of n X n binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267239, there is no canonical definition to state claims against.
-/

/-! ## A267239.P6536994079155228144

`A267245(∑[4*n]+1)`
-/

namespace A267239.P6536994079155228144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A267239.P6536994079155228144

/-! ## A267239.P8085185742295796916

`record[A003982(n)*A267245(n+1)]`
-/

namespace A267239.P8085185742295796916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A267245 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267239.P8085185742295796916

/-! ## A267239.P12920859894419207755

`record[gcd(A008482(n), A267245(n+1))]`
-/

namespace A267239.P12920859894419207755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A267245 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267239.P12920859894419207755

/-!
# A267240: Number of n X 3 binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267240, the canonical program `A267240.P1375652647872660884` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267240 has offset 1).

The definition of A267240 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267240.P1375652647872660884

`ogf((4-27x+68x^2-76x^3+42x^4-9x^5)/(1-10x+39x^2-76x^3+79x^4-42x^5+9x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267240

/-- `ogf((4-27x+68x^2-76x^3+42x^4-9x^5)/(1-10x+39x^2-76x^3+79x^4-42x^5+9x^6))` -/
def P1375652647872660884.Spec : Prop :=
  ∀ n, P1375652647872660884.a n = A267240 (n + 1)

theorem P1375652647872660884.correct : P1375652647872660884.Spec := by
  intro n
  simp only [A267240, Nat.add_sub_cancel]

end A267240

/-! ## A267240.P11004727041925792257

`(24+(31+3^(2+n+1))*(n+1)+12*(n+1)²+2*(n+1)^3)/24`
-/

namespace A267240.P11004727041925792257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (24 + (31 + 3 ^ (2 + (n + 1))) * (n + 1) + 12 * (n + 1) ^ 2 + 2 * (n + 1) ^ 3 : ℚ) / 24

end

end A267240.P11004727041925792257

namespace A267240

/-- `(24+(31+3^(2+n+1))*(n+1)+12*(n+1)²+2*(n+1)^3)/24` -/
def P11004727041925792257.Spec : Prop :=
  ∀ n, P11004727041925792257.a n = (A267240 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11004727041925792257.correct : P11004727041925792257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267240, Nat.add_sub_cancel, A267240.P11004727041925792257.a, A267240.P1375652647872660884.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267240

/-! ## A267240.P8201332513322626009

`A267245(∑[n+3]+1)`
-/

namespace A267240.P8201332513322626009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A267240.P8201332513322626009

namespace A267240

/-- `A267245(∑[n+3]+1)` -/
def P8201332513322626009.Spec : Prop :=
  ∀ n, P8201332513322626009.a n = A267240 (n + 1)

end A267240

/-!
# A267241: Number of nX4 binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267241, there is no canonical definition to state claims against.
-/

/-! ## A267241.P13299160270961744240

`A267245(A141214(n+1))`
-/

namespace A267241.P13299160270961744240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (A141214 (n + 1)).toNat

end

end A267241.P13299160270961744240

/-!
# A267242: Number of nX5 binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267242, there is no canonical definition to state claims against.
-/

/-! ## A267242.P948900167780097509

`A267245(Δ[A264443(n)])`
-/

namespace A267242.P948900167780097509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (f1 (n + 1) - f1 n).toNat

end

end A267242.P948900167780097509

/-!
# A267243: Number of n X 6 binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267243, there is no canonical definition to state claims against.
-/

/-! ## A267243.P8951976324589863153

`A267245(A052905(n+3))`
-/

namespace A267243.P8951976324589863153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (A052905 (n + 3)).toNat

end

end A267243.P8951976324589863153

/-! ## A267243.P14184770065511135971

`record[A267245(A155212(n)+3)]`
-/

namespace A267243.P14184770065511135971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (A155212 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267243.P14184770065511135971

/-!
# A267244: Number of n X 7 binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267244, there is no canonical definition to state claims against.
-/

/-! ## A267244.P6713944592660589495

`A267245(∑[n+7]+15)`
-/

namespace A267244.P6713944592660589495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A267244.P6713944592660589495

/-!
# A267245: T(n,k)=Number of nXk binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267245, there is no canonical definition to state claims against.
-/

/-! ## A267245.P3311530076446235690

`A136610(A219207(n))+A003506(n+1)`
-/

namespace A267245.P3311530076446235690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136610 (A219207 n).toNat + A003506 (n + 1)

end

end A267245.P3311530076446235690

/-! ## A267245.P16689797212564228383

`A119485(A322266(n+1))+A014430(n)`
-/

namespace A267245.P16689797212564228383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119485 (A322266 (n + 1)).toNat + A014430 n

end

end A267245.P16689797212564228383

/-! ## A267245.P13615271041234420343

`A185651(n)+A119485(A200763(n+1))`
-/

namespace A267245.P13615271041234420343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 n + A119485 (A200763 (n + 1)).toNat

end

end A267245.P13615271041234420343

/-! ## A267245.P1252808988955429948

`A248944(n+1)+A133010(A133041(n))`
-/

namespace A267245.P1252808988955429948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (n + 1) + A133010 (A133041 n).toNat

end

end A267245.P1252808988955429948

/-!
# A267246: Binary representation of the n-th iteration of the "Rule 165" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267246, there is no canonical definition to state claims against.
-/

/-! ## A267246.P8188184635257239725

`A000042(2*n+1)%A006943(A004277(n))`
-/

namespace A267246.P8188184635257239725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (2 * n + 1)) (A006943 (A004277 n).toNat)

end

end A267246.P8188184635257239725

/-! ## A267246.P6729380370711360029

`A007088(A267247(n))`
-/

namespace A267246.P6729380370711360029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267247 n).toNat

end

end A267246.P6729380370711360029

/-!
# A267247: Decimal representation of the n-th iteration of the "Rule 165" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267247, the canonical program `A267247.P4603199812040826951` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267247 has offset 0).

The definition of A267247 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267247.P10739253707162949815

`or(2^n, A219843(2*n))`
-/

namespace A267247.P10739253707162949815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n : ℤ) (A219843 (2 * n))

end

end A267247.P10739253707162949815

namespace A267247

/-- `or(2^n, A219843(2*n))` -/
def P10739253707162949815.Spec : Prop :=
  ∀ n, P10739253707162949815.a n = A267247 n

end A267247

/-! ## A267247.P4603199812040826951

`A000007(n)+record[A219843(n)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A267247

/-- `A000007(n)+record[A219843(n)]` -/
def P4603199812040826951.Spec : Prop :=
  ∀ n, P4603199812040826951.a n = A267247 n

theorem P4603199812040826951.correct : P4603199812040826951.Spec := by
  intro n
  simp only [A267247]

end A267247

/-! ## A267247.P7998215878426482024

`or(record[A219843(n)], A000079(n))`
-/

namespace A267247.P7998215878426482024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A000079 n)

end

end A267247.P7998215878426482024

namespace A267247

/-- `or(record[A219843(n)], A000079(n))` -/
def P7998215878426482024.Spec : Prop :=
  ∀ n, P7998215878426482024.a n = A267247 n

end A267247

/-! ## A267247.P5274951388754896130

`record[or(A016116(n), A219843(n))]`
-/

namespace A267247.P5274951388754896130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016116 n) (A219843 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267247.P5274951388754896130

namespace A267247

/-- `record[or(A016116(n), A219843(n))]` -/
def P5274951388754896130.Spec : Prop :=
  ∀ n, P5274951388754896130.a n = A267247 n

end A267247

/-! ## A267247.P13076857857456952841

`A219843(2*n)+A000007(n)`
-/

namespace A267247.P13076857857456952841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 (2 * n) + A000007 n

end

end A267247.P13076857857456952841

namespace A267247

/-- `A219843(2*n)+A000007(n)` -/
def P13076857857456952841.Spec : Prop :=
  ∀ n, P13076857857456952841.a n = A267247 n

end A267247

/-! ## A267247.P12529202473929732755

`record[A219843(n)+A209229(n+1)]`
-/

namespace A267247.P12529202473929732755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 n + A209229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267247.P12529202473929732755

namespace A267247

/-- `record[A219843(n)+A209229(n+1)]` -/
def P12529202473929732755.Spec : Prop :=
  ∀ n, P12529202473929732755.a n = A267247 n

end A267247

/-! ## A267247.P2388221086964067151

`A219843(2*n)+1-A057427(n)`
-/

namespace A267247.P2388221086964067151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 (2 * n) + (1 - A057427 n)

end

end A267247.P2388221086964067151

namespace A267247

/-- `A219843(2*n)+1-A057427(n)` -/
def P2388221086964067151.Spec : Prop :=
  ∀ n, P2388221086964067151.a n = A267247 n

end A267247

/-! ## A267247.P9528369550792333473

`A219843(2*n)+A209229(n²+2)`
-/

namespace A267247.P9528369550792333473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 (2 * n) + A209229 (n ^ 2 + 2)

end

end A267247.P9528369550792333473

namespace A267247

/-- `A219843(2*n)+A209229(n²+2)` -/
def P9528369550792333473.Spec : Prop :=
  ∀ n, P9528369550792333473.a n = A267247 n

end A267247

/-! ## A267247.P1643115587530908037

`record[A219843(n)+val(A000040(n+1), 2)]`
-/

namespace A267247.P1643115587530908037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 n + (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267247.P1643115587530908037

namespace A267247

/-- `record[A219843(n)+val(A000040(n+1), 2)]` -/
def P1643115587530908037.Spec : Prop :=
  ∀ n, P1643115587530908037.a n = A267247 n

end A267247

/-! ## A267247.P8633833840453654803

`record[A266298(2*n+1)+A219843(n+1)]`
-/

namespace A267247.P8633833840453654803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266298 (2 * n + 1) + A219843 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267247.P8633833840453654803

namespace A267247

/-- `record[A266298(2*n+1)+A219843(n+1)]` -/
def P8633833840453654803.Spec : Prop :=
  ∀ n, P8633833840453654803.a n = A267247 n

end A267247

/-! ## A267247.P2404691442270865945

`A219843(2*n)+val(A000040(2*n+1), 2)`
-/

namespace A267247.P2404691442270865945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219843 (2 * n) + (SequenceMachineLib.valuation (A000040 (2 * n + 1)).toNat 2 : ℤ)

end

end A267247.P2404691442270865945

namespace A267247

/-- `A219843(2*n)+val(A000040(2*n+1), 2)` -/
def P2404691442270865945.Spec : Prop :=
  ∀ n, P2404691442270865945.a n = A267247 n

end A267247

/-! ## A267247.P10998486200447582345

`A095121(2*n)+1-A001317(2*n)`
-/

namespace A267247.P10998486200447582345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 (2 * n) + (1 - A001317 (2 * n))

end

end A267247.P10998486200447582345

namespace A267247

/-- `A095121(2*n)+1-A001317(2*n)` -/
def P10998486200447582345.Spec : Prop :=
  ∀ n, P10998486200447582345.a n = A267247 n

end A267247

/-! ## A267247.P3914170930207681022

`A052955(A008574(n))-A001317(2*n)`
-/

namespace A267247.P3914170930207681022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A008574 n).toNat - A001317 (2 * n)

end

end A267247.P3914170930207681022

namespace A267247

/-- `A052955(A008574(n))-A001317(2*n)` -/
def P3914170930207681022.Spec : Prop :=
  ∀ n, P3914170930207681022.a n = A267247 n

end A267247

/-! ## A267247.P16888657299673514231

`A290682(A004277(n))-A001317(2*n)`
-/

namespace A267247.P16888657299673514231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290682 (A004277 n).toNat - A001317 (2 * n)

end

end A267247.P16888657299673514231

namespace A267247

/-- `A290682(A004277(n))-A001317(2*n)` -/
def P16888657299673514231.Spec : Prop :=
  ∀ n, P16888657299673514231.a n = A267247 n

end A267247

/-!
# A267248: Number of 5Xn binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267248, there is no canonical definition to state claims against.
-/

/-! ## A267248.P3947076848682209722

`A267245(A155212(n)+13)`
-/

namespace A267248.P3947076848682209722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (A155212 n + 13).toNat

end

end A267248.P3947076848682209722

/-!
# A267249: Number of 6Xn binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267249, there is no canonical definition to state claims against.
-/

/-! ## A267249.P17126599182311354649

`A267245(A166136(n+4))`
-/

namespace A267249.P17126599182311354649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (A166136 (n + 4)).toNat

end

end A267249.P17126599182311354649

/-!
# A267250: Number of 7Xn binary arrays with row sums nondecreasing and columns lexicographically nondecreasing.

The programs for A267250, there is no canonical definition to state claims against.
-/

/-! ## A267250.P16847475187426812418

`A267245(eq[11, A066657(n)])`
-/

namespace A267250.P16847475187426812418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267245 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A267250.P16847475187426812418

/-!
# A267253: Triangle read by rows giving successive states of cellular automaton generated by "Rule 111" initiated with a single ON (black) cell.

The programs for A267253, there is no canonical definition to state claims against.
-/

/-! ## A267253.P700698403142472150

`A267358(A020703(n+1)-1)`
-/

namespace A267253.P700698403142472150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267358 (A020703 (n + 1) - 1).toNat

end

end A267253.P700698403142472150

/-! ## A267253.P4757118124132708254

`A267358(A020703(2+n))`
-/

namespace A267253.P4757118124132708254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267358 (A020703 (2 + n)).toNat

end

end A267253.P4757118124132708254

/-! ## A267253.P7720272025298632424

`A326476(A326476(2*n+1)%A061395(n+2))`
-/

namespace A267253.P7720272025298632424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326476 (Int.tmod (A326476 (2 * n + 1)) (A061395 (n + 2))).toNat

end

end A267253.P7720272025298632424

/-! ## A267253.P17003819007659510943

`A384667(A112868(2*n+3)+10)`
-/

namespace A267253.P17003819007659510943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384667 (A112868 (2 * n + 3) + 10).toNat

end

end A267253.P17003819007659510943

/-!
# A267254: Binary representation of the n-th iteration of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267254, there is no canonical definition to state claims against.
-/

/-! ## A267254.P7504069935419953452

`A007088(A267255(n))`
-/

namespace A267254.P7504069935419953452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267255 n).toNat

end

end A267254.P7504069935419953452

/-!
# A267256: Middle column of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267256, the canonical program `A267256.P9877151410725144434` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267256 has offset 0).

The definition of A267256 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267256.P9877151410725144434

`(C(6, n)+n)%2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267256

/-- `(C(6, n)+n)%2` -/
def P9877151410725144434.Spec : Prop :=
  ∀ n, (P9877151410725144434.a n : ℤ) = A267256 n

theorem P9877151410725144434.correct : P9877151410725144434.Spec := by
  intro n
  simp only [A267256]

end A267256

/-!
# A267257: Binary representation of the middle column of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267257, the canonical program `A267257.P4515086165542725921` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267257 has offset 0).

The definition of A267257 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, A267258, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A267257.P4515086165542725921

`A007088(A267258(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267257

/-- `A007088(A267258(n))` -/
def P4515086165542725921.Spec : Prop :=
  ∀ n, P4515086165542725921.a n = A267257 n

theorem P4515086165542725921.correct : P4515086165542725921.Spec := by
  intro n
  simp only [A267257]

end A267257

/-! ## A267257.P9868224187544897015

`ogf((1+x-x^8)/(1-10x-x^2+10x^3))`
-/

namespace A267257.P9868224187544897015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, 0, 0, 0, 0, -1] [1, -10, -1, 10] n

end

end A267257.P9868224187544897015

namespace A267257

/-- `ogf((1+x-x^8)/(1-10x-x^2+10x^3))` -/
def P9868224187544897015.Spec : Prop :=
  ∀ n, P9868224187544897015.a n = A267257 n

end A267257

/-! ## A267257.P17262568144060133799

`A267155(n+2)+10*a(n-1)` with `a(0)=1`
-/

namespace A267257.P17262568144060133799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A267155 (n + 2) + 10 * a (n - 1)

end

end A267257.P17262568144060133799

namespace A267257

/-- `A267155(n+2)+10*a(n-1)` -/
def P17262568144060133799.Spec : Prop :=
  ∀ n, P17262568144060133799.a n = A267257 n

end A267257

/-! ## A267257.P1249985962877663778

`or(10*a(n-1), A228594(A188216(n)))` with `a(0)=1`
-/

namespace A267257.P1249985962877663778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (10 * a (n - 1)) (A228594 (A188216 n).toNat)

end

end A267257.P1249985962877663778

namespace A267257

/-- `or(10*a(n-1), A228594(A188216(n)))` -/
def P1249985962877663778.Spec : Prop :=
  ∀ n, P1249985962877663778.a n = A267257 n

end A267257

/-!
# A267258: Decimal representation of the middle column of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267258, the canonical program `A267258.P5534093032175889116` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267258 has offset 0).

The definition of A267258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267258.P12289288529969361695

`ogf((1+x-x^8)/(1-2x-x^2+2x^3))`
-/

namespace A267258.P12289288529969361695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, 0, 0, 0, 0, -1] [1, -2, -1, 2] n

end

end A267258.P12289288529969361695

namespace A267258

/-- `ogf((1+x-x^8)/(1-2x-x^2+2x^3))` -/
def P12289288529969361695.Spec : Prop :=
  ∀ n, P12289288529969361695.a n = A267258 n

end A267258

/-! ## A267258.P17592121719703540061

`and(1, C(6, n)+n)+2*a(n-1)` with `a(0)=1`
-/

namespace A267258.P17592121719703540061
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 (Nat.choose 6 n + n) + 2 * a (n - 1)

end

end A267258.P17592121719703540061

namespace A267258

/-- `and(1, C(6, n)+n)+2*a(n-1)` -/
def P17592121719703540061.Spec : Prop :=
  ∀ n, (P17592121719703540061.a n : ℤ) = A267258 n

end A267258

/-! ## A267258.P5534093032175889116

`xor(2*a(n-1), A267256(n))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267258

/-- `xor(2*a(n-1), A267256(n))` -/
def P5534093032175889116.Spec : Prop :=
  ∀ n, P5534093032175889116.a n = A267258 n

theorem P5534093032175889116.correct : P5534093032175889116.Spec := by
  intro n
  simp only [A267258]

end A267258

/-! ## A267258.P8747782298764032590

`or(2*a(n-1), A267155(n+2))` with `a(0)=1`
-/

namespace A267258.P8747782298764032590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A267155 (n + 2))

end

end A267258.P8747782298764032590

namespace A267258

/-- `or(2*a(n-1), A267155(n+2))` -/
def P8747782298764032590.Spec : Prop :=
  ∀ n, P8747782298764032590.a n = A267258 n

end A267258

/-! ## A267258.P6204988317042592206

`xor(2*a(n-1), A059841(A084461(n+1)))` with `a(0)=1`
-/

namespace A267258.P6204988317042592206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (2 * a (n - 1)) (A059841 (A084461 (n + 1)).toNat)

end

end A267258.P6204988317042592206

namespace A267258

/-- `xor(2*a(n-1), A059841(A084461(n+1)))` -/
def P6204988317042592206.Spec : Prop :=
  ∀ n, P6204988317042592206.a n = A267258 n

end A267258

/-! ## A267258.P12077626834764091071

`A267157(n+2)-A007283(n)`
-/

namespace A267258.P12077626834764091071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267157 (n + 2) - A007283 n

end

end A267258.P12077626834764091071

namespace A267258

/-- `A267157(n+2)-A007283(n)` -/
def P12077626834764091071.Spec : Prop :=
  ∀ n, P12077626834764091071.a n = A267258 n

end A267258

/-! ## A267258.P6451084076621630302

`or(2*a(n-1), A050873(A056000(n)))` with `a(0)=1`
-/

namespace A267258.P6451084076621630302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A050873 (A056000 n).toNat)

end

end A267258.P6451084076621630302

namespace A267258

/-- `or(2*a(n-1), A050873(A056000(n)))` -/
def P6451084076621630302.Spec : Prop :=
  ∀ n, P6451084076621630302.a n = A267258 n

end A267258

/-!
# A267259: Number of ON (black) cells in the n-th iteration of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267259, the canonical program `A267259.P16464707296081217590` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267259 has offset 0).

The definition of A267259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267259.P15507634128021866344

`ogf((1+2x+x^2+x^3-x^5-x^6+2x^7-x^8)/(1-2x^2+x^4))`
-/

namespace A267259.P15507634128021866344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 1, 0, -1, -1, 2, -1] [1, 0, -2, 0, 1] n

end

end A267259.P15507634128021866344

namespace A267259

/-- `ogf((1+2x+x^2+x^3-x^5-x^6+2x^7-x^8)/(1-2x^2+x^4))` -/
def P15507634128021866344.Spec : Prop :=
  ∀ n, P15507634128021866344.a n = A267259 n

end A267259

/-! ## A267259.P16464707296081217590

`Δ[n²]-A267261(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267259

/-- `Δ[n²]-A267261(n)` -/
def P16464707296081217590.Spec : Prop :=
  ∀ n, P16464707296081217590.a n = A267259 n

theorem P16464707296081217590.correct : P16464707296081217590.Spec := by
  intro n
  simp only [A267259]

end A267259

/-! ## A267259.P5094192752194377566

`A266792(n)+char[2*(n+1)]`
-/

namespace A267259.P5094192752194377566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266792 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A267259.P5094192752194377566

namespace A267259

/-- `A266792(n)+char[2*(n+1)]` -/
def P5094192752194377566.Spec : Prop :=
  ∀ n, P5094192752194377566.a n = A267259 n

end A267259

/-! ## A267259.P5206966188826579984

`A005843(n)+1-A267261(n)`
-/

namespace A267259.P5206966188826579984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267261 n)

end

end A267259.P5206966188826579984

namespace A267259

/-- `A005843(n)+1-A267261(n)` -/
def P5206966188826579984.Spec : Prop :=
  ∀ n, P5206966188826579984.a n = A267259 n

/-- Found by the tactic `unfold_references`. -/
theorem P5206966188826579984.correct : P5206966188826579984.Spec := by
  intro n
  simp only [A267259, Nat.add_sub_cancel, A267259.P5206966188826579984.a, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A005843, A005843.P3167286115683555970.a, A267261, A267261.P3387360367513525929.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267259

/-! ## A267259.P607517282176053386

`A040001(n)+A266792(n)-1`
-/

namespace A267259.P607517282176053386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n + (A266792 n - 1)

end

end A267259.P607517282176053386

namespace A267259

/-- `A040001(n)+A266792(n)-1` -/
def P607517282176053386.Spec : Prop :=
  ∀ n, P607517282176053386.a n = A267259 n

end A267259

/-! ## A267259.P9132035486864437665

`A000027(n+1)+n-A267261(n)`
-/

namespace A267259.P9132035486864437665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A267261 n)

end

end A267259.P9132035486864437665

namespace A267259

/-- `A000027(n+1)+n-A267261(n)` -/
def P9132035486864437665.Spec : Prop :=
  ∀ n, P9132035486864437665.a n = A267259 n

/-- Found by the tactic `unfold_references`. -/
theorem P9132035486864437665.correct : P9132035486864437665.Spec := by
  intro n
  simp only [A267259, Nat.add_sub_cancel, A267259.P9132035486864437665.a, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A000027, A000027.P10331202704469894836.a, A267261, A267261.P3387360367513525929.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267259

/-! ## A267259.P2936682306589498944

`(n-A267261(n))%A007310(n+1)+n+1`
-/

namespace A267259.P2936682306589498944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - A267261 n) (A007310 (n + 1)) + (n + 1 : ℤ)

end

end A267259.P2936682306589498944

namespace A267259

/-- `(n-A267261(n))%A007310(n+1)+n+1` -/
def P2936682306589498944.Spec : Prop :=
  ∀ n, P2936682306589498944.a n = A267259 n

end A267259

/-! ## A267259.P9067358725477755921

`A000290(n+1)-(A267261(n)+A000290(n))`
-/

namespace A267259.P9067358725477755921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A267261 n + A000290 n)

end

end A267259.P9067358725477755921

namespace A267259

/-- `A000290(n+1)-(A267261(n)+A000290(n))` -/
def P9067358725477755921.Spec : Prop :=
  ∀ n, P9067358725477755921.a n = A267259 n

/-- Found by the tactic `unfold_references`. -/
theorem P9067358725477755921.correct : P9067358725477755921.Spec := by
  intro n
  simp only [A267259, Nat.add_sub_cancel, A267259.P9067358725477755921.a, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A000290, A000290.P12206242496348924484.a, A267261, A267261.P3387360367513525929.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267259

/-! ## A267259.P13365927241948741115

`A269359(A269359(n+1))+n-A267261(n)`
-/

namespace A267259.P13365927241948741115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269359 (A269359 (n + 1)).toNat + ((n : ℤ) - A267261 n)

end

end A267259.P13365927241948741115

namespace A267259

/-- `A269359(A269359(n+1))+n-A267261(n)` -/
def P13365927241948741115.Spec : Prop :=
  ∀ n, P13365927241948741115.a n = A267259 n

end A267259

/-!
# A267260: Total number of ON (black) cells after n iterations of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267260, the canonical program `A267260.P512708379631503558` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267260 has offset 0).

The definition of A267260 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267260.P512708379631503558

`ogf((1+2x+x^2+x^3-x^5-x^6+2x^7-x^8)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267260

/-- `ogf((1+2x+x^2+x^3-x^5-x^6+2x^7-x^8)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P512708379631503558.Spec : Prop :=
  ∀ n, P512708379631503558.a n = A267260 n

theorem P512708379631503558.correct : P512708379631503558.Spec := by
  intro n
  simp only [A267260]

end A267260

/-! ## A267260.P16747729809533729682

`∑[A267259(n)]`
-/

namespace A267260.P16747729809533729682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267260.P16747729809533729682

namespace A267260

/-- `∑[A267259(n)]` -/
def P16747729809533729682.Spec : Prop :=
  ∀ n, P16747729809533729682.a n = A267260 n

end A267260

/-! ## A267260.P139057112205898688

`(1+n)²-A267262(n)`
-/

namespace A267260.P139057112205898688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A267262 n

end

end A267260.P139057112205898688

namespace A267260

/-- `(1+n)²-A267262(n)` -/
def P139057112205898688.Spec : Prop :=
  ∀ n, P139057112205898688.a n = A267260 n

/-- Found by the tactic `common_recurrence`. -/
theorem P139057112205898688.correct : P139057112205898688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267260, Nat.add_sub_cancel, A267260.P139057112205898688.a, A267260.P512708379631503558.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 2, 1, 1, 0, -1, -1, 2, -1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267260

/-! ## A267260.P9100618386458232181

`∑[Δ[n²]-A267261(n)]`
-/

namespace A267260.P9100618386458232181
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267260.P9100618386458232181

namespace A267260

/-- `∑[Δ[n²]-A267261(n)]` -/
def P9100618386458232181.Spec : Prop :=
  ∀ n, P9100618386458232181.a n = A267260 n

end A267260

/-! ## A267260.P14143711841395818008

`∑[A266792(n)]+floor(n/2)`
-/

namespace A267260.P14143711841395818008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊(n : ℚ) / 2⌋

end

end A267260.P14143711841395818008

namespace A267260

/-- `∑[A266792(n)]+floor(n/2)` -/
def P14143711841395818008.Spec : Prop :=
  ∀ n, P14143711841395818008.a n = A267260 n

end A267260

/-! ## A267260.P502922429999453417

`A266793(n)+A004526(n)`
-/

namespace A267260.P502922429999453417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266793 n + A004526 n

end

end A267260.P502922429999453417

namespace A267260

/-- `A266793(n)+A004526(n)` -/
def P502922429999453417.Spec : Prop :=
  ∀ n, P502922429999453417.a n = A267260 n

end A267260

/-! ## A267260.P10088510092528536850

`A213398(n)-A266795(n)`
-/

namespace A267260.P10088510092528536850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213398 n - A266795 n

end

end A267260.P10088510092528536850

namespace A267260

/-- `A213398(n)-A266795(n)` -/
def P10088510092528536850.Spec : Prop :=
  ∀ n, P10088510092528536850.a n = A267260 n

end A267260

/-! ## A267260.P5540513220814645098

`A183302(A266793(n))`
-/

namespace A267260.P5540513220814645098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183302 (A266793 n).toNat

end

end A267260.P5540513220814645098

namespace A267260

/-- `A183302(A266793(n))` -/
def P5540513220814645098.Spec : Prop :=
  ∀ n, P5540513220814645098.a n = A267260 n

end A267260

/-! ## A267260.P644223868754805562

`∑[∑{digits}[A267254(n), #]]`
-/

namespace A267260.P644223868754805562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267254 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267260.P644223868754805562

namespace A267260

/-- `∑[∑{digits}[A267254(n), #]]` -/
def P644223868754805562.Spec : Prop :=
  ∀ n, (P644223868754805562.a n : ℤ) = A267260 n

end A267260

/-!
# A267261: Number of OFF (white) cells in the n-th iteration of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267261, the canonical program `A267261.P3387360367513525929` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267261 has offset 0).

The definition of A267261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267261.P17005330636493453855

`ogf((x+2x^2+x^5+x^6-2x^7+x^8)/(1-2x^2+x^4))`
-/

namespace A267261.P17005330636493453855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 0, 0, 1, 1, -2, 1] [1, 0, -2, 0, 1] n

end

end A267261.P17005330636493453855

namespace A267261

/-- `ogf((x+2x^2+x^5+x^6-2x^7+x^8)/(1-2x^2+x^4))` -/
def P17005330636493453855.Spec : Prop :=
  ∀ n, P17005330636493453855.a n = A267261 n

end A267261

/-! ## A267261.P12344476548815023948

`Δ[n²]-A267259(n)`
-/

namespace A267261.P12344476548815023948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267259 n

end

end A267261.P12344476548815023948

namespace A267261

/-- `Δ[n²]-A267259(n)` -/
def P12344476548815023948.Spec : Prop :=
  ∀ n, P12344476548815023948.a n = A267261 n

/-- Found by the tactic `unfold_references`. -/
theorem P12344476548815023948.correct : P12344476548815023948.Spec := by
  intro n
  simp only [A267261, Nat.add_sub_cancel, A267261.P12344476548815023948.f1, A267261.P12344476548815023948.a, A267261.P3387360367513525929.a, A267259, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267261

/-! ## A267261.P546418762050893365

`A266794(n)-char[2*(n+1)]`
-/

namespace A267261.P546418762050893365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266794 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A267261.P546418762050893365

namespace A267261

/-- `A266794(n)-char[2*(n+1)]` -/
def P546418762050893365.Spec : Prop :=
  ∀ n, P546418762050893365.a n = A267261 n

end A267261

/-! ## A267261.P16079417222960996106

`n+1-A267259(n%(n+1))+n`
-/

namespace A267261.P16079417222960996106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A267259 (n % (n + 1)) + (n : ℤ)

end

end A267261.P16079417222960996106

namespace A267261

/-- `n+1-A267259(n%(n+1))+n` -/
def P16079417222960996106.Spec : Prop :=
  ∀ n, P16079417222960996106.a n = A267261 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16079417222960996106.correct : P16079417222960996106.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A267261] [A267261.P16079417222960996106.a, A267261.P3387360367513525929.a] [A267259, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A267262, A267262.P8589735387793530781.a]

end A267261

/-! ## A267261.P1106704463952338330

`A005843(n)+1-A267259(n)`
-/

namespace A267261.P1106704463952338330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267259 n)

end

end A267261.P1106704463952338330

namespace A267261

/-- `A005843(n)+1-A267259(n)` -/
def P1106704463952338330.Spec : Prop :=
  ∀ n, P1106704463952338330.a n = A267261 n

/-- Found by the tactic `unfold_references`. -/
theorem P1106704463952338330.correct : P1106704463952338330.Spec := by
  intro n
  simp only [A267261, Nat.add_sub_cancel, A267261.P1106704463952338330.a, A267261.P3387360367513525929.a, A005843, A005843.P3167286115683555970.a, A267259, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267261

/-! ## A267261.P15514652145527354358

`A000027(n+1)+n-A267259(n)`
-/

namespace A267261.P15514652145527354358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A267259 n)

end

end A267261.P15514652145527354358

namespace A267261

/-- `A000027(n+1)+n-A267259(n)` -/
def P15514652145527354358.Spec : Prop :=
  ∀ n, P15514652145527354358.a n = A267261 n

/-- Found by the tactic `unfold_references`. -/
theorem P15514652145527354358.correct : P15514652145527354358.Spec := by
  intro n
  simp only [A267261, Nat.add_sub_cancel, A267261.P15514652145527354358.a, A267261.P3387360367513525929.a, A000027, A000027.P10331202704469894836.a, A267259, A267259.P16464707296081217590.f1, A267259.P16464707296081217590.a, A267262, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A267261

/-! ## A267261.P3387360367513525929

`A267262(n)-A267262((2*n)%(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267261

/-- `A267262(n)-A267262((2*n)%(n+1))` -/
def P3387360367513525929.Spec : Prop :=
  ∀ n, P3387360367513525929.a n = A267261 n

theorem P3387360367513525929.correct : P3387360367513525929.Spec := by
  intro n
  simp only [A267261]

end A267261

/-! ## A267261.P5470089672497590541

`A266794(n)+A000035(n)-A257531(A000040(n+1))`
-/

namespace A267261.P5470089672497590541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266794 n + A000035 n - A257531 (A000040 (n + 1)).toNat

end

end A267261.P5470089672497590541

namespace A267261

/-- `A266794(n)+A000035(n)-A257531(A000040(n+1))` -/
def P5470089672497590541.Spec : Prop :=
  ∀ n, P5470089672497590541.a n = A267261 n

end A267261

/-!
# A267262: Total number of OFF (white) cells after n iterations of the "Rule 111" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267262, the canonical program `A267262.P8589735387793530781` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267262 has offset 0).

The definition of A267262 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267262.P6870669316461990056

`ogf((x+2x^2+x^5+x^6-2x^7+x^8)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A267262.P6870669316461990056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 0, 0, 1, 1, -2, 1] [1, -1, -2, 2, 1, -1] n

end

end A267262.P6870669316461990056

namespace A267262

/-- `ogf((x+2x^2+x^5+x^6-2x^7+x^8)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P6870669316461990056.Spec : Prop :=
  ∀ n, P6870669316461990056.a n = A267262 n

/-- Found by the tactic `generating_function`. -/
theorem P6870669316461990056.correct : P6870669316461990056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267262, Nat.add_sub_cancel, A267262.P6870669316461990056.a, A267262.P8589735387793530781.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267262

/-! ## A267262.P8589735387793530781

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=9, a(5)=13, a(6)=20, a(7)=24, a(8)=35`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267262

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P8589735387793530781.Spec : Prop :=
  ∀ n, P8589735387793530781.a n = A267262 n

theorem P8589735387793530781.correct : P8589735387793530781.Spec := by
  intro n
  simp only [A267262]

end A267262

/-! ## A267262.P7446443766069556860

`∑[A267261(n)]`
-/

namespace A267262.P7446443766069556860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267262.P7446443766069556860

namespace A267262

/-- `∑[A267261(n)]` -/
def P7446443766069556860.Spec : Prop :=
  ∀ n, P7446443766069556860.a n = A267262 n

end A267262

/-! ## A267262.P9506378711739652175

`(n+1)²-A267260(n)`
-/

namespace A267262.P9506378711739652175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A267260 n

end

end A267262.P9506378711739652175

namespace A267262

/-- `(n+1)²-A267260(n)` -/
def P9506378711739652175.Spec : Prop :=
  ∀ n, P9506378711739652175.a n = A267262 n

end A267262

/-! ## A267262.P4660762548324328652

`∑[Δ[n²]-A267259(n)]`
-/

namespace A267262.P4660762548324328652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267262.P4660762548324328652

namespace A267262

/-- `∑[Δ[n²]-A267259(n)]` -/
def P4660762548324328652.Spec : Prop :=
  ∀ n, P4660762548324328652.a n = A267262 n

end A267262

/-! ## A267262.P16690706583736240293

`A266795(n)-A004526(n)`
-/

namespace A267262.P16690706583736240293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266795 n - A004526 n

end

end A267262.P16690706583736240293

namespace A267262

/-- `A266795(n)-A004526(n)` -/
def P16690706583736240293.Spec : Prop :=
  ∀ n, P16690706583736240293.a n = A267262 n

end A267262

/-! ## A267262.P9156463388507566231

`∑[A266794(n)]-A004526(n)`
-/

namespace A267262.P9156463388507566231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A004526 n

end

end A267262.P9156463388507566231

namespace A267262

/-- `∑[A266794(n)]-A004526(n)` -/
def P9156463388507566231.Spec : Prop :=
  ∀ n, P9156463388507566231.a n = A267262 n

end A267262

/-! ## A267262.P5414977502148074417

`∑[A266794(n)+A000035(n)]-n`
-/

namespace A267262.P5414977502148074417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266794 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A267262.P5414977502148074417

namespace A267262

/-- `∑[A266794(n)+A000035(n)]-n` -/
def P5414977502148074417.Spec : Prop :=
  ∀ n, P5414977502148074417.a n = A267262 n

end A267262

/-! ## A267262.P3410415506633354394

`∑[2*n+1-∑{digits}[A267254(n), #]]`
-/

namespace A267262.P3410415506633354394
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267254 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - ((((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267262.P3410415506633354394

namespace A267262

/-- `∑[2*n+1-∑{digits}[A267254(n), #]]` -/
def P3410415506633354394.Spec : Prop :=
  ∀ n, P3410415506633354394.a n = A267262 n

end A267262

/-!
# A267263: Number of nonzero digits in representation of n in primorial base.

The programs for A267263, the canonical program `A267263.P4934450477738065666` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267263 has offset 0).

The definition of A267263 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A267263.P4934450477738065666

`A001221(A328571(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A267263

/-- `A001221(A328571(n))` -/
def P4934450477738065666.Spec : Prop :=
  ∀ n, P4934450477738065666.a n = A267263 n

theorem P4934450477738065666.correct : P4934450477738065666.Spec := by
  intro n
  simp only [A267263]

end A267263

/-! ## A267263.P2347509259468676909

`A001222(A328835(n))`
-/

namespace A267263.P2347509259468676909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A328835 n).toNat

end

end A267263.P2347509259468676909

namespace A267263

/-- `A001222(A328835(n))` -/
def P2347509259468676909.Spec : Prop :=
  ∀ n, P2347509259468676909.a n = A267263 n

end A267263

/-! ## A267263.P16613627864695116596

`A328614(n)+A328615(n)`
-/

namespace A267263.P16613627864695116596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328614 n + A328615 n

end

end A267263.P16613627864695116596

namespace A267263

/-- `A328614(n)+A328615(n)` -/
def P16613627864695116596.Spec : Prop :=
  ∀ n, P16613627864695116596.a n = A267263 n

end A267263

/-! ## A267263.P17437297306936216531

`A392608(n)+A392610(n)`
-/

namespace A267263.P17437297306936216531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392608 n + A392610 n

end

end A267263.P17437297306936216531

namespace A267263

/-- `A392608(n)+A392610(n)` -/
def P17437297306936216531.Spec : Prop :=
  ∀ n, P17437297306936216531.a n = A267263 n

/-- Found by the tactic `unfold_references`. -/
theorem P17437297306936216531.correct : P17437297306936216531.Spec := by
  intro n
  simp only [A267263, Nat.add_sub_cancel, A267263.P17437297306936216531.a, A267263.P4934450477738065666.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A328571, A328571.P17428060287857329180.a, A392608, A392608.P7410428666246538221.a, A392610, A392610.P420670172486878094.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A276086, A276086.P2628529171982043184.a, A324198, A324198.P3143808062619626115.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A267263

/-! ## A267263.P5749028726421355707

`A069010(A277022(n))`
-/

namespace A267263.P5749028726421355707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A277022 n).toNat

end

end A267263.P5749028726421355707

namespace A267263

/-- `A069010(A277022(n))` -/
def P5749028726421355707.Spec : Prop :=
  ∀ n, P5749028726421355707.a n = A267263 n

end A267263

/-! ## A267263.P3386525115367694501

`A001221(A276086(n))`
-/

namespace A267263.P3386525115367694501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A276086 n).toNat

end

end A267263.P3386525115367694501

namespace A267263

/-- `A001221(A276086(n))` -/
def P3386525115367694501.Spec : Prop :=
  ∀ n, P3386525115367694501.a n = A267263 n

end A267263

/-! ## A267263.P2876919426708312577

`val(A401926(n), 2)`
-/

namespace A267263.P2876919426708312577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A401926 n).toNat 2

end

end A267263.P2876919426708312577

namespace A267263

/-- `val(A401926(n), 2)` -/
def P2876919426708312577.Spec : Prop :=
  ∀ n, (P2876919426708312577.a n : ℤ) = A267263 n

end A267263

/-! ## A267263.P2283576311947656688

`val(A401927(n), 2)`
-/

namespace A267263.P2283576311947656688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A401927 n).toNat 2

end

end A267263.P2283576311947656688

namespace A267263

/-- `val(A401927(n), 2)` -/
def P2283576311947656688.Spec : Prop :=
  ∀ n, (P2283576311947656688.a n : ℤ) = A267263 n

end A267263

/-! ## A267263.P17088673111145345753

`∑{e}[A328571(n), #]`
-/

namespace A267263.P17088673111145345753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A267263.P17088673111145345753

namespace A267263

/-- `∑{e}[A328571(n), #]` -/
def P17088673111145345753.Spec : Prop :=
  ∀ n, (P17088673111145345753.a n : ℤ) = A267263 n

end A267263

/-! ## A267263.P2587589447320602545

`∑{e}[A328835(n), #]`
-/

namespace A267263.P2587589447320602545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328835 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A267263.P2587589447320602545

namespace A267263

/-- `∑{e}[A328835(n), #]` -/
def P2587589447320602545.Spec : Prop :=
  ∀ n, (P2587589447320602545.a n : ℤ) = A267263 n

end A267263

/-! ## A267263.P541567630172199219

`a(A260187(n))+1` with `a(0)=0`
-/

namespace A267263.P541567630172199219
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A260187 n).toNat + 1

end

end A267263.P541567630172199219

namespace A267263

/-- `a(A260187(n))+1` -/
def P541567630172199219.Spec : Prop :=
  ∀ n, (P541567630172199219.a n : ℤ) = A267263 n

end A267263

/-! ## A267263.P12886627331231405693

`A235224(n)-A328620(n)`
-/

namespace A267263.P12886627331231405693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235224 n - A328620 n

end

end A267263.P12886627331231405693

namespace A267263

/-- `A235224(n)-A328620(n)` -/
def P12886627331231405693.Spec : Prop :=
  ∀ n, P12886627331231405693.a n = A267263 n

end A267263

/-! ## A267263.P13001553559727295888

`A276150(n-A328842(n))`
-/

namespace A267263.P13001553559727295888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276150 ((n : ℤ) - A328842 n).toNat

end

end A267263.P13001553559727295888

namespace A267263

/-- `A276150(n-A328842(n))` -/
def P13001553559727295888.Spec : Prop :=
  ∀ n, P13001553559727295888.a n = A267263 n

end A267263

/-! ## A267263.P3683292238193506644

`A366693(n-A328842(n))`
-/

namespace A267263.P3683292238193506644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366693 ((n : ℤ) - A328842 n).toNat

end

end A267263.P3683292238193506644

namespace A267263

/-- `A366693(n-A328842(n))` -/
def P3683292238193506644.Spec : Prop :=
  ∀ n, P3683292238193506644.a n = A267263 n

end A267263

/-! ## A267263.P3112601159096134763

`A000005(2*A000005(A328571(n)))-2`
-/

namespace A267263.P3112601159096134763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * A000005 (A328571 n).toNat).toNat - 2

end

end A267263.P3112601159096134763

namespace A267263

/-- `A000005(2*A000005(A328571(n)))-2` -/
def P3112601159096134763.Spec : Prop :=
  ∀ n, P3112601159096134763.a n = A267263 n

end A267263

/-! ## A267263.P4638234012314371129

`∑{digits}[A049345(n), A276088(A276088(#))]`
-/

namespace A267263.P4638234012314371129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A276088 (A276088 x).toNat).sum

end

end A267263.P4638234012314371129

namespace A267263

/-- `∑{digits}[A049345(n), A276088(A276088(#))]` -/
def P4638234012314371129.Spec : Prop :=
  ∀ n, P4638234012314371129.a n = A267263 n

end A267263

/-! ## A267263.P2686545651889025560

`A079067(A328613(n))`
-/

namespace A267263.P2686545651889025560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A328613 n).toNat

end

end A267263.P2686545651889025560

namespace A267263

/-- `A079067(A328613(n))` -/
def P2686545651889025560.Spec : Prop :=
  ∀ n, P2686545651889025560.a n = A267263 n

end A267263

/-! ## A267263.P1026091077816099071

`∑{e}[A278226(n), A034693(A034693(#))]`
-/

namespace A267263.P1026091077816099071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A034693 (A034693 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A267263.P1026091077816099071

namespace A267263

/-- `∑{e}[A278226(n), A034693(A034693(#))]` -/
def P1026091077816099071.Spec : Prop :=
  ∀ n, P1026091077816099071.a n = A267263 n

end A267263

/-! ## A267263.P16253419031907274057

`A001222(A328571(n)²)/2`
-/

namespace A267263.P16253419031907274057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (A328571 n ^ 2).toNat : ℚ) / 2

end

end A267263.P16253419031907274057

namespace A267263

/-- `A001222(A328571(n)²)/2` -/
def P16253419031907274057.Spec : Prop :=
  ∀ n, P16253419031907274057.a n = (A267263 n : ℚ)

end A267263

/-! ## A267263.P302750209016334794

`A055640(A049345(n))`
-/

namespace A267263.P302750209016334794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (A049345 n).toNat

end

end A267263.P302750209016334794

namespace A267263

/-- `A055640(A049345(n))` -/
def P302750209016334794.Spec : Prop :=
  ∀ n, P302750209016334794.a n = A267263 n

end A267263

/-!
# A267264: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with every element equal to or 1 greater than any north, northeast or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267264, there is no canonical definition to state claims against.
-/

/-! ## A267264.P15722228105279787448

`gcd(A060543(n), A073579(A245501(n)))`
-/

namespace A267264.P15722228105279787448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060543 n) (A073579 (A245501 n).toNat)

end

end A267264.P15722228105279787448

/-! ## A267264.P5515710277559047107

`A060543(n*A062892(A128724(n)))`
-/

namespace A267264.P5515710277559047107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060543 ((n : ℤ) * A062892 (A128724 n).toNat).toNat

end

end A267264.P5515710277559047107

/-! ## A267264.P17591792740205990475

`A060543(n)^A037213(A128724(n))`
-/

namespace A267264.P17591792740205990475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060543 n : ℚ) ^ (A037213 (A128724 n).toNat : ℤ)

end

end A267264.P17591792740205990475

/-! ## A267264.P8247656104471111322

`A060543(n)^A341743(A291883(n))`
-/

namespace A267264.P8247656104471111322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060543 n : ℚ) ^ (A341743 (A291883 n).toNat : ℤ)

end

end A267264.P8247656104471111322

/-! ## A267264.P11270980823579233144

`gcd(A267401(n+1), A320606(n+1))`
-/

namespace A267264.P11270980823579233144
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A267401 (n + 1)) (A320606 (n + 1))

end

end A267264.P11270980823579233144

/-!
# A267265: Number of 4 X n arrays containing n copies of 0..4-1 with every element equal to or 1 greater than any north, northeast or northwest neighbors modulo 4 and the upper left element equal to 0.

The programs for A267265, there is no canonical definition to state claims against.
-/

/-! ## A267265.P11132181145185763749

`A267264(A141214(n)+7)`
-/

namespace A267265.P11132181145185763749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267264 (A141214 n + 7).toNat

end

end A267265.P11132181145185763749

/-! ## A267265.P4917530069053165447

`A097904(A143570(n))`
-/

namespace A267265.P4917530069053165447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097904 (A143570 n).toNat

end

end A267265.P4917530069053165447

/-! ## A267265.P10211714259587204074

`A291168(A054150(n))`
-/

namespace A267265.P10211714259587204074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291168 (A054150 n).toNat

end

end A267265.P10211714259587204074

/-! ## A267265.P45427011765537714

`A347187(A001629(n))`
-/

namespace A267265.P45427011765537714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347187 (A001629 n).toNat

end

end A267265.P45427011765537714

/-! ## A267265.P15774611841397827696

`A375732(A000749(n))`
-/

namespace A267265.P15774611841397827696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375732 (A000749 n).toNat

end

end A267265.P15774611841397827696

/-!
# A267266: Number of 5Xn arrays containing n copies of 0..5-1 with every element equal to or 1 greater than any north, northeast or northwest neighbors modulo 5 and the upper left element equal to 0.

The programs for A267266, there is no canonical definition to state claims against.
-/

/-! ## A267266.P10208976135072113601

`A267264(A155212(n)+13)`
-/

namespace A267266.P10208976135072113601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267264 (A155212 n + 13).toNat

end

end A267266.P10208976135072113601

/-! ## A267266.P14314830658856952318

`A129646(A074029(n+1))`
-/

namespace A267266.P14314830658856952318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129646 (A074029 (n + 1)).toNat

end

end A267266.P14314830658856952318

/-!
# A267267: Number of 6Xn arrays containing n copies of 0..6-1 with every element equal to or 1 greater than any north, northeast or northwest neighbors modulo 6 and the upper left element equal to 0.

The programs for A267267, there is no canonical definition to state claims against.
-/

/-! ## A267267.P5189943457000324550

`A267264(A166136(n+4))`
-/

namespace A267267.P5189943457000324550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267264 (A166136 (n + 4)).toNat

end

end A267267.P5189943457000324550

/-! ## A267267.P12093677781855212269

`A162610(A106439(n+1)^∏{digits}[n, #%C(n, #)])`
-/

namespace A267267.P12093677781855212269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162610 (A106439 (n + 1) ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x % Nat.choose n x).prod).toNat

end

end A267267.P12093677781855212269

/-!
# A267268: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 630", based on the 5-celled von Neumann neighborhood.

The programs for A267268, there is no canonical definition to state claims against.
-/

/-! ## A267268.P12426896659268567963

`A269523(2^n-1)`
-/

namespace A267268.P12426896659268567963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269523 (2 ^ n - 1)

end

end A267268.P12426896659268567963

/-! ## A267268.P13341064423647470076

`record[A269523(A269386(n+1))]`
-/

namespace A267268.P13341064423647470076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269523 (A269386 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267268.P13341064423647470076

/-! ## A267268.P5503037679124094105

`record[A269523(A324877(n+1))]`
-/

namespace A267268.P5503037679124094105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269523 (A324877 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267268.P5503037679124094105

/-! ## A267268.P16686336187398068571

`or(1, A269523(record[A255067(n)]))`
-/

namespace A267268.P16686336187398068571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A269523 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat)

end

end A267268.P16686336187398068571

/-!
# A267269: Triangle read by rows giving successive states of cellular automaton generated by "Rule 115" initiated with a single ON (black) cell.

The programs for A267269, the canonical program `A267269.P10122352713218460521` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267269 has offset 0).

The definition of A267269 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267269.P10122352713218460521

`A266716(A020703(1+n)-1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A267269

/-- `A266716(A020703(1+n)-1)` -/
def P10122352713218460521.Spec : Prop :=
  ∀ n, P10122352713218460521.a n = A267269 n

theorem P10122352713218460521.correct : P10122352713218460521.Spec := by
  intro n
  simp only [A267269]

end A267269

/-! ## A267269.P6342784377283376290

`or(A266716(A020703(n+2)), A267001(n))`
-/

namespace A267269.P6342784377283376290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266716 (A020703 (n + 2)).toNat) (A267001 n)

end

end A267269.P6342784377283376290

namespace A267269

/-- `or(A266716(A020703(n+2)), A267001(n))` -/
def P6342784377283376290.Spec : Prop :=
  ∀ n, P6342784377283376290.a n = A267269 n

end A267269

/-! ## A267269.P9842715159164103532

`A285668(A350123(n+2))`
-/

namespace A267269.P9842715159164103532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285668 (A350123 (n + 2)).toNat

end

end A267269.P9842715159164103532

namespace A267269

/-- `A285668(A350123(n+2))` -/
def P9842715159164103532.Spec : Prop :=
  ∀ n, P9842715159164103532.a n = A267269 n

end A267269

/-! ## A267269.P15550079984960179054

`A051834(A191837(n+2))`
-/

namespace A267269.P15550079984960179054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051834 (A191837 (n + 2)).toNat

end

end A267269.P15550079984960179054

namespace A267269

/-- `A051834(A191837(n+2))` -/
def P15550079984960179054.Spec : Prop :=
  ∀ n, P15550079984960179054.a n = A267269 n

end A267269

/-! ## A267269.P14279093795752175055

`A131719(A001936(n))`
-/

namespace A267269.P14279093795752175055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131719 (A001936 n).toNat

end

end A267269.P14279093795752175055

namespace A267269

/-- `A131719(A001936(n))` -/
def P14279093795752175055.Spec : Prop :=
  ∀ n, P14279093795752175055.a n = A267269 n

end A267269

/-!
# A267270: Binary representation of the n-th iteration of the "Rule 115" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267270, there is no canonical definition to state claims against.
-/

/-! ## A267270.P4022602309296587193

`A007088(A267271(n))`
-/

namespace A267270.P4022602309296587193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267271 n).toNat

end

end A267270.P4022602309296587193

/-! ## A267270.P13048211173075656683

`A185544(2*A267271(n))`
-/

namespace A267270.P13048211173075656683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267271 n).toNat

end

end A267270.P13048211173075656683

/-!
# A267271: Decimal representation of the n-th iteration of the "Rule 115" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267271, the canonical program `A267271.P1576574748171931790` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267271 has offset 0).

The definition of A267271 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267271.P16178029461131849268

`ogf((1+5x-13x^2-14x^3-52x^4-96x^5+64x^6)/(1-25x^2+152x^4-128x^6))`
-/

namespace A267271.P16178029461131849268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -13, -14, -52, -96, 64] [1, 0, -25, 0, 152, 0, -128] n

end

end A267271.P16178029461131849268

namespace A267271

/-- `ogf((1+5x-13x^2-14x^3-52x^4-96x^5+64x^6)/(1-25x^2+152x^4-128x^6))` -/
def P16178029461131849268.Spec : Prop :=
  ∀ n, P16178029461131849268.a n = A267271 n

end A267271

/-! ## A267271.P1576574748171931790

`or(A029744(A016777(n)), A267003(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267271

/-- `or(A029744(A016777(n)), A267003(n))` -/
def P1576574748171931790.Spec : Prop :=
  ∀ n, P1576574748171931790.a n = A267271 n

theorem P1576574748171931790.correct : P1576574748171931790.Spec := by
  intro n
  simp only [A267271]

end A267271

/-! ## A267271.P7446708450962141785

`A318514(A267003(n))`
-/

namespace A267271.P7446708450962141785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318514 (A267003 n).toNat

end

end A267271.P7446708450962141785

namespace A267271

/-- `A318514(A267003(n))` -/
def P7446708450962141785.Spec : Prop :=
  ∀ n, P7446708450962141785.a n = A267271 n

end A267271

/-!
# A267272: Triangle read by rows giving successive states of cellular automaton generated by "Rule 117" initiated with a single ON (black) cell.

The programs for A267272, the canonical program `A267272.P2548666978376878626` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267272 has offset 0).

The definition of A267272 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267272.P6493755222970915219

`fp[(n²/(n+1))²]%2`
-/

namespace A267272.P6493755222970915219
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℚ) / (n + 1 : ℚ)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 % 2

end

end A267272.P6493755222970915219

namespace A267272

/-- `fp[(n²/(n+1))²]%2` -/
def P6493755222970915219.Spec : Prop :=
  ∀ n, (P6493755222970915219.a n : ℤ) = A267272 n

end A267272

/-! ## A267272.P7499505172980982149

`and(1, fp[(n²/(n+1))²])`
-/

namespace A267272.P7499505172980982149
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℚ) / (n + 1 : ℚ)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0)

end

end A267272.P7499505172980982149

namespace A267272

/-- `and(1, fp[(n²/(n+1))²])` -/
def P7499505172980982149.Spec : Prop :=
  ∀ n, (P7499505172980982149.a n : ℤ) = A267272 n

end A267272

/-! ## A267272.P11779163752603606970

`(ceil(n/sqrt(sqrt(2)+n))+1)%2`
-/

namespace A267272.P11779163752603606970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈(n : ℝ) / Real.sqrt (Real.sqrt (2 : ℝ) + (n : ℝ))⌉ + 1) 2

end

end A267272.P11779163752603606970

namespace A267272

/-- `(ceil(n/sqrt(sqrt(2)+n))+1)%2` -/
def P11779163752603606970.Spec : Prop :=
  ∀ n, P11779163752603606970.a n = A267272 n

end A267272

/-! ## A267272.P895913475988945579

`a(1-floor(sqrt(n-2))%2)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A267272.P895913475988945579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  a (1 - Int.tmod (Int.sqrt ((n : ℤ) - 2)) 2).toNat

end

end A267272.P895913475988945579

namespace A267272

/-- `a(1-floor(sqrt(n-2))%2)` -/
def P895913475988945579.Spec : Prop :=
  ∀ n, (P895913475988945579.a n : ℤ) = A267272 n

end A267272

/-! ## A267272.P14105386359532143170

`A266982(char[2]+n)`
-/

namespace A267272.P14105386359532143170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266982 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A267272.P14105386359532143170

namespace A267272

/-- `A266982(char[2]+n)` -/
def P14105386359532143170.Spec : Prop :=
  ∀ n, P14105386359532143170.a n = A267272 n

end A267272

/-! ## A267272.P13330726753714598876

`(char[2]-A266982(n))²`
-/

namespace A267272.P13330726753714598876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - A266982 n) ^ 2

end

end A267272.P13330726753714598876

namespace A267272

/-- `(char[2]-A266982(n))²` -/
def P13330726753714598876.Spec : Prop :=
  ∀ n, P13330726753714598876.a n = A267272 n

end A267272

/-! ## A267272.P2548666978376878626

`A267034(n-C(n, C(2, n)))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A267272

/-- `A267034(n-C(n, C(2, n)))` -/
def P2548666978376878626.Spec : Prop :=
  ∀ n, P2548666978376878626.a n = A267272 n

theorem P2548666978376878626.correct : P2548666978376878626.Spec := by
  intro n
  simp only [A267272]

end A267272

/-! ## A267272.P8352300251059627560

`A266982(n)+A185012(n)`
-/

namespace A267272.P8352300251059627560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266982 n + A185012 n

end

end A267272.P8352300251059627560

namespace A267272

/-- `A266982(n)+A185012(n)` -/
def P8352300251059627560.Spec : Prop :=
  ∀ n, P8352300251059627560.a n = A267272 n

end A267272

/-! ## A267272.P856190094958384471

`A059841(A000194(A000194(n+1)-1+n))`
-/

namespace A267272.P856190094958384471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A000194 (A000194 (n + 1) - 1 + (n : ℤ)).toNat).toNat

end

end A267272.P856190094958384471

namespace A267272

/-- `A059841(A000194(A000194(n+1)-1+n))` -/
def P856190094958384471.Spec : Prop :=
  ∀ n, P856190094958384471.a n = A267272 n

end A267272

/-! ## A267272.P2469447808646793244

`A266300(A184111(n+1))`
-/

namespace A267272.P2469447808646793244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266300 (A184111 (n + 1)).toNat

end

end A267272.P2469447808646793244

namespace A267272

/-- `A266300(A184111(n+1))` -/
def P2469447808646793244.Spec : Prop :=
  ∀ n, P2469447808646793244.a n = A267272 n

end A267272

/-! ## A267272.P18064177080802314488

`char[(n+2)*A266434(n)]`
-/

namespace A267272.P18064177080802314488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A266434 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A267272.P18064177080802314488

namespace A267272

/-- `char[(n+2)*A266434(n)]` -/
def P18064177080802314488.Spec : Prop :=
  ∀ n, (P18064177080802314488.a n : ℤ) = A267272 n

end A267272

/-! ## A267272.P8409739561669505828

`char[A094064(n)*A267034(n)]`
-/

namespace A267272.P8409739561669505828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094064 n * A267034 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A267272.P8409739561669505828

namespace A267272

/-- `char[A094064(n)*A267034(n)]` -/
def P8409739561669505828.Spec : Prop :=
  ∀ n, (P8409739561669505828.a n : ℤ) = A267272 n

end A267272

/-! ## A267272.P3572345570289267210

`A266434(and(n-2, A052549(n)))`
-/

namespace A267272.P3572345570289267210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 (Int.land ((n : ℤ) - 2) (A052549 n)).toNat

end

end A267272.P3572345570289267210

namespace A267272

/-- `A266434(and(n-2, A052549(n)))` -/
def P3572345570289267210.Spec : Prop :=
  ∀ n, P3572345570289267210.a n = A267272 n

end A267272

/-!
# A267273: Binary representation of the n-th iteration of the "Rule 117" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267273, there is no canonical definition to state claims against.
-/

/-! ## A267273.P5300107452058886463

`gcd(A266970(n+1), A266975(n))*A266983(n)`
-/

namespace A267273.P5300107452058886463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A266970 (n + 1)) (A266975 n) : ℤ) * A266983 n

end

end A267273.P5300107452058886463

/-! ## A267273.P6357359762729690766

`A266983(n)+A010054(A000040(n+1))*A011557(n)`
-/

namespace A267273.P6357359762729690766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266983 n + A010054 (A000040 (n + 1)).toNat * A011557 n

end

end A267273.P6357359762729690766

/-! ## A267273.P4457972740137922471

`A266983(n)+A010054(A000040(n+1))*A119899(n+1)`
-/

namespace A267273.P4457972740137922471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266983 n + A010054 (A000040 (n + 1)).toNat * A119899 (n + 1)

end

end A267273.P4457972740137922471

/-! ## A267273.P2589975752865525944

`A266983(n)+A010054(A000040(n+1))*A136234(n+3)`
-/

namespace A267273.P2589975752865525944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266983 n + A010054 (A000040 (n + 1)).toNat * A136234 (n + 3)

end

end A267273.P2589975752865525944

/-! ## A267273.P15354788335915032814

`or(A154721(A067190(n+1)), A266983(n))`
-/

namespace A267273.P15354788335915032814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A154721 (A067190 (n + 1)).toNat) (A266983 n)

end

end A267273.P15354788335915032814

/-!
# A267274: Decimal representation of the n-th iteration of the "Rule 117" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267274, the canonical program `A267274.P14752253401723931087` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267274 has offset 0).

The definition of A267274 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267274.P16020960173536228077

`ogf((1+3x+7x^2-20x^3-8x^4+32x^5)/(1-17x^2+16x^4))`
-/

namespace A267274.P16020960173536228077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 7, -20, -8, 32] [1, 0, -17, 0, 16] n

end

end A267274.P16020960173536228077

namespace A267274

/-- `ogf((1+3x+7x^2-20x^3-8x^4+32x^5)/(1-17x^2+16x^4))` -/
def P16020960173536228077.Spec : Prop :=
  ∀ n, P16020960173536228077.a n = A267274 n

/-- Found by the tactic `generating_function`. -/
theorem P16020960173536228077.correct : P16020960173536228077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267274, Nat.add_sub_cancel, A267274.P16020960173536228077.a, A267274.P14752253401723931087.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267274

/-! ## A267274.P14752253401723931087

`17*a(n-2)-16*a(n-4)` with `a(0)=1, a(1)=3, a(2)=24, a(3)=31, a(4)=384, a(5)=511`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267274

/-- `17*a(n-2)-16*a(n-4)` -/
def P14752253401723931087.Spec : Prop :=
  ∀ n, P14752253401723931087.a n = A267274 n

theorem P14752253401723931087.correct : P14752253401723931087.Spec := by
  intro n
  simp only [A267274]

end A267274

/-! ## A267274.P11560941118646651675

`A266984(n)+2*char[1]`
-/

namespace A267274.P11560941118646651675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266984 n + ((2 * (if ∃ j, f1 j = n then 1 else 0) : ℕ) : ℤ)

end

end A267274.P11560941118646651675

namespace A267274

/-- `A266984(n)+2*char[1]` -/
def P11560941118646651675.Spec : Prop :=
  ∀ n, P11560941118646651675.a n = A267274 n

end A267274

/-! ## A267274.P8440382461737621769

`lcm(floor(1/(γ-n)), A266984(n-char[1]))`
-/

namespace A267274.P8440382461737621769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌊1 / (Real.eulerMascheroniConstant - (n : ℝ))⌋ (A266984 (n - (if ∃ j, f1 j = n then 1 else 0)))

end

end A267274.P8440382461737621769

namespace A267274

/-- `lcm(floor(1/(γ-n)), A266984(n-char[1]))` -/
def P8440382461737621769.Spec : Prop :=
  ∀ n, (P8440382461737621769.a n : ℤ) = A267274 n

end A267274

/-! ## A267274.P6512895521111642386

`or(A266220(n), A266984(n))`
-/

namespace A267274.P6512895521111642386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266220 n) (A266984 n)

end

end A267274.P6512895521111642386

namespace A267274

/-- `or(A266220(n), A266984(n))` -/
def P6512895521111642386.Spec : Prop :=
  ∀ n, P6512895521111642386.a n = A267274 n

end A267274

/-! ## A267274.P11972167560482757789

`or(A266437(n), A266984(n))`
-/

namespace A267274.P11972167560482757789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266437 n) (A266984 n)

end

end A267274.P11972167560482757789

namespace A267274

/-- `or(A266437(n), A266984(n))` -/
def P11972167560482757789.Spec : Prop :=
  ∀ n, P11972167560482757789.a n = A267274 n

end A267274

/-! ## A267274.P3305604506368349764

`or(A266984(n), A277928(n))`
-/

namespace A267274.P3305604506368349764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266984 n) (A277928 n)

end

end A267274.P3305604506368349764

namespace A267274

/-- `or(A266984(n), A277928(n))` -/
def P3305604506368349764.Spec : Prop :=
  ∀ n, P3305604506368349764.a n = A267274 n

end A267274

/-! ## A267274.P7653110183038975940

`or(A266984(n), A277936(n))`
-/

namespace A267274.P7653110183038975940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266984 n) (A277936 n)

end

end A267274.P7653110183038975940

namespace A267274

/-- `or(A266984(n), A277936(n))` -/
def P7653110183038975940.Spec : Prop :=
  ∀ n, P7653110183038975940.a n = A267274 n

end A267274

/-! ## A267274.P323598412321548352

`or(Δ[A052928(n)], A266984(n))`
-/

namespace A267274.P323598412321548352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A266984 n)

end

end A267274.P323598412321548352

namespace A267274

/-- `or(Δ[A052928(n)], A266984(n))` -/
def P323598412321548352.Spec : Prop :=
  ∀ n, P323598412321548352.a n = A267274 n

end A267274

/-! ## A267274.P5549808441933268392

`or(Δ[A109613(n)], A266984(n))`
-/

namespace A267274.P5549808441933268392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A266984 n)

end

end A267274.P5549808441933268392

namespace A267274

/-- `or(Δ[A109613(n)], A266984(n))` -/
def P5549808441933268392.Spec : Prop :=
  ∀ n, P5549808441933268392.a n = A267274 n

end A267274

/-! ## A267274.P65010447530857079

`or(A005127(A019426(n)), A266984(n))`
-/

namespace A267274.P65010447530857079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005127 (A019426 n).toNat) (A266984 n)

end

end A267274.P65010447530857079

namespace A267274

/-- `or(A005127(A019426(n)), A266984(n))` -/
def P65010447530857079.Spec : Prop :=
  ∀ n, P65010447530857079.a n = A267274 n

end A267274

/-! ## A267274.P13425728023922977583

`A014963(∑[n+1])*A266984(n)`
-/

namespace A267274.P13425728023922977583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (∑ j ∈ Finset.range (n + 1), f1 j) * A266984 n

end

end A267274.P13425728023922977583

namespace A267274

/-- `A014963(∑[n+1])*A266984(n)` -/
def P13425728023922977583.Spec : Prop :=
  ∀ n, P13425728023922977583.a n = A267274 n

end A267274

/-!
# A267275: Binary representation of the n-th iteration of the "Rule 118" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267275, there is no canonical definition to state claims against.
-/

/-! ## A267275.P8358676943529484715

`A007088(A267276(n))`
-/

namespace A267275.P8358676943529484715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267276 n).toNat

end

end A267275.P8358676943529484715

/-! ## A267275.P6337472378526808306

`A305989(A266810(n))`
-/

namespace A267275.P6337472378526808306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A266810 n).toNat

end

end A267275.P6337472378526808306

/-!
# A267276: Decimal representation of the n-th iteration of the "Rule 118" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267276, there is no canonical definition to state claims against.
-/

/-! ## A267276.P16713696600033441070

`A030101(A266810(n))`
-/

namespace A267276.P16713696600033441070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A266810 n).toNat

end

end A267276.P16713696600033441070

/-! ## A267276.P3098656559461799237

`A281589(2*A266810(n))`
-/

namespace A267276.P3098656559461799237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281589 (2 * A266810 n).toNat

end

end A267276.P3098656559461799237

/-! ## A267276.P12464941988992276131

`A325401(2*A266810(n))`
-/

namespace A267276.P12464941988992276131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (2 * A266810 n).toNat

end

end A267276.P12464941988992276131

/-!
# A267277: Zeroless primes p such that p*(product of digits of p)+(sum of digits of p) is also prime.

The programs for A267277, there is no canonical definition to state claims against.
-/

/-! ## A267277.P9418348101005069762

`p?[A129917(comp[A028419(n)])]`
-/

namespace A267277.P9418348101005069762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028419 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129917 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267277.P9418348101005069762

/-! ## A267277.P17791394469767090079

`∩[A030475(n+1), A129917(n+1)]`
-/

namespace A267277.P17791394469767090079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A267277.P17791394469767090079

/-! ## A267277.P7168818279335523796

`∩[A038618(n+1), A129917(n+1)]`
-/

namespace A267277.P7168818279335523796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A267277.P7168818279335523796

/-! ## A267277.P3331676029629616358

`∩[A052085(n+1), A129917(n+1)]`
-/

namespace A267277.P3331676029629616358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A267277.P3331676029629616358

/-! ## A267277.P11963145180021100443

`∩[A062353(n+1), A129917(n+1)]`
-/

namespace A267277.P11963145180021100443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062353 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A267277.P11963145180021100443

/-!
# A267278: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267278, there is no canonical definition to state claims against.
-/

/-! ## A267278.P16825450525415393556

`A267019(n+1)-A185037(A029669(n))`
-/

namespace A267278.P16825450525415393556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267019 (n + 1) - A185037 (A029669 n).toNat

end

end A267278.P16825450525415393556

/-! ## A267278.P14048345911507627061

`A267019(n+1)-A137579(A076736(n+1))`
-/

namespace A267278.P14048345911507627061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267019 (n + 1) - A137579 (A076736 (n + 1)).toNat

end

end A267278.P14048345911507627061

/-! ## A267278.P400529861752113752

`A267019(n+1)+A229655(A185213(n))`
-/

namespace A267278.P400529861752113752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267019 (n + 1) + A229655 (A185213 n).toNat

end

end A267278.P400529861752113752

/-! ## A267278.P8627288453832782126

`A353832(A267019(n+1)%A144672(n+1))`
-/

namespace A267278.P8627288453832782126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353832 (Int.tmod (A267019 (n + 1)) (A144672 (n + 1))).toNat

end

end A267278.P8627288453832782126

/-! ## A267278.P17728023688286472614

`A267019(A043317(n+1))`
-/

namespace A267278.P17728023688286472614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267019 (A043317 (n + 1)).toNat

end

end A267278.P17728023688286472614

/-!
# A267279: Number of (n+1)Xn arrays containing n copies of 0..n+1-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267279, there is no canonical definition to state claims against.
-/

/-! ## A267279.P15306905672941158299

`A267278(2*(n+1)²+1)`
-/

namespace A267279.P15306905672941158299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (2 * (n + 1) ^ 2 + 1)

end

end A267279.P15306905672941158299

/-! ## A267279.P7596066101180433231

`record[A267278(A241496(n)-n)]`
-/

namespace A267279.P7596066101180433231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A241496 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267279.P7596066101180433231

/-! ## A267279.P1776888016136580008

`record[gcd(A227431(n+1), A267278(n+1))]`
-/

namespace A267279.P1776888016136580008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A227431 (n + 1)) (A267278 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267279.P1776888016136580008

/-!
# A267280: Number of nX(n+1) arrays of permutations of n+1 copies of 0..n-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267280, there is no canonical definition to state claims against.
-/

/-! ## A267280.P7176937859978085967

`A267278(2*(n+1)²)`
-/

namespace A267280.P7176937859978085967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (2 * (n + 1) ^ 2)

end

end A267280.P7176937859978085967

/-! ## A267280.P2898079030032099250

`record[A267278(A053439(n))]`
-/

namespace A267280.P2898079030032099250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A053439 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267280.P2898079030032099250

/-! ## A267280.P3391978339781013879

`record[A267278(∑[A266285(n)])]`
-/

namespace A267280.P3391978339781013879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266285 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267280.P3391978339781013879

/-!
# A267281: Number of nX(n+2) arrays of permutations of n+2 copies of 0..n-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267281, there is no canonical definition to state claims against.
-/

/-! ## A267281.P6107235203930261892

`A267278(∑[4*(n+1)])`
-/

namespace A267281.P6107235203930261892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A267281.P6107235203930261892

/-! ## A267281.P14930088085915615175

`record[A267278(A241496(n))]`
-/

namespace A267281.P14930088085915615175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A241496 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267281.P14930088085915615175

/-! ## A267281.P16667260757764863619

`record[A267278(A120097(n+1))]`
-/

namespace A267281.P16667260757764863619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A120097 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267281.P16667260757764863619

/-!
# A267282: Number of nX(n+3) arrays of permutations of n+3 copies of 0..n-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267282, there is no canonical definition to state claims against.
-/

/-! ## A267282.P13516614182302678657

`record[A267278(A266448(n))]`
-/

namespace A267282.P13516614182302678657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A266448 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267282.P13516614182302678657

/-!
# A267283: Number of nX(n+4) arrays of permutations of n+4 copies of 0..n-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267283, there is no canonical definition to state claims against.
-/

/-! ## A267283.P2391662491989685312

`A267278(A142463(n+2))`
-/

namespace A267283.P2391662491989685312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A142463 (n + 2)).toNat

end

end A267283.P2391662491989685312

/-!
# A267284: Number of 4Xn arrays containing n copies of 0..4-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo 4 and the upper left element equal to 0.

The programs for A267284, there is no canonical definition to state claims against.
-/

/-! ## A267284.P9065900029483701674

`A267278(∑[n+3]+7)`
-/

namespace A267284.P9065900029483701674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A267284.P9065900029483701674

/-!
# A267285: Number of 5 X n arrays containing n copies of 0..5-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo 5 and the upper left element equal to 0.

The programs for A267285, there is no canonical definition to state claims against.
-/

/-! ## A267285.P3744675871993662144

`A267278(∑[n+4]+11)`
-/

namespace A267285.P3744675871993662144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A267285.P3744675871993662144

/-!
# A267286: Number of 6Xn arrays containing n copies of 0..6-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo 6 and the upper left element equal to 0.

The programs for A267286, there is no canonical definition to state claims against.
-/

/-! ## A267286.P7217338485616655468

`A267278(∑[n+5]+16)`
-/

namespace A267286.P7217338485616655468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A267286.P7217338485616655468

/-!
# A267287: Number of 7Xn arrays containing n copies of 0..7-1 with every element equal to or 1 greater than any southwest or northwest neighbors modulo 7 and the upper left element equal to 0.

The programs for A267287, there is no canonical definition to state claims against.
-/

/-! ## A267287.P14209884629443894350

`A267278(A056119(n)+28)`
-/

namespace A267287.P14209884629443894350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267278 (A056119 n + 28).toNat

end

end A267287.P14209884629443894350

/-!
# A267289: Primes p such that (2^k)+p+(2^(k+1)) is also prime, where 2^k is the largest power of 2 smaller than p.

The programs for A267289, the canonical program `A267289.P12094867785970251216` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267289 has offset 1).

The definition of A267289 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267289.P12094867785970251216

`p?[A338623(A004139(n+3))]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267289

/-- `p?[A338623(A004139(n+3))]` -/
def P12094867785970251216.Spec : Prop :=
  ∀ n, P12094867785970251216.a n = A267289 (n + 1)

theorem P12094867785970251216.correct : P12094867785970251216.Spec := by
  intro n
  simp only [A267289, Nat.add_sub_cancel]

end A267289

/-! ## A267289.P8214898276440946921

`p?[A338623(A215848(n+3))]`
-/

namespace A267289.P8214898276440946921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (A215848 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P8214898276440946921

namespace A267289

/-- `p?[A338623(A215848(n+3))]` -/
def P8214898276440946921.Spec : Prop :=
  ∀ n, P8214898276440946921.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P9639672858127872462

`p?[A338623(A000040(n+5))]`
-/

namespace A267289.P9639672858127872462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (A000040 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P9639672858127872462

namespace A267289

/-- `p?[A338623(A000040(n+5))]` -/
def P9639672858127872462.Spec : Prop :=
  ∀ n, P9639672858127872462.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P14208932884369735039

`p?[A338623(A005180(n+6))]`
-/

namespace A267289.P14208932884369735039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (A005180 (n + 6)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P14208932884369735039

namespace A267289

/-- `p?[A338623(A005180(n+6))]` -/
def P14208932884369735039.Spec : Prop :=
  ∀ n, P14208932884369735039.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P355133453932770866

`p?[A338623(p?[A004756(n+1)])]`
-/

namespace A267289.P355133453932770866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004756 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P355133453932770866

namespace A267289

/-- `p?[A338623(p?[A004756(n+1)])]` -/
def P355133453932770866.Spec : Prop :=
  ∀ n, P355133453932770866.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P12073125037012378701

`p?[A338623(p?[A304588(n+3)])]`
-/

namespace A267289.P12073125037012378701
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304588 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P12073125037012378701

namespace A267289

/-- `p?[A338623(p?[A304588(n+3)])]` -/
def P12073125037012378701.Spec : Prop :=
  ∀ n, P12073125037012378701.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P10537684073544703256

`p?[A022998(A338623(A008578(n+1)))]`
-/

namespace A267289.P10537684073544703256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A338623 (A008578 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P10537684073544703256

namespace A267289

/-- `p?[A022998(A338623(A008578(n+1)))]` -/
def P10537684073544703256.Spec : Prop :=
  ∀ n, P10537684073544703256.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P6097294365041134795

`p?[A093178(A338623(A093641(n+1)))]`
-/

namespace A267289.P6097294365041134795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A338623 (A093641 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P6097294365041134795

namespace A267289

/-- `p?[A093178(A338623(A093641(n+1)))]` -/
def P6097294365041134795.Spec : Prop :=
  ∀ n, P6097294365041134795.a n = A267289 (n + 1)

end A267289

/-! ## A267289.P7006645693115715735

`p?[A000265(A338623(A100484(n+1)))]`
-/

namespace A267289.P7006645693115715735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A338623 (A100484 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267289.P7006645693115715735

namespace A267289

/-- `p?[A000265(A338623(A100484(n+1)))]` -/
def P7006645693115715735.Spec : Prop :=
  ∀ n, P7006645693115715735.a n = A267289 (n + 1)

end A267289

/-!
# A267290: Primes of the form 11*k^2-11*k+7.

The programs for A267290, the canonical program `A267290.P163653998228225270` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267290 has offset 1).

The definition of A267290 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267290.P163653998228225270

`p?[11*(n²+n)+7]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267290

/-- `p?[11*(n²+n)+7]` -/
def P163653998228225270.Spec : Prop :=
  ∀ n, (P163653998228225270.a n : ℤ) = A267290 (n + 1)

theorem P163653998228225270.correct : P163653998228225270.Spec := by
  intro n
  simp only [A267290, Nat.add_sub_cancel]

end A267290

/-!
# A267291: Primes which are at 2/3 of the distance between their neighbors.

The programs for A267291, there is no canonical definition to state claims against.
-/

/-! ## A267291.P4424373936313319968

`p?[A024675(n+1)+A001223(n+3)]`
-/

namespace A267291.P4424373936313319968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1) + A001223 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P4424373936313319968

/-! ## A267291.P11234736416075929367

`p?[A093667(n+2)+A028334(n+2)]`
-/

namespace A267291.P11234736416075929367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (n + 2) + A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P11234736416075929367

/-! ## A267291.P12826768860108302882

`p?[A004139(n+2)-A028334(n+2)]`
-/

namespace A267291.P12826768860108302882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 2) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P12826768860108302882

/-! ## A267291.P16502028560275416074

`p?[A048448(n+3)-A024675(n+1)]`
-/

namespace A267291.P16502028560275416074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048448 (n + 3) - A024675 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P16502028560275416074

/-! ## A267291.P1067950243290846505

`p?[A045319(n+3)-A028334(n+2)]`
-/

namespace A267291.P1067950243290846505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 3) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P1067950243290846505

/-! ## A267291.P16313611390589774847

`p?[A045344(n+3)-A028334(n+2)]`
-/

namespace A267291.P16313611390589774847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 3) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P16313611390589774847

/-! ## A267291.P1107726093232970664

`p?[A065091(n+3)-A028334(n+2)]`
-/

namespace A267291.P1107726093232970664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 3) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P1107726093232970664

/-! ## A267291.P17921072654734737682

`p?[A000040(n+4)-A028334(n+2)]`
-/

namespace A267291.P17921072654734737682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 4) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P17921072654734737682

/-! ## A267291.P941774166485546524

`p?[A008578(n+5)-A028334(n+2)]`
-/

namespace A267291.P941774166485546524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 5) - A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267291.P941774166485546524

/-! ## A267291.P4469103620349166991

`A065091(eq[A008578(n+1), A107471(n+1)])`
-/

namespace A267291.P4469103620349166991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107471 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A267291.P4469103620349166991

/-!
# A267292: Triangle read by rows giving successive states of cellular automaton generated by "Rule 121" initiated with a single ON (black) cell.

The programs for A267292, there is no canonical definition to state claims against.
-/

/-! ## A267292.P523657614344364709

`A267152(A020703(n+1)-1)`
-/

namespace A267292.P523657614344364709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267152 (A020703 (n + 1) - 1).toNat

end

end A267292.P523657614344364709

/-! ## A267292.P3814601173876557477

`char[A020703(n+2)*A267152(n)]`
-/

namespace A267292.P3814601173876557477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (n + 2) * A267152 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A267292.P3814601173876557477

/-! ## A267292.P9444193410561356985

`A103583(A208637(n+1))`
-/

namespace A267292.P9444193410561356985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103583 (A208637 (n + 1)).toNat

end

end A267292.P9444193410561356985

/-! ## A267292.P15832474300235359440

`A200246(A161950(n+1))`
-/

namespace A267292.P15832474300235359440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200246 (A161950 (n + 1)).toNat

end

end A267292.P15832474300235359440

/-! ## A267292.P15785680962058380846

`A293163(A142545(n+2))`
-/

namespace A267292.P15785680962058380846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293163 (A142545 (n + 2)).toNat

end

end A267292.P15785680962058380846

/-!
# A267293: Binary representation of the n-th iteration of the "Rule 121" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267293, there is no canonical definition to state claims against.
-/

/-! ## A267293.P13888461274051188580

`A007088(A267294(n))`
-/

namespace A267293.P13888461274051188580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267294 n).toNat

end

end A267293.P13888461274051188580

/-!
# A267294: Decimal representation of the n-th iteration of the "Rule 121" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267294, there is no canonical definition to state claims against.
-/

/-! ## A267294.P5711509262714396255

`A081344(A211682(2*n+1))-A145690(2*(n+1))`
-/

namespace A267294.P5711509262714396255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081344 (A211682 (2 * n + 1)).toNat - A145690 (2 * (n + 1))

end

end A267294.P5711509262714396255

/-!
# A267295: Circulant Ramsey numbers RC_2(3,n) of the second kind.

The programs for A267295, there is no canonical definition to state claims against.
-/

/-! ## A267295.P4682396156663677596

`A000789(2+n)+1`
-/

namespace A267295.P4682396156663677596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000789 (2 + n) + 1

end

end A267295.P4682396156663677596

/-! ## A267295.P17734033716302780312

`∑[A195019(n+1)-or(n, floor(n/2))]`
-/

namespace A267295.P17734033716302780312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195019 (n + 1) - Int.lor (n : ℤ) ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267295.P17734033716302780312

/-! ## A267295.P16028811973343582503

`A020725(A000789(n+2))`
-/

namespace A267295.P16028811973343582503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A000789 (n + 2)).toNat

end

end A267295.P16028811973343582503

/-!
# A267297: Square triangular numbers that are the sum of 2 nonzero nonconsecutive triangular numbers.

The programs for A267297, there is no canonical definition to state claims against.
-/

/-! ## A267297.P17415407885854554930

`A001110(round(n*ratio[n+3])+3)`
-/

namespace A267297.P17415407885854554930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001110 (SequenceMachineLib.roundAway ((n : ℚ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))) + 3).toNat

end

end A267297.P17415407885854554930

/-! ## A267297.P17676261434235728994

`A001109(record[A027684(n)])²`
-/

namespace A267297.P17676261434235728994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A267297.P17676261434235728994

