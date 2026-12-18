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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A202800: Number of nX6 binary arrays with every one adjacent to another one horizontally or vertically.

The programs for A202800, there is no canonical definition to state claims against.
-/

/-! ## A202800.P2697261062655824641

`A202802(eq[5, col(n)]+1)`
-/

namespace A202800.P2697261062655824641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202802 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A202800.P2697261062655824641

/-!
# A202801: Number of nX7 binary arrays with every one adjacent to another one horizontally or vertically.

The programs for A202801, there is no canonical definition to state claims against.
-/

/-! ## A202801.P15941382308762974306

`A202802(A374008(n+1))`
-/

namespace A202801.P15941382308762974306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202802 (A374008 (n + 1)).toNat

end

end A202801.P15941382308762974306

/-!
# A202802: T(n,k) = Number of n X k binary arrays with every one adjacent to another one horizontally or vertically.

The programs for A202802, there is no canonical definition to state claims against.
-/

/-! ## A202802.P7079151998467015662

`or(A181646(A089759(n)), A295416(n+1))`
-/

namespace A202802.P7079151998467015662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A181646 (A089759 n).toNat) (A295416 (n + 1))

end

end A202802.P7079151998467015662

/-! ## A202802.P6171860945459967298

`or(A114611(A236915(2*(n+4))), A295416(n+1))`
-/

namespace A202802.P6171860945459967298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A114611 (A236915 (2 * (n + 4))).toNat) (A295416 (n + 1))

end

end A202802.P6171860945459967298

/-! ## A202802.P6429682120903424792

`or(A184955(n+4), A295416(n+1))`
-/

namespace A202802.P6429682120903424792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A184955 (n + 4)) (A295416 (n + 1))

end

end A202802.P6429682120903424792

/-!
# A202803: a(n) = n*(5*n+1).

The programs for A202803, the canonical program `A202803.P8642129568802212468` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202803 has offset 0).

The definition of A202803 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(5*n+1)` (program `A202803.P8642129568802212468`, by `A202803.P8642129568802212468.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A202803.P13939910207055309046

`5*n²+n`
-/

namespace A202803.P13939910207055309046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n ^ 2 + n

end

end A202803.P13939910207055309046

namespace A202803

/-- `5*n²+n` -/
def P13939910207055309046.Spec : Prop :=
  ∀ n, (P13939910207055309046.a n : ℤ) = A202803 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13939910207055309046.correct : P13939910207055309046.Spec := by
  intro n
  simp only [A202803, Nat.add_sub_cancel, A202803.P13939910207055309046.a, A202803.P8642129568802212468.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A202803

/-! ## A202803.P8642129568802212468

`n*(5*n+1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202803

/-- `n*(5*n+1)` -/
def P8642129568802212468.Spec : Prop :=
  ∀ n, (P8642129568802212468.a n : ℤ) = A202803 n

theorem P8642129568802212468.correct : P8642129568802212468.Spec := by
  intro n
  simp only [A202803]

end A202803

/-! ## A202803.P1631667003300684140

`ogf((6x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A202803.P1631667003300684140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 4] [1, -3, 3, -1] n

end

end A202803.P1631667003300684140

namespace A202803

/-- `ogf((6x+4x^2)/(1-3x+3x^2-x^3))` -/
def P1631667003300684140.Spec : Prop :=
  ∀ n, P1631667003300684140.a n = A202803 n

/-- Found by the tactic `generating_function`. -/
theorem P1631667003300684140.correct : P1631667003300684140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A202803, Nat.add_sub_cancel, A202803.P1631667003300684140.a, A202803.P8642129568802212468.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A202803

/-! ## A202803.P12017347770282712394

`A131242(10*n+5)`
-/

namespace A202803.P12017347770282712394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131242 (10 * n + 5)

end

end A202803.P12017347770282712394

namespace A202803

/-- `A131242(10*n+5)` -/
def P12017347770282712394.Spec : Prop :=
  ∀ n, P12017347770282712394.a n = A202803 n

end A202803

/-! ## A202803.P10433062626373095531

`lcm(n, xor(5*n, -1))`
-/

namespace A202803.P10433062626373095531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (Int.xor (5 * n : ℤ) (-1))

end

end A202803.P10433062626373095531

namespace A202803

/-- `lcm(n, xor(5*n, -1))` -/
def P10433062626373095531.Spec : Prop :=
  ∀ n, (P10433062626373095531.a n : ℤ) = A202803 n

end A202803

/-! ## A202803.P8660511694619245660

`∑[10+a(n-1)]` with `a(0)=0, a(1)=6`
-/

namespace A202803.P8660511694619245660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  10 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202803.P8660511694619245660

namespace A202803

/-- `∑[10+a(n-1)]` -/
def P8660511694619245660.Spec : Prop :=
  ∀ n, (P8660511694619245660.a n : ℤ) = A202803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8660511694619245660.correct : P8660511694619245660.Spec := by
  sequence_tactic Tactics.keepers_merged [A202803] [A202803.P8660511694619245660.f1, A202803.P8660511694619245660.a, A202803.P8642129568802212468.a] []

end A202803

/-! ## A202803.P14089594138627002788

`∑[ogf((6x+4x^2)/(1-2x+x^2))]`
-/

namespace A202803.P14089594138627002788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202803.P14089594138627002788

namespace A202803

/-- `∑[ogf((6x+4x^2)/(1-2x+x^2))]` -/
def P14089594138627002788.Spec : Prop :=
  ∀ n, P14089594138627002788.a n = A202803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14089594138627002788.correct : P14089594138627002788.Spec := by
  sequence_tactic Tactics.keepers_merged [A202803] [A202803.P14089594138627002788.f1, A202803.P14089594138627002788.a, A202803.P8642129568802212468.a] []

end A202803

/-! ## A202803.P6713807197166491442

`4-∑[a(n-1)-10]` with `a(0)=4`
-/

namespace A202803.P6713807197166491442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) - 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202803.P6713807197166491442

namespace A202803

/-- `4-∑[a(n-1)-10]` -/
def P6713807197166491442.Spec : Prop :=
  ∀ n, P6713807197166491442.a n = A202803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6713807197166491442.correct : P6713807197166491442.Spec := by
  sequence_tactic Tactics.keepers_merged [A202803] [A202803.P6713807197166491442.f1, A202803.P6713807197166491442.a, A202803.P8642129568802212468.a] []

end A202803

/-! ## A202803.P11963494150850382647

`a(n-1)-2*(2-5*n)` with `a(0)=0`
-/

namespace A202803.P11963494150850382647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - 2 * (2 - (5 * n : ℤ))

end

end A202803.P11963494150850382647

namespace A202803

/-- `a(n-1)-2*(2-5*n)` -/
def P11963494150850382647.Spec : Prop :=
  ∀ n, P11963494150850382647.a n = A202803 n

/-- Found by the tactic `induction_first_order`. -/
theorem P11963494150850382647.correct : P11963494150850382647.Spec := by
  intro n
  induction n with
  | zero => simp [A202803, A202803.P11963494150850382647.a, A202803.P8642129568802212468.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A202803, Nat.add_sub_cancel, A202803.P11963494150850382647.a, A202803.P8642129568802212468.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A202803

/-! ## A202803.P3215954509725352500

`record[(11*floor(n/10)-n)*ceil(xor(1, n)/2)]`
-/

namespace A202803.P3215954509725352500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)) * ⌈(Nat.xor 1 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202803.P3215954509725352500

namespace A202803

/-- `record[(11*floor(n/10)-n)*ceil(xor(1, n)/2)]` -/
def P3215954509725352500.Spec : Prop :=
  ∀ n, P3215954509725352500.a n = A202803 n

end A202803

/-! ## A202803.P7815695864359695766

`2*A144312(n)/5`
-/

namespace A202803.P7815695864359695766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A144312 n : ℚ) / 5

end

end A202803.P7815695864359695766

namespace A202803

/-- `2*A144312(n)/5` -/
def P7815695864359695766.Spec : Prop :=
  ∀ n, P7815695864359695766.a n = (A202803 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7815695864359695766.correct : P7815695864359695766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P7815695864359695766.a, A202803.P8642129568802212468.a] [A144312, A144312.P14308186421867435590.a]

end A202803

/-! ## A202803.P4980065853534678691

`A080861(n)%A080860(n)`
-/

namespace A202803.P4980065853534678691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080861 n) (A080860 n)

end

end A202803.P4980065853534678691

namespace A202803

/-- `A080861(n)%A080860(n)` -/
def P4980065853534678691.Spec : Prop :=
  ∀ n, P4980065853534678691.a n = A202803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4980065853534678691.correct : P4980065853534678691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P4980065853534678691.a, A202803.P8642129568802212468.a] [A080860, A080860.P16619193845645420021.a, A080861, A080861.P7317652164599099843.a]

end A202803

/-! ## A202803.P1691790102244142901

`A144459(n)%A033571(n)`
-/

namespace A202803.P1691790102244142901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144459 n) (A033571 n)

end

end A202803.P1691790102244142901

namespace A202803

/-- `A144459(n)%A033571(n)` -/
def P1691790102244142901.Spec : Prop :=
  ∀ n, P1691790102244142901.a n = A202803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1691790102244142901.correct : P1691790102244142901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P1691790102244142901.a, A202803.P8642129568802212468.a] [A033571, A033571.P11165558806189646725.a, A144459, A144459.P3022142960089245478.a]

end A202803

/-! ## A202803.P14940058850288206011

`A033573(n)%A161587(n)`
-/

namespace A202803.P14940058850288206011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033573 n) (A161587 n)

end

end A202803.P14940058850288206011

namespace A202803

/-- `A033573(n)%A161587(n)` -/
def P14940058850288206011.Spec : Prop :=
  ∀ n, P14940058850288206011.a n = A202803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14940058850288206011.correct : P14940058850288206011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P14940058850288206011.a, A202803.P8642129568802212468.a] [A033573, A033573.P5635402715111793120.a, A161587, A161587.P766217848207806068.a]

end A202803

/-! ## A202803.P3604187922885688253

`A274974(n)%A098931(n)`
-/

namespace A202803.P3604187922885688253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A274974 n) (A098931 n)

end

end A202803.P3604187922885688253

namespace A202803

/-- `A274974(n)%A098931(n)` -/
def P3604187922885688253.Spec : Prop :=
  ∀ n, P3604187922885688253.a n = A202803 n

end A202803

/-! ## A202803.P15560029964241421328

`A191745(n)%A381390(n)`
-/

namespace A202803.P15560029964241421328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191745 n) (A381390 n)

end

end A202803.P15560029964241421328

namespace A202803

/-- `A191745(n)%A381390(n)` -/
def P15560029964241421328.Spec : Prop :=
  ∀ n, P15560029964241421328.a n = A202803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15560029964241421328.correct : P15560029964241421328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P15560029964241421328.a, A202803.P8642129568802212468.a] [A191745, A191745.P10900827607197799470.a, A381390, A381390.P5706993922574982670.a]

end A202803

/-! ## A202803.P8740745916396295937

`lcm(A016861(n), A038608(n))`
-/

namespace A202803.P8740745916396295937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A016861 n) (A038608 n)

end

end A202803.P8740745916396295937

namespace A202803

/-- `lcm(A016861(n), A038608(n))` -/
def P8740745916396295937.Spec : Prop :=
  ∀ n, (P8740745916396295937.a n : ℤ) = A202803 n

end A202803

/-! ## A202803.P13335100935836413417

`A014641(n)%A069127(n+1)`
-/

namespace A202803.P13335100935836413417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014641 n) (A069127 (n + 1))

end

end A202803.P13335100935836413417

namespace A202803

/-- `A014641(n)%A069127(n+1)` -/
def P13335100935836413417.Spec : Prop :=
  ∀ n, P13335100935836413417.a n = A202803 n

end A202803

/-! ## A202803.P6695124756306502408

`A080860(n)%A079273(n+1)`
-/

namespace A202803.P6695124756306502408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080860 n) (A079273 (n + 1))

end

end A202803.P6695124756306502408

namespace A202803

/-- `A080860(n)%A079273(n+1)` -/
def P6695124756306502408.Spec : Prop :=
  ∀ n, P6695124756306502408.a n = A202803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6695124756306502408.correct : P6695124756306502408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202803] [A202803.P6695124756306502408.a, A202803.P8642129568802212468.a] [A079273, A079273.P5421003371963778323.a, A080860, A080860.P16619193845645420021.a]

end A202803

/-! ## A202803.P11821170474755140400

`A157870(n)%A069125(n+1)`
-/

namespace A202803.P11821170474755140400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157870 n) (A069125 (n + 1))

end

end A202803.P11821170474755140400

namespace A202803

/-- `A157870(n)%A069125(n+1)` -/
def P11821170474755140400.Spec : Prop :=
  ∀ n, P11821170474755140400.a n = A202803 n

end A202803

/-!
# A202804: a(n) = n*(6*n+4).

The programs for A202804, the canonical program `A202804.P11278304754932210698` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202804 has offset 0).

The definition of A202804 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(6*n+4)` (program `A202804.P11278304754932210698`, by `A202804.P11278304754932210698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A202804.P11278304754932210698

`n*(6*n+4)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202804

/-- `n*(6*n+4)` -/
def P11278304754932210698.Spec : Prop :=
  ∀ n, (P11278304754932210698.a n : ℤ) = A202804 n

theorem P11278304754932210698.correct : P11278304754932210698.Spec := by
  intro n
  simp only [A202804]

end A202804

/-! ## A202804.P12231309100352412800

`ogf((10x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A202804.P12231309100352412800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 2] [1, -3, 3, -1] n

end

end A202804.P12231309100352412800

namespace A202804

/-- `ogf((10x+2x^2)/(1-3x+3x^2-x^3))` -/
def P12231309100352412800.Spec : Prop :=
  ∀ n, P12231309100352412800.a n = A202804 n

/-- Found by the tactic `generating_function`. -/
theorem P12231309100352412800.correct : P12231309100352412800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A202804, Nat.add_sub_cancel, A202804.P12231309100352412800.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A202804

/-! ## A202804.P1588493301927889786

`A080859(n)-1`
-/

namespace A202804.P1588493301927889786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080859 n - 1

end

end A202804.P1588493301927889786

namespace A202804

/-- `A080859(n)-1` -/
def P1588493301927889786.Spec : Prop :=
  ∀ n, P1588493301927889786.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P1588493301927889786.correct : P1588493301927889786.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P1588493301927889786.a, A202804.P11278304754932210698.a, A080859, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P13736763084017092433

`A003154(n+1)-A005408(n)`
-/

namespace A202804.P13736763084017092433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003154 (n + 1) - A005408 n

end

end A202804.P13736763084017092433

namespace A202804

/-- `A003154(n+1)-A005408(n)` -/
def P13736763084017092433.Spec : Prop :=
  ∀ n, P13736763084017092433.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P13736763084017092433.correct : P13736763084017092433.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P13736763084017092433.a, A202804.P11278304754932210698.a, A003154, A003154.P12292724974289202885.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P18160831838415600258

`∑[12+a(n-1)]` with `a(0)=0, a(1)=10`
-/

namespace A202804.P18160831838415600258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 10] fun n f1 =>
  12 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202804.P18160831838415600258

namespace A202804

/-- `∑[12+a(n-1)]` -/
def P18160831838415600258.Spec : Prop :=
  ∀ n, (P18160831838415600258.a n : ℤ) = A202804 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18160831838415600258.correct : P18160831838415600258.Spec := by
  sequence_tactic Tactics.keepers_merged [A202804] [A202804.P18160831838415600258.f1, A202804.P18160831838415600258.a, A202804.P11278304754932210698.a] []

end A202804

/-! ## A202804.P17332550173809339464

`∑[ogf((10x+2x^2)/(1-2x+x^2))]`
-/

namespace A202804.P17332550173809339464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202804.P17332550173809339464

namespace A202804

/-- `∑[ogf((10x+2x^2)/(1-2x+x^2))]` -/
def P17332550173809339464.Spec : Prop :=
  ∀ n, P17332550173809339464.a n = A202804 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17332550173809339464.correct : P17332550173809339464.Spec := by
  sequence_tactic Tactics.keepers_merged [A202804] [A202804.P17332550173809339464.f1, A202804.P17332550173809339464.a, A202804.P11278304754932210698.a] []

end A202804

/-! ## A202804.P16937864817901068368

`2-∑[a(n-1)-12]` with `a(0)=2`
-/

namespace A202804.P16937864817901068368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202804.P16937864817901068368

namespace A202804

/-- `2-∑[a(n-1)-12]` -/
def P16937864817901068368.Spec : Prop :=
  ∀ n, P16937864817901068368.a n = A202804 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16937864817901068368.correct : P16937864817901068368.Spec := by
  sequence_tactic Tactics.keepers_merged [A202804] [A202804.P16937864817901068368.f1, A202804.P16937864817901068368.a, A202804.P11278304754932210698.a] []

end A202804

/-! ## A202804.P5364361821058781938

`Δ[n*(C(2*n, 2)-1)]`
-/

namespace A202804.P5364361821058781938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((Nat.choose (2 * n) 2 : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A202804.P5364361821058781938

namespace A202804

/-- `Δ[n*(C(2*n, 2)-1)]` -/
def P5364361821058781938.Spec : Prop :=
  ∀ n, P5364361821058781938.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P5364361821058781938.correct : P5364361821058781938.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P5364361821058781938.f1, A202804.P5364361821058781938.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P13994011308365138284

`Δ[(n-1)*lcm(n, Δ[n²])]`
-/

namespace A202804.P13994011308365138284
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Int.lcm (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A202804.P13994011308365138284

namespace A202804

/-- `Δ[(n-1)*lcm(n, Δ[n²])]` -/
def P13994011308365138284.Spec : Prop :=
  ∀ n, P13994011308365138284.a n = A202804 n

end A202804

/-! ## A202804.P2384967744809634977

`12*n-(2-a(n-1))` with `a(0)=0`
-/

namespace A202804.P2384967744809634977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (12 * n : ℤ) - (2 - a (n - 1))

end

end A202804.P2384967744809634977

namespace A202804

/-- `12*n-(2-a(n-1))` -/
def P2384967744809634977.Spec : Prop :=
  ∀ n, P2384967744809634977.a n = A202804 n

/-- Found by the tactic `induction_first_order`. -/
theorem P2384967744809634977.correct : P2384967744809634977.Spec := by
  intro n
  induction n with
  | zero => simp [A202804, A202804.P2384967744809634977.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A202804, Nat.add_sub_cancel, A202804.P2384967744809634977.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A202804

/-! ## A202804.P6142516449801458288

`Δ[lcm(n-1+n, n²)]-1`
-/

namespace A202804.P6142516449801458288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1 + (n : ℤ)) (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A202804.P6142516449801458288

namespace A202804

/-- `Δ[lcm(n-1+n, n²)]-1` -/
def P6142516449801458288.Spec : Prop :=
  ∀ n, P6142516449801458288.a n = A202804 n

end A202804

/-! ## A202804.P2231403907542313476

`Δ[C(n, 2)*Δ[n*2*n]]`
-/

namespace A202804.P2231403907542313476
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A202804.P2231403907542313476

namespace A202804

/-- `Δ[C(n, 2)*Δ[n*2*n]]` -/
def P2231403907542313476.Spec : Prop :=
  ∀ n, P2231403907542313476.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P2231403907542313476.correct : P2231403907542313476.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P2231403907542313476.f2, A202804.P2231403907542313476.f1, A202804.P2231403907542313476.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P17450754856150739191

`Δ[(n-1)*n*or(1, 2*n)]`
-/

namespace A202804.P17450754856150739191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (n * Nat.lor 1 (2 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A202804.P17450754856150739191

namespace A202804

/-- `Δ[(n-1)*n*or(1, 2*n)]` -/
def P17450754856150739191.Spec : Prop :=
  ∀ n, P17450754856150739191.a n = A202804 n

end A202804

/-! ## A202804.P4999254927227455874

`Δ[(n-1)*n*xor(1, 2*n)]`
-/

namespace A202804.P4999254927227455874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (n * Nat.xor 1 (2 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A202804.P4999254927227455874

namespace A202804

/-- `Δ[(n-1)*n*xor(1, 2*n)]` -/
def P4999254927227455874.Spec : Prop :=
  ∀ n, P4999254927227455874.a n = A202804 n

end A202804

/-! ## A202804.P17684782725981731712

`C(4*n, 2)-(n-3)*2*n`
-/

namespace A202804.P17684782725981731712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * n) 2 : ℤ) - ((n : ℤ) - 3) * (2 * n : ℤ)

end

end A202804.P17684782725981731712

namespace A202804

/-- `C(4*n, 2)-(n-3)*2*n` -/
def P17684782725981731712.Spec : Prop :=
  ∀ n, P17684782725981731712.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P17684782725981731712.correct : P17684782725981731712.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P17684782725981731712.a, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P6182238885305189592

`A195319(n)+n`
-/

namespace A202804.P6182238885305189592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195319 n + (n : ℤ)

end

end A202804.P6182238885305189592

namespace A202804

/-- `A195319(n)+n` -/
def P6182238885305189592.Spec : Prop :=
  ∀ n, P6182238885305189592.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P6182238885305189592.correct : P6182238885305189592.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P6182238885305189592.a, A202804.P11278304754932210698.a, A195319, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P9767191054154982115

`A211014(n)-n`
-/

namespace A202804.P9767191054154982115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211014 n - (n : ℤ)

end

end A202804.P9767191054154982115

namespace A202804

/-- `A211014(n)-n` -/
def P9767191054154982115.Spec : Prop :=
  ∀ n, P9767191054154982115.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P9767191054154982115.correct : P9767191054154982115.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P9767191054154982115.a, A202804.P11278304754932210698.a, A211014, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P15727981642652689148

`floor(A014641(n)/2)`
-/

namespace A202804.P15727981642652689148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A014641 n : ℚ) / 2⌋

end

end A202804.P15727981642652689148

namespace A202804

/-- `floor(A014641(n)/2)` -/
def P15727981642652689148.Spec : Prop :=
  ∀ n, P15727981642652689148.a n = A202804 n

end A202804

/-! ## A202804.P8767561402708027168

`A135705(n)+n²`
-/

namespace A202804.P8767561402708027168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135705 n + (n ^ 2 : ℤ)

end

end A202804.P8767561402708027168

namespace A202804

/-- `A135705(n)+n²` -/
def P8767561402708027168.Spec : Prop :=
  ∀ n, P8767561402708027168.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P8767561402708027168.correct : P8767561402708027168.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P8767561402708027168.a, A202804.P11278304754932210698.a, A135705, A135705.P9136998948891428335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A202804

/-! ## A202804.P15995711974113198899

`2*A270710(n)+2`
-/

namespace A202804.P15995711974113198899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270710 n + 2

end

end A202804.P15995711974113198899

namespace A202804

/-- `2*A270710(n)+2` -/
def P15995711974113198899.Spec : Prop :=
  ∀ n, P15995711974113198899.a n = A202804 n

/-- Found by the tactic `unfold_references`. -/
theorem P15995711974113198899.correct : P15995711974113198899.Spec := by
  intro n
  simp only [A202804, Nat.add_sub_cancel, A202804.P15995711974113198899.a, A202804.P11278304754932210698.a, A270710, A270710.P7193795266762276404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A202804

/-!
# A202805: a(n) is the largest k in an n_nacci(k) sequence (Fibonacci(k) for n=2, tribonacci(k) for n=3, etc.) such that n_nacci(k) >= 2^(k-n-1).

The programs for A202805, there is no canonical definition to state claims against.
-/

/-! ## A202805.P15621955762091626948

`A277828(n+3)+gcd(n, ∏{d}[n, #])`
-/

namespace A202805.P15621955762091626948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277828 (n + 3) + (Nat.gcd n (∏ d ∈ Nat.divisors (f1 n), d) : ℤ)

end

end A202805.P15621955762091626948

/-! ## A202805.P16863384655932028530

`A277828(n+3)+A028310(n)`
-/

namespace A202805.P16863384655932028530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277828 (n + 3) + A028310 n

end

end A202805.P16863384655932028530

/-! ## A202805.P18179851764773626904

`A277828(n+3)+A065033(2*n)`
-/

namespace A202805.P18179851764773626904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277828 (n + 3) + A065033 (2 * n)

end

end A202805.P18179851764773626904

/-! ## A202805.P5511236211333829701

`A277828(n+3)+A123108(2*n)`
-/

namespace A202805.P5511236211333829701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277828 (n + 3) + A123108 (2 * n)

end

end A202805.P5511236211333829701

/-! ## A202805.P12346160802133525517

`A277828(n+3)+A007318(A000124(n))`
-/

namespace A202805.P12346160802133525517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277828 (n + 3) + A007318 (A000124 n).toNat

end

end A202805.P12346160802133525517

/-!
# A202806: Number of n X n nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202806, there is no canonical definition to state claims against.
-/

/-! ## A202806.P2842459204755489717

`A202812(∑[4*n]+1)`
-/

namespace A202806.P2842459204755489717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A202806.P2842459204755489717

/-! ## A202806.P3294236938260099459

`record[gcd(A114327(n), A202812(n+1))]`
-/

namespace A202806.P3294236938260099459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A202812 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202806.P3294236938260099459

/-! ## A202806.P12006928266052834313

`record[A202812(n+1)*A203994(n+1)]`
-/

namespace A202806.P12006928266052834313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (n + 1) * A203994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202806.P12006928266052834313

/-!
# A202807: Number of n X 3 nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202807, the canonical program `A202807.P102181140856324346` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202807 has offset 1).

The definition of A202807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202807.P10340532005406728671

`ogf((1-x+11x^2-12x^3+6x^4-x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A202807.P10340532005406728671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 11, -12, 6, -1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A202807.P10340532005406728671

namespace A202807

/-- `ogf((1-x+11x^2-12x^3+6x^4-x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P10340532005406728671.Spec : Prop :=
  ∀ n, P10340532005406728671.a n = A202807 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10340532005406728671.correct : P10340532005406728671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A202807, Nat.add_sub_cancel, A202807.P10340532005406728671.a, A202807.P102181140856324346.f1, A202807.P102181140856324346.a, A033455, A033455.P14744786175115380768.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, 11, -12, 6, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 2, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A202807

/-! ## A202807.P102181140856324346

`∑[A033455(n+1)+1-(n+1)²]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202807

/-- `∑[A033455(n+1)+1-(n+1)²]` -/
def P102181140856324346.Spec : Prop :=
  ∀ n, P102181140856324346.a n = A202807 (n + 1)

theorem P102181140856324346.correct : P102181140856324346.Spec := by
  intro n
  simp only [A202807, Nat.add_sub_cancel]

end A202807

/-! ## A202807.P6567563791919705559

`A101338(n)+∑[∑[A033488(n)]]`
-/

namespace A202807.P6567563791919705559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033488 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101338 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202807.P6567563791919705559

namespace A202807

/-- `A101338(n)+∑[∑[A033488(n)]]` -/
def P6567563791919705559.Spec : Prop :=
  ∀ n, P6567563791919705559.a n = A202807 (n + 1)

end A202807

/-! ## A202807.P2129478067480391724

`∑[A033455(n+1)+1]-A000330(n+1)`
-/

namespace A202807.P2129478067480391724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033455 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000330 (n + 1)

end

end A202807.P2129478067480391724

namespace A202807

/-- `∑[A033455(n+1)+1]-A000330(n+1)` -/
def P2129478067480391724.Spec : Prop :=
  ∀ n, P2129478067480391724.a n = A202807 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2129478067480391724.correct : P2129478067480391724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202807] [A202807.P2129478067480391724.f1, A202807.P2129478067480391724.a, A202807.P102181140856324346.f1, A202807.P102181140856324346.a] [A000330, A000330.P6574240937923917945.a, A033455, A033455.P14744786175115380768.a]

end A202807

/-! ## A202807.P13207877676185584360

`∑[Δ[A259181(n)]-A005563(n)]`
-/

namespace A202807.P13207877676185584360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202807.P13207877676185584360

namespace A202807

/-- `∑[Δ[A259181(n)]-A005563(n)]` -/
def P13207877676185584360.Spec : Prop :=
  ∀ n, P13207877676185584360.a n = A202807 (n + 1)

end A202807

/-! ## A202807.P10111188477381717891

`A259181(n+1)-∑[A005563(n)]`
-/

namespace A202807.P10111188477381717891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202807.P10111188477381717891

namespace A202807

/-- `A259181(n+1)-∑[A005563(n)]` -/
def P10111188477381717891.Spec : Prop :=
  ∀ n, P10111188477381717891.a n = A202807 (n + 1)

end A202807

/-! ## A202807.P8859920830451835497

`A259181(n+1)+1-A047732(n)`
-/

namespace A202807.P8859920830451835497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 (n + 1) + (1 - A047732 n)

end

end A202807.P8859920830451835497

namespace A202807

/-- `A259181(n+1)+1-A047732(n)` -/
def P8859920830451835497.Spec : Prop :=
  ∀ n, P8859920830451835497.a n = A202807 (n + 1)

end A202807

/-! ## A202807.P16621486680523416278

`∑[A258837(n+1)+A033455(n+1)]`
-/

namespace A202807.P16621486680523416278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258837 (n + 1) + A033455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202807.P16621486680523416278

namespace A202807

/-- `∑[A258837(n+1)+A033455(n+1)]` -/
def P16621486680523416278.Spec : Prop :=
  ∀ n, P16621486680523416278.a n = A202807 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16621486680523416278.correct : P16621486680523416278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202807] [A202807.P16621486680523416278.f1, A202807.P16621486680523416278.a, A202807.P102181140856324346.f1, A202807.P102181140856324346.a] [A033455, A033455.P14744786175115380768.a, A258837, A258837.P16350684666179390251.a]

end A202807

/-! ## A202807.P2176760526095536580

`A259181(n+1)+n+1-A000330(n+1)`
-/

namespace A202807.P2176760526095536580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 (n + 1) + ((n + 1 : ℤ) - A000330 (n + 1))

end

end A202807.P2176760526095536580

namespace A202807

/-- `A259181(n+1)+n+1-A000330(n+1)` -/
def P2176760526095536580.Spec : Prop :=
  ∀ n, P2176760526095536580.a n = A202807 (n + 1)

end A202807

/-!
# A202808: Number of n X 4 nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202808, there is no canonical definition to state claims against.
-/

/-! ## A202808.P2737951489176334955

`A202812(A374004(n+1))`
-/

namespace A202808.P2737951489176334955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (A374004 (n + 1)).toNat

end

end A202808.P2737951489176334955

/-! ## A202808.P6828465974894698296

`A202812(A141214(n+1))`
-/

namespace A202808.P6828465974894698296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (A141214 (n + 1)).toNat

end

end A202808.P6828465974894698296

/-!
# A202809: Number of nX5 nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202809, there is no canonical definition to state claims against.
-/

/-! ## A202809.P12722082939762897650

`A202812(A374005(n+1))`
-/

namespace A202809.P12722082939762897650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (A374005 (n + 1)).toNat

end

end A202809.P12722082939762897650

/-!
# A202810: Number of nX6 nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202810, there is no canonical definition to state claims against.
-/

/-! ## A202810.P7690542780466131406

`A202812(A374007(n+1))`
-/

namespace A202810.P7690542780466131406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (A374007 (n + 1)).toNat

end

end A202810.P7690542780466131406

/-!
# A202811: Number of nX7 nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202811, there is no canonical definition to state claims against.
-/

/-! ## A202811.P9627911524133397778

`A202812(A374008(n+1))`
-/

namespace A202811.P9627911524133397778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202812 (A374008 (n + 1)).toNat

end

end A202811.P9627911524133397778

/-!
# A202812: T(n,k) = Number of n X k nonnegative integer arrays with each row and column increasing from zero by 0, 1 or 2.

The programs for A202812, there is no canonical definition to state claims against.
-/

/-! ## A202812.P15428784142438161258

`A048263(A171229(n))`
-/

namespace A202812.P15428784142438161258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048263 (A171229 n).toNat

end

end A202812.P15428784142438161258

/-! ## A202812.P18380151914194524829

`A018744(A382448(n))`
-/

namespace A202812.P18380151914194524829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018744 (A382448 n).toNat

end

end A202812.P18380151914194524829

/-! ## A202812.P5169346668892182687

`A240199(A184173(n))`
-/

namespace A202812.P5169346668892182687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240199 (A184173 n).toNat

end

end A202812.P5169346668892182687

/-! ## A202812.P17919251389071486435

`A063542(A028657(n)+4)`
-/

namespace A202812.P17919251389071486435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063542 (A028657 n + 4).toNat

end

end A202812.P17919251389071486435

/-! ## A202812.P2782013714800294616

`A100862(n)+A090702(A174545(n))`
-/

namespace A202812.P2782013714800294616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100862 n + A090702 (A174545 n).toNat

end

end A202812.P2782013714800294616

/-!
# A202814: Moments of the quadratic coefficient of the characteristic polynomial of a random matrix in U(1) X U(1) (embedded in USp(4)).

The programs for A202814, the canonical program `A202814.P13881404408736829965` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202814 has offset 0).

The definition of A202814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202814.P13881404408736829965

`∑{#}[n, C(n, 2*#)*C(2*#, #)²*2^(n-2*#)]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202814

/-- `∑{#}[n, C(n, 2*#)*C(2*#, #)²*2^(n-2*#)]` -/
def P13881404408736829965.Spec : Prop :=
  ∀ n, P13881404408736829965.a n = (A202814 n : ℚ)

end A202814

/-! ## A202814.P3410314068101936396

`∑{#}[n, C(n, #)*A201805(#)]`
-/

namespace A202814.P3410314068101936396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A201805 k

end

end A202814.P3410314068101936396

namespace A202814

/-- `∑{#}[n, C(n, #)*A201805(#)]` -/
def P3410314068101936396.Spec : Prop :=
  ∀ n, P3410314068101936396.a n = A202814 n

end A202814

/-!
# A202815: The right-hand half-triangle of A185356 (or A202690).

The programs for A202815, there is no canonical definition to state claims against.
-/

/-! ## A202815.P12790614928840031945

`A185356(eq[1, floor(2*sqrt(n))%2])`
-/

namespace A202815.P12790614928840031945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n : ℝ)⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185356 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A202815.P12790614928840031945

/-! ## A202815.P12647243610310798421

`A202690(C(comp[∑[n]]-n, 2)+n+1)`
-/

namespace A202815.P12647243610310798421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202690 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n + 1)

end

end A202815.P12647243610310798421

/-! ## A202815.P17225439563909490291

`A202819(n+1)+A202817(n+1)`
-/

namespace A202815.P17225439563909490291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202819 (n + 1) + A202817 (n + 1)

end

end A202815.P17225439563909490291

/-!
# A202816: The left-hand half-triangle of A185356 (or A202690).

The programs for A202816, there is no canonical definition to state claims against.
-/

/-! ## A202816.P477823862849138357

`A202690(A171175(2*(n+1)))`
-/

namespace A202816.P477823862849138357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202690 (A171175 (2 * (n + 1))).toNat

end

end A202816.P477823862849138357

/-! ## A202816.P1209139725918445321

`A185356(A099375(n)+A061885(n))`
-/

namespace A202816.P1209139725918445321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185356 (A099375 n + A061885 n).toNat

end

end A202816.P1209139725918445321

/-! ## A202816.P3589304126924040369

`A202820(n+1)+A202818(n+1)`
-/

namespace A202816.P3589304126924040369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202820 (n + 1) + A202818 (n + 1)

end

end A202816.P3589304126924040369

/-!
# A202817: The right-hand half-triangle of A202691.

The programs for A202817, there is no canonical definition to state claims against.
-/

/-! ## A202817.P10505329409188420032

`A256665(∑[2*n]%comp[∑[n]])`
-/

namespace A202817.P10505329409188420032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256665 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A202817.P10505329409188420032

/-! ## A202817.P17341272171960223040

`A202691(C(comp[∑[n]]-n, 2)+1+n)`
-/

namespace A202817.P17341272171960223040
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202691 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + 1 + n)

end

end A202817.P17341272171960223040

/-! ## A202817.P2861028415882889679

`A202815(n+1)-A202819(n+1)`
-/

namespace A202817.P2861028415882889679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202815 (n + 1) - A202819 (n + 1)

end

end A202817.P2861028415882889679

/-!
# A202818: The left-hand half-triangle of A202691.

The programs for A202818, there is no canonical definition to state claims against.
-/

/-! ## A202818.P2878958879828239851

`abs(A256679(n))`
-/

namespace A202818.P2878958879828239851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A256679 n|

end

end A202818.P2878958879828239851

/-! ## A202818.P4536432988977939366

`A056926(A256679(n)²)`
-/

namespace A202818.P4536432988977939366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A256679 n ^ 2).toNat

end

end A202818.P4536432988977939366

/-! ## A202818.P12687619115962108216

`gcd(A000038(n), A256679(n))`
-/

namespace A202818.P12687619115962108216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A256679 n)

end

end A202818.P12687619115962108216

/-! ## A202818.P4473051190454931927

`lcm(A008327(n), A256679(n))`
-/

namespace A202818.P4473051190454931927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008327 n) (A256679 n)

end

end A202818.P4473051190454931927

/-! ## A202818.P15621588539733981066

`∑{d}[A256679(n), A000010(#)]`
-/

namespace A202818.P15621588539733981066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256679 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A202818.P15621588539733981066

/-!
# A202819: The right-hand half-triangle of A202704.

The programs for A202819, there is no canonical definition to state claims against.
-/

/-! ## A202819.P3847965794238833591

`A202704(C(comp[∑[n]]-n, 2)+1+n)`
-/

namespace A202819.P3847965794238833591
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202704 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + 1 + n)

end

end A202819.P3847965794238833591

/-!
# A202820: The left-hand half-triangle of A202704.

The programs for A202820, there is no canonical definition to state claims against.
-/

/-! ## A202820.P6846998838646399139

`A202704(A171175(2*(n+1)))`
-/

namespace A202820.P6846998838646399139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202704 (A171175 (2 * (n + 1))).toNat

end

end A202820.P6846998838646399139

/-! ## A202820.P12080641856500559465

`A202816(n+1)-abs(A256679(n))`
-/

namespace A202820.P12080641856500559465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202816 (n + 1) - |A256679 n|

end

end A202820.P12080641856500559465

/-! ## A202820.P4504362944174420162

`A202816(n+1)-A202818(n+1)`
-/

namespace A202820.P4504362944174420162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202816 (n + 1) - A202818 (n + 1)

end

end A202820.P4504362944174420162

/-! ## A202820.P5730421670774205252

`A202816(n+1)-∑{d}[A256679(n), A000010(#)]`
-/

namespace A202820.P5730421670774205252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256679 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202816 (n + 1) - ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A202820.P5730421670774205252

/-!
# A202821: Position of 6^n among 3-smooth numbers A003586.

The programs for A202821, there is no canonical definition to state claims against.
-/

/-! ## A202821.P13967179263564625552

`A247714(∑[4*n])`
-/

namespace A202821.P13967179263564625552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247714 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A202821.P13967179263564625552

/-! ## A202821.P14409218811654443186

`A255975((n+1)²+n²)`
-/

namespace A202821.P14409218811654443186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255975 ((n + 1) ^ 2 + n ^ 2)

end

end A202821.P14409218811654443186

/-!
# A202822: Numbers of the form 3*(x^2 + xy + y^2 + x + y) + 1 where x and y are integers.

The programs for A202822, the canonical program `A202822.P8406521791768772267` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202822 has offset 1).

The definition of A202822 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6444 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202822.P15671461950872747742

`filter[1+n*3, A353816(#)]`
-/

namespace A202822.P15671461950872747742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n * 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j) = 1) n)

end

end A202822.P15671461950872747742

namespace A202822

/-- `filter[1+n*3, A353816(#)]` -/
def P15671461950872747742.Spec : Prop :=
  ∀ n, (P15671461950872747742.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P5283694758582079037

`filter[A243175(n+2), A187074(#)]`
-/

namespace A202822.P5283694758582079037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A202822.P5283694758582079037

namespace A202822

/-- `filter[A243175(n+2), A187074(#)]` -/
def P5283694758582079037.Spec : Prop :=
  ∀ n, P5283694758582079037.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P16649431135339082729

`filter[A243175(n+2), A373155(#)]`
-/

namespace A202822.P16649431135339082729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373155 (f1 j).toNat = 1) n)

end

end A202822.P16649431135339082729

namespace A202822

/-- `filter[A243175(n+2), A373155(#)]` -/
def P16649431135339082729.Spec : Prop :=
  ∀ n, P16649431135339082729.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P14099238119120090979

`∩[1+3*n, A003136(n+1)]`
-/

namespace A202822.P14099238119120090979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P14099238119120090979

namespace A202822

/-- `∩[1+3*n, A003136(n+1)]` -/
def P14099238119120090979.Spec : Prop :=
  ∀ n, (P14099238119120090979.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P8406521791768772267

`filter[A003136(n+2), A187074(#)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A202822

/-- `filter[A003136(n+2), A187074(#)]` -/
def P8406521791768772267.Spec : Prop :=
  ∀ n, P8406521791768772267.a n = A202822 (n + 1)

theorem P8406521791768772267.correct : P8406521791768772267.Spec := by
  intro n
  simp only [A202822, Nat.add_sub_cancel]

end A202822

/-! ## A202822.P5062775649343337948

`filter[A003136(n+2), A373155(#)]`
-/

namespace A202822.P5062775649343337948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373155 (f1 j).toNat = 1) n)

end

end A202822.P5062775649343337948

namespace A202822

/-- `filter[A003136(n+2), A373155(#)]` -/
def P5062775649343337948.Spec : Prop :=
  ∀ n, P5062775649343337948.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P5488541860378175653

`A003136(eq[1, gcd(3, A003136(n+1))]+1)`
-/

namespace A202822.P5488541860378175653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A003136 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A202822.P5488541860378175653

namespace A202822

/-- `A003136(eq[1, gcd(3, A003136(n+1))]+1)` -/
def P5488541860378175653.Spec : Prop :=
  ∀ n, P5488541860378175653.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P10682540668912034299

`∩[A003136(n+1), A084089(n+1)]`
-/

namespace A202822.P10682540668912034299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P10682540668912034299

namespace A202822

/-- `∩[A003136(n+1), A084089(n+1)]` -/
def P10682540668912034299.Spec : Prop :=
  ∀ n, (P10682540668912034299.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P4545824119552944046

`filter[A035246(n+1), A373155(#)]`
-/

namespace A202822.P4545824119552944046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035246 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373155 (f1 j).toNat = 1) n)

end

end A202822.P4545824119552944046

namespace A202822

/-- `filter[A035246(n+1), A373155(#)]` -/
def P4545824119552944046.Spec : Prop :=
  ∀ n, P4545824119552944046.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P16659137968179843900

`∩[A035246(n+1), A084089(n+1)]`
-/

namespace A202822.P16659137968179843900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P16659137968179843900

namespace A202822

/-- `∩[A035246(n+1), A084089(n+1)]` -/
def P16659137968179843900.Spec : Prop :=
  ∀ n, (P16659137968179843900.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P15641944541362512708

`1+3*lt[0, A005882(n)]`
-/

namespace A202822.P15641944541362512708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005882 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A202822.P15641944541362512708

namespace A202822

/-- `1+3*lt[0, A005882(n)]` -/
def P15641944541362512708.Spec : Prop :=
  ∀ n, (P15641944541362512708.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P6001747681746653086

`3*lt[0, A000731(n)²]+1`
-/

namespace A202822.P6001747681746653086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000731 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A202822.P6001747681746653086

namespace A202822

/-- `3*lt[0, A000731(n)²]+1` -/
def P6001747681746653086.Spec : Prop :=
  ∀ n, (P6001747681746653086.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P4815567701364532342

`A016777(A267137(n+1))`
-/

namespace A202822.P4815567701364532342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A267137 (n + 1)).toNat

end

end A202822.P4815567701364532342

namespace A202822

/-- `A016777(A267137(n+1))` -/
def P4815567701364532342.Spec : Prop :=
  ∀ n, P4815567701364532342.a n = A202822 (n + 1)

end A202822

/-! ## A202822.P5457397666787425737

`∩[A003136(n+1), A016777(n)]`
-/

namespace A202822.P5457397666787425737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P5457397666787425737

namespace A202822

/-- `∩[A003136(n+1), A016777(n)]` -/
def P5457397666787425737.Spec : Prop :=
  ∀ n, (P5457397666787425737.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P9654685970912030669

`∩[A035246(n+1), A016777(n)]`
-/

namespace A202822.P9654685970912030669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P9654685970912030669

namespace A202822

/-- `∩[A035246(n+1), A016777(n)]` -/
def P9654685970912030669.Spec : Prop :=
  ∀ n, (P9654685970912030669.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P3268645693774735342

`∩[A243175(n+1), A016777(n)]`
-/

namespace A202822.P3268645693774735342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243175 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P3268645693774735342

namespace A202822

/-- `∩[A243175(n+1), A016777(n)]` -/
def P3268645693774735342.Spec : Prop :=
  ∀ n, (P3268645693774735342.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P722965556902100259

`∩[A003136(n+1), A033627(n+1)]`
-/

namespace A202822.P722965556902100259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P722965556902100259

namespace A202822

/-- `∩[A003136(n+1), A033627(n+1)]` -/
def P722965556902100259.Spec : Prop :=
  ∀ n, (P722965556902100259.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P13549174324719866844

`∩[A003136(n+1), A084087(n+1)]`
-/

namespace A202822.P13549174324719866844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P13549174324719866844

namespace A202822

/-- `∩[A003136(n+1), A084087(n+1)]` -/
def P13549174324719866844.Spec : Prop :=
  ∀ n, (P13549174324719866844.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P5129527944044897117

`∩[A035246(n+1), A084087(n+1)]`
-/

namespace A202822.P5129527944044897117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A202822.P5129527944044897117

namespace A202822

/-- `∩[A035246(n+1), A084087(n+1)]` -/
def P5129527944044897117.Spec : Prop :=
  ∀ n, (P5129527944044897117.a n : ℤ) = A202822 (n + 1)

end A202822

/-! ## A202822.P11566761991631689090

`eq[A010125(n), A353816(n)]`
-/

namespace A202822.P11566761991631689090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010125 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A202822.P11566761991631689090

namespace A202822

/-- `eq[A010125(n), A353816(n)]` -/
def P11566761991631689090.Spec : Prop :=
  ∀ n, (P11566761991631689090.a n : ℤ) = A202822 (n + 1)

end A202822

/-!
# A202823: Numbers n such that A004001(n) = A005185(n), where A004001 = Hofstadter-Conway $10000 sequence and A005185 = Hofstadter Q-sequence.

The programs for A202823, there is no canonical definition to state claims against.
-/

/-! ## A202823.P2589597770601642240

`record[gcd(A000027(n+1), A284019(n+1))]`
-/

namespace A202823.P2589597770601642240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A284019 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202823.P2589597770601642240

/-! ## A202823.P2354539704090663165

`eq[0, A284019(n+1)]+1`
-/

namespace A202823.P2354539704090663165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284019 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A202823.P2354539704090663165

/-! ## A202823.P1587984144055125917

`record[(n+1)/A286569(n+1)]`
-/

namespace A202823.P1587984144055125917
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A286569 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202823.P1587984144055125917

/-! ## A202823.P16731611462005646986

`record[gcd(n+1, A284606(n+1))]`
-/

namespace A202823.P16731611462005646986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A284606 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202823.P16731611462005646986

/-! ## A202823.P16811776297847698529

`eq[A004001(n+1), A005185(n+1)]+1`
-/

namespace A202823.P16811776297847698529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A202823.P16811776297847698529

/-!
# A202824: Expansion of e.g.f.: exp( (1+x)^4 - 1 ).

The programs for A202824, there is no canonical definition to state claims against.
-/

/-! ## A202824.P7499585138567786174

`record[A294042(A052905(n))]`
-/

namespace A202824.P7499585138567786174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A052905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202824.P7499585138567786174

/-! ## A202824.P5655532005663209770

`A294042(A052905(n+2))`
-/

namespace A202824.P5655532005663209770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A052905 (n + 2)).toNat

end

end A202824.P5655532005663209770

/-! ## A202824.P15116436313111676600

`record[A294042(A055999(n)+1)]`
-/

namespace A202824.P15116436313111676600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A055999 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202824.P15116436313111676600

/-! ## A202824.P8348832061783841840

`record[A294042(abs(A046691(n))-1)]`
-/

namespace A202824.P8348832061783841840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (|A046691 n| - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202824.P8348832061783841840

/-! ## A202824.P2384946290723530069

`record[A294042(A046691(n+1)-1)]`
-/

namespace A202824.P2384946290723530069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A046691 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202824.P2384946290723530069

/-!
# A202825: Expansion of e.g.f.: exp( (1+x)^5 - 1 ).

The programs for A202825, there is no canonical definition to state claims against.
-/

/-! ## A202825.P13281709026237774489

`record[A294042(∑[n+4])]`
-/

namespace A202825.P13281709026237774489
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202825.P13281709026237774489

/-! ## A202825.P9528394290751553401

`A294042(A055999(n+3))`
-/

namespace A202825.P9528394290751553401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A055999 (n + 3)).toNat

end

end A202825.P9528394290751553401

/-!
# A202826: E.g.f.: exp( 1/(1-x)^3 - 1 ).

The programs for A202826, there is no canonical definition to state claims against.
-/

/-! ## A202826.P10273742373698291785

`A294046(∑[n+3]+n+3)`
-/

namespace A202826.P10273742373698291785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294046 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A202826.P10273742373698291785

/-! ## A202826.P17851803214236723210

`record[A294046(abs(A046691(n)))]`
-/

namespace A202826.P17851803214236723210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294046 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202826.P17851803214236723210

/-! ## A202826.P9460428210844147347

`record[A294046(A027379(n)-1)]`
-/

namespace A202826.P9460428210844147347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294046 (A027379 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202826.P9460428210844147347

/-! ## A202826.P4142865592777152611

`record[A294046(A046691(n)%A320696(n))]`
-/

namespace A202826.P4142865592777152611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294046 (Int.tmod (A046691 n) (A320696 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202826.P4142865592777152611

/-!
# A202827: Expansion of e.g.f.: exp(4*x/(1-x)) / sqrt(1-x^2).

The programs for A202827, the canonical program `A202827.P12679412167005264867` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202827 has offset 0).

The definition of A202827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202827.P12679412167005264867

`A005425(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202827

/-- `A005425(n)²` -/
def P12679412167005264867.Spec : Prop :=
  ∀ n, P12679412167005264867.a n = A202827 n

theorem P12679412167005264867.correct : P12679412167005264867.Spec := by
  intro n
  simp only [A202827]

end A202827

/-! ## A202827.P17507258053762783586

`∏[(n-1)/a(n-1)+2]²` with `a(0)=1`
-/

namespace A202827.P17507258053762783586
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202827.P17507258053762783586

namespace A202827

/-- `∏[(n-1)/a(n-1)+2]²` -/
def P17507258053762783586.Spec : Prop :=
  ∀ n, P17507258053762783586.a n = (A202827 n : ℚ)

end A202827

/-! ## A202827.P4035164465898258213

`∏[(n-1)/a(n-1)+2]^2` with `a(0)=1`
-/

namespace A202827.P4035164465898258213
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202827.P4035164465898258213

namespace A202827

/-- `∏[(n-1)/a(n-1)+2]^2` -/
def P4035164465898258213.Spec : Prop :=
  ∀ n, P4035164465898258213.a n = (A202827 n : ℚ)

end A202827

/-! ## A202827.P2269806586035519188

`∏[(n-1)/a(n-1)+2]*∏[(n-1)/a(n-1)+2]` with `a(0)=1`
-/

namespace A202827.P2269806586035519188
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 2

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  ((n : ℤ) - 1 : ℚ) / f2 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A202827.P2269806586035519188

namespace A202827

/-- `∏[(n-1)/a(n-1)+2]*∏[(n-1)/a(n-1)+2]` -/
def P2269806586035519188.Spec : Prop :=
  ∀ n, P2269806586035519188.a n = (A202827 n : ℚ)

end A202827

/-! ## A202827.P10793442402080286437

`∑[A238803(n)]²`
-/

namespace A202827.P10793442402080286437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202827.P10793442402080286437

namespace A202827

/-- `∑[A238803(n)]²` -/
def P10793442402080286437.Spec : Prop :=
  ∀ n, P10793442402080286437.a n = A202827 n

end A202827

/-! ## A202827.P12659707702405067424

`A398997(∑[n])²`
-/

namespace A202827.P12659707702405067424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398997 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202827.P12659707702405067424

namespace A202827

/-- `A398997(∑[n])²` -/
def P12659707702405067424.Spec : Prop :=
  ∀ n, P12659707702405067424.a n = A202827 n

end A202827

/-! ## A202827.P15301317260839151671

`record[A398997(n)²]`
-/

namespace A202827.P15301317260839151671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398997 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202827.P15301317260839151671

namespace A202827

/-- `record[A398997(n)²]` -/
def P15301317260839151671.Spec : Prop :=
  ∀ n, P15301317260839151671.a n = A202827 n

end A202827

/-! ## A202827.P13302035892021178436

`A086363(∑[n]+n)²`
-/

namespace A202827.P13302035892021178436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086363 (∑ j ∈ Finset.range (n + 1), f1 j + n) ^ 2

end

end A202827.P13302035892021178436

namespace A202827

/-- `A086363(∑[n]+n)²` -/
def P13302035892021178436.Spec : Prop :=
  ∀ n, P13302035892021178436.a n = A202827 n

end A202827

/-! ## A202827.P9063030436750410925

`(A027412(n+1)/2)²`
-/

namespace A202827.P9063030436750410925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A027412 (n + 1) : ℚ) / 2) ^ 2

end

end A202827.P9063030436750410925

namespace A202827

/-- `(A027412(n+1)/2)²` -/
def P9063030436750410925.Spec : Prop :=
  ∀ n, P9063030436750410925.a n = (A202827 n : ℚ)

end A202827

/-! ## A202827.P12361830591744631166

`(Δ[A238803(n+1)]/(n+2))²`
-/

namespace A202827.P12361830591744631166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238803 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n : ℚ) / (n + 2 : ℚ)) ^ 2

end

end A202827.P12361830591744631166

namespace A202827

/-- `(Δ[A238803(n+1)]/(n+2))²` -/
def P12361830591744631166.Spec : Prop :=
  ∀ n, P12361830591744631166.a n = (A202827 n : ℚ)

end A202827

/-!
# A202828: Expansion of e.g.f.: exp(4*x/(1-2*x)) / sqrt(1-4*x^2).

The programs for A202828, the canonical program `A202828.P9482979765000296979` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202828 has offset 0).

The definition of A202828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202828.P9482979765000296979

`A000898(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202828

/-- `A000898(n)²` -/
def P9482979765000296979.Spec : Prop :=
  ∀ n, P9482979765000296979.a n = A202828 n

theorem P9482979765000296979.correct : P9482979765000296979.Spec := by
  intro n
  simp only [A202828]

end A202828

/-! ## A202828.P9350225165085209952

`2^n*A277378(n)`
-/

namespace A202828.P9350225165085209952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A277378 n

end

end A202828.P9350225165085209952

namespace A202828

/-- `2^n*A277378(n)` -/
def P9350225165085209952.Spec : Prop :=
  ∀ n, P9350225165085209952.a n = A202828 n

end A202828

/-! ## A202828.P17294614506898501406

`∑{#}[floor(n/2), 2^(n-2*#)*C(n, 2*#)*(2*#)!/#!]²`
-/

namespace A202828.P17294614506898501406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (Nat.choose n (2 * k) : ℚ) * (Nat.factorial (2 * k) : ℚ) / (Nat.factorial k : ℚ)) ^ 2

end

end A202828.P17294614506898501406

namespace A202828

/-- `∑{#}[floor(n/2), 2^(n-2*#)*C(n, 2*#)*(2*#)!/#!]²` -/
def P17294614506898501406.Spec : Prop :=
  ∀ n, P17294614506898501406.a n = (A202828 n : ℚ)

end A202828

/-! ## A202828.P18395889513015057958

`A123071(2*n)`
-/

namespace A202828.P18395889513015057958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123071 (2 * n)

end

end A202828.P18395889513015057958

namespace A202828

/-- `A123071(2*n)` -/
def P18395889513015057958.Spec : Prop :=
  ∀ n, P18395889513015057958.a n = A202828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18395889513015057958.correct : P18395889513015057958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202828] [A202828.P18395889513015057958.a, A202828.P9482979765000296979.a] [A000898, A000898.P7671676320348687094.a, A123071, A123071.P2569468547130246585.a, A135401, A135401.P14093664586731084065.a]

end A202828

/-! ## A202828.P8018225585388531420

`A135401(2*n)²`
-/

namespace A202828.P8018225585388531420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135401 (2 * n) ^ 2

end

end A202828.P8018225585388531420

namespace A202828

/-- `A135401(2*n)²` -/
def P8018225585388531420.Spec : Prop :=
  ∀ n, P8018225585388531420.a n = A202828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8018225585388531420.correct : P8018225585388531420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A202828] [A202828.P8018225585388531420.a, A202828.P9482979765000296979.a] [A000898, A000898.P7671676320348687094.a, A135401, A135401.P14093664586731084065.a]

end A202828

/-! ## A202828.P852688036603360382

`A294042(∑[n+3])²`
-/

namespace A202828.P852688036603360382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202828.P852688036603360382

namespace A202828

/-- `A294042(∑[n+3])²` -/
def P852688036603360382.Spec : Prop :=
  ∀ n, P852688036603360382.a n = A202828 n

end A202828

/-! ## A202828.P7469167196491153769

`record[A135401(A028242(n))²]`
-/

namespace A202828.P7469167196491153769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135401 (A028242 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202828.P7469167196491153769

namespace A202828

/-- `record[A135401(A028242(n))²]` -/
def P7469167196491153769.Spec : Prop :=
  ∀ n, P7469167196491153769.a n = A202828 n

end A202828

/-! ## A202828.P8619087696690497569

`record[A135401(A141310(n))²]`
-/

namespace A202828.P8619087696690497569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135401 (A141310 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202828.P8619087696690497569

namespace A202828

/-- `record[A135401(A141310(n))²]` -/
def P8619087696690497569.Spec : Prop :=
  ∀ n, P8619087696690497569.a n = A202828 n

end A202828

/-! ## A202828.P4052968729228807295

`(A060546(n)*A242818(n))²`
-/

namespace A202828.P4052968729228807295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060546 n * A242818 n) ^ 2

end

end A202828.P4052968729228807295

namespace A202828

/-- `(A060546(n)*A242818(n))²` -/
def P4052968729228807295.Spec : Prop :=
  ∀ n, P4052968729228807295.a n = A202828 n

end A202828

/-! ## A202828.P12086879808808836915

`lcm(A000902(n), A060546(n))²`
-/

namespace A202828.P12086879808808836915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000902 n) (A060546 n) ^ 2

end

end A202828.P12086879808808836915

namespace A202828

/-- `lcm(A000902(n), A060546(n))²` -/
def P12086879808808836915.Spec : Prop :=
  ∀ n, (P12086879808808836915.a n : ℤ) = A202828 n

end A202828

/-!
# A202829: Expansion of e.g.f.: exp(4*x/(1-3*x)) / sqrt(1-9*x^2).

The programs for A202829, the canonical program `A202829.P12629825750650194539` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202829 has offset 0).

The definition of A202829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202829.P12629825750650194539

`A202830(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202829

/-- `A202830(n)²` -/
def P12629825750650194539.Spec : Prop :=
  ∀ n, P12629825750650194539.a n = A202829 n

theorem P12629825750650194539.correct : P12629825750650194539.Spec := by
  intro n
  simp only [A202829]

end A202829

/-! ## A202829.P2083356637913883496

`A202830(n)^A020639(A000123(n))`
-/

namespace A202829.P2083356637913883496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A020639 (A000123 n).toNat : ℤ)

end

end A202829.P2083356637913883496

namespace A202829

/-- `A202830(n)^A020639(A000123(n))` -/
def P2083356637913883496.Spec : Prop :=
  ∀ n, P2083356637913883496.a n = (A202829 n : ℚ)

end A202829

/-! ## A202829.P2952834963723230616

`A202830(n)^A020639(A001316(n))`
-/

namespace A202829.P2952834963723230616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A020639 (A001316 n).toNat : ℤ)

end

end A202829.P2952834963723230616

namespace A202829

/-- `A202830(n)^A020639(A001316(n))` -/
def P2952834963723230616.Spec : Prop :=
  ∀ n, P2952834963723230616.a n = (A202829 n : ℚ)

end A202829

/-! ## A202829.P12718071471258508529

`A202830(n)^A020639(A004277(n))`
-/

namespace A202829.P12718071471258508529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A020639 (A004277 n).toNat : ℤ)

end

end A202829.P12718071471258508529

namespace A202829

/-- `A202830(n)^A020639(A004277(n))` -/
def P12718071471258508529.Spec : Prop :=
  ∀ n, P12718071471258508529.a n = (A202829 n : ℚ)

end A202829

/-! ## A202829.P747945913059298174

`A202830(n)^A020639(A005901(n))`
-/

namespace A202829.P747945913059298174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A020639 (A005901 n).toNat : ℤ)

end

end A202829.P747945913059298174

namespace A202829

/-- `A202830(n)^A020639(A005901(n))` -/
def P747945913059298174.Spec : Prop :=
  ∀ n, P747945913059298174.a n = (A202829 n : ℚ)

end A202829

/-! ## A202829.P13563879792041432514

`A202830(n)^A020639(A008458(n))`
-/

namespace A202829.P13563879792041432514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A020639 (A008458 n).toNat : ℤ)

end

end A202829.P13563879792041432514

namespace A202829

/-- `A202830(n)^A020639(A008458(n))` -/
def P13563879792041432514.Spec : Prop :=
  ∀ n, P13563879792041432514.a n = (A202829 n : ℚ)

end A202829

/-! ## A202829.P1380139767914128644

`A202830(n)^A000005(A008578(n+1))`
-/

namespace A202829.P1380139767914128644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202830 n : ℚ) ^ (A000005 (A008578 (n + 1)).toNat : ℤ)

end

end A202829.P1380139767914128644

namespace A202829

/-- `A202830(n)^A000005(A008578(n+1))` -/
def P1380139767914128644.Spec : Prop :=
  ∀ n, P1380139767914128644.a n = (A202829 n : ℚ)

end A202829

/-!
# A202830: Expansion of e.g.f. exp(2*x + 3*x^2/2).

The programs for A202830, the canonical program `A202830.P10552220048264970361` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202830 has offset 0).

The definition of A202830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202830.P10552220048264970361

`2*a(n-1)+3*(n-1)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202830

/-- `2*a(n-1)+3*(n-1)*a(n-2)` -/
def P10552220048264970361.Spec : Prop :=
  ∀ n, P10552220048264970361.a n = A202830 n

theorem P10552220048264970361.correct : P10552220048264970361.Spec := by
  intro n
  simp only [A202830]

end A202830

/-! ## A202830.P15519048697466355840

`∑{#}[floor(n/2), 2^(n-3*#)*3^#*n!/((n-2*#)!*#!)]`
-/

namespace A202830.P15519048697466355840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (3 * k : ℤ) : ℤ) * (3 ^ k : ℚ) * (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * Nat.factorial k : ℚ)

end

end A202830.P15519048697466355840

namespace A202830

/-- `∑{#}[floor(n/2), 2^(n-3*#)*3^#*n!/((n-2*#)!*#!)]` -/
def P15519048697466355840.Spec : Prop :=
  ∀ n, P15519048697466355840.a n = (A202830 n : ℚ)

end A202830

/-! ## A202830.P8310468220822867839

`∑{#}[n, C(n, #)*A115327(#)]`
-/

namespace A202830.P8310468220822867839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A115327 k

end

end A202830.P8310468220822867839

namespace A202830

/-- `∑{#}[n, C(n, #)*A115327(#)]` -/
def P8310468220822867839.Spec : Prop :=
  ∀ n, P8310468220822867839.a n = A202830 n

end A202830

/-! ## A202830.P3763550465994516768

`∑{#}[n, (-1)^(n-#)*C(n, #)*A335819(#)]`
-/

namespace A202830.P3763550465994516768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A335819 k : ℚ)

end

end A202830.P3763550465994516768

namespace A202830

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A335819(#)]` -/
def P3763550465994516768.Spec : Prop :=
  ∀ n, P3763550465994516768.a n = (A202830 n : ℚ)

end A202830

/-! ## A202830.P14426027699672475570

`sqrt(A202829(n))`
-/

namespace A202830.P14426027699672475570
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A202829 n : ℝ)

end

end A202830.P14426027699672475570

namespace A202830

/-- `sqrt(A202829(n))` -/
def P14426027699672475570.Spec : Prop :=
  ∀ n, P14426027699672475570.a n = (A202830 n : ℝ)

end A202830

/-! ## A202830.P8516195123467359664

`root(A202829(n), A040000(n))`
-/

namespace A202830.P8516195123467359664
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202829 n : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A202830.P8516195123467359664

namespace A202830

/-- `root(A202829(n), A040000(n))` -/
def P8516195123467359664.Spec : Prop :=
  ∀ n, P8516195123467359664.a n = (A202830 n : ℝ)

end A202830

/-!
# A202831: Expansion of e.g.f.: exp(4*x/(1-5*x)) / sqrt(1-25*x^2).

The programs for A202831, the canonical program `A202831.P1022623184322391386` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202831 has offset 0).

The definition of A202831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202831.P1022623184322391386

`A202832(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202831

/-- `A202832(n)²` -/
def P1022623184322391386.Spec : Prop :=
  ∀ n, P1022623184322391386.a n = A202831 n

theorem P1022623184322391386.correct : P1022623184322391386.Spec := by
  intro n
  simp only [A202831]

end A202831

/-! ## A202831.P228842356208022296

`A202832(n)^A020639(A000123(n))`
-/

namespace A202831.P228842356208022296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202832 n : ℚ) ^ (A020639 (A000123 n).toNat : ℤ)

end

end A202831.P228842356208022296

namespace A202831

/-- `A202832(n)^A020639(A000123(n))` -/
def P228842356208022296.Spec : Prop :=
  ∀ n, P228842356208022296.a n = (A202831 n : ℚ)

end A202831

/-! ## A202831.P12945704470613292822

`A202832(n)^A020639(A001316(n))`
-/

namespace A202831.P12945704470613292822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202832 n : ℚ) ^ (A020639 (A001316 n).toNat : ℤ)

end

end A202831.P12945704470613292822

namespace A202831

/-- `A202832(n)^A020639(A001316(n))` -/
def P12945704470613292822.Spec : Prop :=
  ∀ n, P12945704470613292822.a n = (A202831 n : ℚ)

end A202831

/-! ## A202831.P13378719279875214638

`A202832(n)^A020639(A004277(n))`
-/

namespace A202831.P13378719279875214638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202832 n : ℚ) ^ (A020639 (A004277 n).toNat : ℤ)

end

end A202831.P13378719279875214638

namespace A202831

/-- `A202832(n)^A020639(A004277(n))` -/
def P13378719279875214638.Spec : Prop :=
  ∀ n, P13378719279875214638.a n = (A202831 n : ℚ)

end A202831

/-! ## A202831.P17261466814027639881

`A202832(n)^A020639(A005901(n))`
-/

namespace A202831.P17261466814027639881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202832 n : ℚ) ^ (A020639 (A005901 n).toNat : ℤ)

end

end A202831.P17261466814027639881

namespace A202831

/-- `A202832(n)^A020639(A005901(n))` -/
def P17261466814027639881.Spec : Prop :=
  ∀ n, P17261466814027639881.a n = (A202831 n : ℚ)

end A202831

/-!
# A202832: E.g.f: exp(2*x + 5*x^2/2).

The programs for A202832, the canonical program `A202832.P17950482466467297939` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202832 has offset 0).

The definition of A202832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202832.P17950482466467297939

`2*a(n-1)+5*(n-1)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202832

/-- `2*a(n-1)+5*(n-1)*a(n-2)` -/
def P17950482466467297939.Spec : Prop :=
  ∀ n, P17950482466467297939.a n = A202832 n

theorem P17950482466467297939.correct : P17950482466467297939.Spec := by
  intro n
  simp only [A202832]

end A202832

/-! ## A202832.P4917556266600482430

`∏[5*(n-1)/a(n-1)+2]` with `a(0)=1, a(1)=2`
-/

namespace A202832.P4917556266600482430
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  5 * (((n : ℤ) - 1 : ℚ) / f1 (n - 1)) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A202832.P4917556266600482430

namespace A202832

/-- `∏[5*(n-1)/a(n-1)+2]` -/
def P4917556266600482430.Spec : Prop :=
  ∀ n, P4917556266600482430.a n = (A202832 n : ℚ)

end A202832

/-! ## A202832.P17354572437816623331

`∑{#}[n, C(n, #)*A115331(#)]`
-/

namespace A202832.P17354572437816623331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A115331 k

end

end A202832.P17354572437816623331

namespace A202832

/-- `∑{#}[n, C(n, #)*A115331(#)]` -/
def P17354572437816623331.Spec : Prop :=
  ∀ n, P17354572437816623331.a n = A202832 n

end A202832

/-! ## A202832.P5198470748853808542

`sqrt(A202831(n))`
-/

namespace A202832.P5198470748853808542
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A202831 n : ℝ)

end

end A202832.P5198470748853808542

namespace A202832

/-- `sqrt(A202831(n))` -/
def P5198470748853808542.Spec : Prop :=
  ∀ n, P5198470748853808542.a n = (A202832 n : ℝ)

end A202832

/-! ## A202832.P9745880683510418562

`root(A202831(n), A040000(n))`
-/

namespace A202832.P9745880683510418562
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202831 n : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A202832.P9745880683510418562

namespace A202832

/-- `root(A202831(n), A040000(n))` -/
def P9745880683510418562.Spec : Prop :=
  ∀ n, P9745880683510418562.a n = (A202832 n : ℝ)

end A202832

/-!
# A202833: Expansion of e.g.f.: exp(9*x/(1-x)) / sqrt(1-x^2).

The programs for A202833, the canonical program `A202833.P8485159581819150188` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202833 has offset 0).

The definition of A202833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202833.P8485159581819150188

`A202834(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202833

/-- `A202834(n)²` -/
def P8485159581819150188.Spec : Prop :=
  ∀ n, P8485159581819150188.a n = A202833 n

theorem P8485159581819150188.correct : P8485159581819150188.Spec := by
  intro n
  simp only [A202833]

end A202833

/-! ## A202833.P3491461201085314740

`∏[(n-1)/a(n-1)+3]²` with `a(0)=1`
-/

namespace A202833.P3491461201085314740
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202833.P3491461201085314740

namespace A202833

/-- `∏[(n-1)/a(n-1)+3]²` -/
def P3491461201085314740.Spec : Prop :=
  ∀ n, P3491461201085314740.a n = (A202833 n : ℚ)

end A202833

/-! ## A202833.P16433905629680762599

`∏[3-(1-n)/a(n-1)]*∏[3-(1-n)/a(n-1)]` with `a(0)=1`
-/

namespace A202833.P16433905629680762599
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - (1 - (n : ℤ) : ℚ) / f1 (n - 1)

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  3 - (1 - (n : ℤ) : ℚ) / f2 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A202833.P16433905629680762599

namespace A202833

/-- `∏[3-(1-n)/a(n-1)]*∏[3-(1-n)/a(n-1)]` -/
def P16433905629680762599.Spec : Prop :=
  ∀ n, P16433905629680762599.a n = (A202833 n : ℚ)

end A202833

/-! ## A202833.P2677531238571584302

`A202834(n)^A020639(A008574(n))`
-/

namespace A202833.P2677531238571584302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202834 n : ℚ) ^ (A020639 (A008574 n).toNat : ℤ)

end

end A202833.P2677531238571584302

namespace A202833

/-- `A202834(n)^A020639(A008574(n))` -/
def P2677531238571584302.Spec : Prop :=
  ∀ n, P2677531238571584302.a n = (A202833 n : ℚ)

end A202833

/-!
# A202834: E.g.f.: exp(3*x + x^2/2).

The programs for A202834, the canonical program `A202834.P1106173587577263497` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202834 has offset 0).

The definition of A202834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202834.P1106173587577263497

`3*a(n-1)+(n-1)*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202834

/-- `3*a(n-1)+(n-1)*a(n-2)` -/
def P1106173587577263497.Spec : Prop :=
  ∀ n, P1106173587577263497.a n = A202834 n

theorem P1106173587577263497.correct : P1106173587577263497.Spec := by
  intro n
  simp only [A202834]

end A202834

/-! ## A202834.P9615282815950237092

`∏[(n-1)/a(n-1)+3]` with `a(0)=1`
-/

namespace A202834.P9615282815950237092
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A202834.P9615282815950237092

namespace A202834

/-- `∏[(n-1)/a(n-1)+3]` -/
def P9615282815950237092.Spec : Prop :=
  ∀ n, P9615282815950237092.a n = (A202834 n : ℚ)

end A202834

/-! ## A202834.P14971126620172423027

`∏[3-(1-n)/a(n-1)]` with `a(0)=1`
-/

namespace A202834.P14971126620172423027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - (1 - (n : ℤ) : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A202834.P14971126620172423027

namespace A202834

/-- `∏[3-(1-n)/a(n-1)]` -/
def P14971126620172423027.Spec : Prop :=
  ∀ n, P14971126620172423027.a n = (A202834 n : ℚ)

end A202834

/-! ## A202834.P3853796810635951385

`3*a(n-1)-(a(n-2)-n*a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A202834.P3853796810635951385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 1) - (a (n - 2) - (n : ℤ) * a (n - 2))

end

end A202834.P3853796810635951385

namespace A202834

/-- `3*a(n-1)-(a(n-2)-n*a(n-2))` -/
def P3853796810635951385.Spec : Prop :=
  ∀ n, P3853796810635951385.a n = A202834 n

end A202834

/-! ## A202834.P16461458487452158144

`∑{#}[n, C(n, #)*A005425(#)]`
-/

namespace A202834.P16461458487452158144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A005425 k

end

end A202834.P16461458487452158144

namespace A202834

/-- `∑{#}[n, C(n, #)*A005425(#)]` -/
def P16461458487452158144.Spec : Prop :=
  ∀ n, P16461458487452158144.a n = A202834 n

end A202834

/-! ## A202834.P2199999665900909454

`∑{#}[n, (-1)^(n-#)*C(n, #)*A202879(#)]`
-/

namespace A202834.P2199999665900909454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A202879 k : ℚ)

end

end A202834.P2199999665900909454

namespace A202834

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A202879(#)]` -/
def P2199999665900909454.Spec : Prop :=
  ∀ n, P2199999665900909454.a n = (A202834 n : ℚ)

end A202834

/-! ## A202834.P17723603683422057384

`sqrt(A202833(n))`
-/

namespace A202834.P17723603683422057384
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A202833 n : ℝ)

end

end A202834.P17723603683422057384

namespace A202834

/-- `sqrt(A202833(n))` -/
def P17723603683422057384.Spec : Prop :=
  ∀ n, P17723603683422057384.a n = (A202834 n : ℝ)

end A202834

/-! ## A202834.P4969613914134945925

`root(A202833(n), A040001(2*n))`
-/

namespace A202834.P4969613914134945925
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202833 n : ℝ) ^ (1 / (A040001 (2 * n) : ℝ))

end

end A202834.P4969613914134945925

namespace A202834

/-- `root(A202833(n), A040001(2*n))` -/
def P4969613914134945925.Spec : Prop :=
  ∀ n, P4969613914134945925.a n = (A202834 n : ℝ)

end A202834

/-!
# A202835: Expansion of e.g.f.: exp(9*x/(1-2*x)) / sqrt(1-4*x^2).

The programs for A202835, the canonical program `A202835.P8532111327738719648` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202835 has offset 0).

The definition of A202835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202835.P8532111327738719648

`A083886(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202835

/-- `A083886(n)²` -/
def P8532111327738719648.Spec : Prop :=
  ∀ n, P8532111327738719648.a n = A202835 n

theorem P8532111327738719648.correct : P8532111327738719648.Spec := by
  intro n
  simp only [A202835]

end A202835

/-! ## A202835.P14080420205619658398

`A083886(n)^A040000(n)!`
-/

namespace A202835.P14080420205619658398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083886 n ^ Nat.factorial (A040000 n).toNat

end

end A202835.P14080420205619658398

namespace A202835

/-- `A083886(n)^A040000(n)!` -/
def P14080420205619658398.Spec : Prop :=
  ∀ n, P14080420205619658398.a n = A202835 n

end A202835

/-! ## A202835.P1584353557395297145

`A083886(n)^(2%A202827(n))`
-/

namespace A202835.P1584353557395297145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083886 n : ℚ) ^ (Int.tmod 2 (A202827 n) : ℤ)

end

end A202835.P1584353557395297145

namespace A202835

/-- `A083886(n)^(2%A202827(n))` -/
def P1584353557395297145.Spec : Prop :=
  ∀ n, P1584353557395297145.a n = (A202835 n : ℚ)

end A202835

/-! ## A202835.P12791284387876307390

`record[A083886(A271519(1+n))^2]`
-/

namespace A202835.P12791284387876307390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083886 (A271519 (1 + n)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202835.P12791284387876307390

namespace A202835

/-- `record[A083886(A271519(1+n))^2]` -/
def P12791284387876307390.Spec : Prop :=
  ∀ n, P12791284387876307390.a n = A202835 n

end A202835

/-! ## A202835.P1913425674656168333

`A083886(A271519(1+n*2))^2`
-/

namespace A202835.P1913425674656168333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083886 (A271519 (1 + n * 2)).toNat ^ 2

end

end A202835.P1913425674656168333

namespace A202835

/-- `A083886(A271519(1+n*2))^2` -/
def P1913425674656168333.Spec : Prop :=
  ∀ n, P1913425674656168333.a n = A202835 n

end A202835

/-! ## A202835.P2462210981196327691

`A083886(n)^A141310(A004273(n))`
-/

namespace A202835.P2462210981196327691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083886 n : ℚ) ^ (A141310 (A004273 n).toNat : ℤ)

end

end A202835.P2462210981196327691

namespace A202835

/-- `A083886(n)^A141310(A004273(n))` -/
def P2462210981196327691.Spec : Prop :=
  ∀ n, P2462210981196327691.a n = (A202835 n : ℚ)

end A202835

/-!
# A202836: Expansion of e.g.f.: exp(9*x/(1-4*x)) / sqrt(1-16*x^2).

The programs for A202836, the canonical program `A202836.P5610617411441892324` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202836 has offset 0).

The definition of A202836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202836.P5610617411441892324

`A202837(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202836

/-- `A202837(n)²` -/
def P5610617411441892324.Spec : Prop :=
  ∀ n, P5610617411441892324.a n = A202836 n

theorem P5610617411441892324.correct : P5610617411441892324.Spec := by
  intro n
  simp only [A202836]

end A202836

/-! ## A202836.P9628751504778774518

`∑{#}[n, C(n, #)*A193778(#)]²`
-/

namespace A202836.P9628751504778774518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A193778 k) ^ 2

end

end A202836.P9628751504778774518

namespace A202836

/-- `∑{#}[n, C(n, #)*A193778(#)]²` -/
def P9628751504778774518.Spec : Prop :=
  ∀ n, P9628751504778774518.a n = A202836 n

end A202836

/-! ## A202836.P5069071324351318826

`A202837(n)^A040000(n)!`
-/

namespace A202836.P5069071324351318826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202837 n ^ Nat.factorial (A040000 n).toNat

end

end A202836.P5069071324351318826

namespace A202836

/-- `A202837(n)^A040000(n)!` -/
def P5069071324351318826.Spec : Prop :=
  ∀ n, P5069071324351318826.a n = A202836 n

end A202836

/-! ## A202836.P2640818419134093468

`A202837(n)^(2%A083886(n))`
-/

namespace A202836.P2640818419134093468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202837 n : ℚ) ^ (Int.tmod 2 (A083886 n) : ℤ)

end

end A202836.P2640818419134093468

namespace A202836

/-- `A202837(n)^(2%A083886(n))` -/
def P2640818419134093468.Spec : Prop :=
  ∀ n, P2640818419134093468.a n = (A202836 n : ℚ)

end A202836

/-! ## A202836.P6670871490108542853

`∑{#}[n, C(n, #)*A193778(#)]*A202837(n)`
-/

namespace A202836.P6670871490108542853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A193778 k) * A202837 n

end

end A202836.P6670871490108542853

namespace A202836

/-- `∑{#}[n, C(n, #)*A193778(#)]*A202837(n)` -/
def P6670871490108542853.Spec : Prop :=
  ∀ n, P6670871490108542853.a n = A202836 n

end A202836

/-! ## A202836.P4369556350699010204

`∑{#}[n, C(n, #)*A193778(#)]^A040000(n)!`
-/

namespace A202836.P4369556350699010204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A193778 k) ^ Nat.factorial (A040000 n).toNat

end

end A202836.P4369556350699010204

namespace A202836

/-- `∑{#}[n, C(n, #)*A193778(#)]^A040000(n)!` -/
def P4369556350699010204.Spec : Prop :=
  ∀ n, P4369556350699010204.a n = A202836 n

end A202836

/-! ## A202836.P2362301760622547720

`A202837(n)^A020639(A000123(n))`
-/

namespace A202836.P2362301760622547720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202837 n : ℚ) ^ (A020639 (A000123 n).toNat : ℤ)

end

end A202836.P2362301760622547720

namespace A202836

/-- `A202837(n)^A020639(A000123(n))` -/
def P2362301760622547720.Spec : Prop :=
  ∀ n, P2362301760622547720.a n = (A202836 n : ℚ)

end A202836

/-! ## A202836.P11338244381520324289

`A202837(n)^A020639(A004277(n))`
-/

namespace A202836.P11338244381520324289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202837 n : ℚ) ^ (A020639 (A004277 n).toNat : ℤ)

end

end A202836.P11338244381520324289

namespace A202836

/-- `A202837(n)^A020639(A004277(n))` -/
def P11338244381520324289.Spec : Prop :=
  ∀ n, P11338244381520324289.a n = (A202836 n : ℚ)

end A202836

/-! ## A202836.P1303776256806978566

`A202837(n)^A020639(A005901(n))`
-/

namespace A202836.P1303776256806978566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202837 n : ℚ) ^ (A020639 (A005901 n).toNat : ℤ)

end

end A202836.P1303776256806978566

namespace A202836

/-- `A202837(n)^A020639(A005901(n))` -/
def P1303776256806978566.Spec : Prop :=
  ∀ n, P1303776256806978566.a n = (A202836 n : ℚ)

end A202836

/-!
# A202837: E.g.f.: exp(3*x + 2*x^2).

The programs for A202837, the canonical program `A202837.P16577200561476544344` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202837 has offset 0).

The definition of A202837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202837.P16577200561476544344

`3*a(n-1)+4*(n-1)*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202837

/-- `3*a(n-1)+4*(n-1)*a(n-2)` -/
def P16577200561476544344.Spec : Prop :=
  ∀ n, P16577200561476544344.a n = A202837 n

theorem P16577200561476544344.correct : P16577200561476544344.Spec := by
  intro n
  simp only [A202837]

end A202837

/-! ## A202837.P6202539216854837893

`∑{#}[n, C(n, #)*A193778(#)]`
-/

namespace A202837.P6202539216854837893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A193778 k

end

end A202837.P6202539216854837893

namespace A202837

/-- `∑{#}[n, C(n, #)*A193778(#)]` -/
def P6202539216854837893.Spec : Prop :=
  ∀ n, P6202539216854837893.a n = A202837 n

end A202837

/-! ## A202837.P8298591451987349896

`sqrt(A202836(n))`
-/

namespace A202837.P8298591451987349896
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A202836 n : ℝ)

end

end A202837.P8298591451987349896

namespace A202837

/-- `sqrt(A202836(n))` -/
def P8298591451987349896.Spec : Prop :=
  ∀ n, P8298591451987349896.a n = (A202837 n : ℝ)

end A202837

/-! ## A202837.P11541465383851489392

`root(A202836(n), A040000(n))`
-/

namespace A202837.P11541465383851489392
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202836 n : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A202837.P11541465383851489392

namespace A202837

/-- `root(A202836(n), A040000(n))` -/
def P11541465383851489392.Spec : Prop :=
  ∀ n, P11541465383851489392.a n = (A202837 n : ℝ)

end A202837

/-! ## A202837.P9472240560568249018

`root(A202836(n), A004277(n))^n`
-/

namespace A202837.P9472240560568249018
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A202836 n : ℝ) ^ (1 / (A004277 n : ℝ))) ^ n

end

end A202837.P9472240560568249018

namespace A202837

/-- `root(A202836(n), A004277(n))^n` -/
def P9472240560568249018.Spec : Prop :=
  ∀ n, P9472240560568249018.a n = (A202837 n : ℝ)

end A202837

/-!
# A202839: Number of stacks of length 1 in all 2ndary structures of size n.

The programs for A202839, there is no canonical definition to state claims against.
-/

/-! ## A202839.P4916107915062562309

`A171854(n)-A171854(floor(n-atan(n)))`
-/

namespace A202839.P4916107915062562309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171854 n - A171854 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A202839.P4916107915062562309

/-! ## A202839.P15901169231628645657

`A171854(n)-A171854(A289207(n))`
-/

namespace A202839.P15901169231628645657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171854 n - A171854 (A289207 n).toNat

end

end A202839.P15901169231628645657

/-! ## A202839.P263798620659749700

`A202843(2*(n+1))%A203247(n+1)`
-/

namespace A202839.P263798620659749700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202843 (2 * (n + 1))) (A203247 (n + 1))

end

end A202839.P263798620659749700

/-! ## A202839.P9355628967563011306

`A254011(A302018(n)+A122367(n))`
-/

namespace A202839.P9355628967563011306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254011 (A302018 n + A122367 n).toNat

end

end A202839.P9355628967563011306

/-! ## A202839.P8264313238802638555

`A202843(2*(n+1))%A065033(A002527(n))`
-/

namespace A202839.P8264313238802638555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202843 (2 * (n + 1))) (A065033 (A002527 n).toNat)

end

end A202839.P8264313238802638555

/-!
# A202840: Number of secondary structures of size n having no stacks of length 1.

The programs for A202840, there is no canonical definition to state claims against.
-/

/-! ## A202840.P15317225485092962397

`A202838(A173276(∑[n]))`
-/

namespace A202840.P15317225485092962397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202838 (A173276 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A202840.P15317225485092962397

/-! ## A202840.P16836775581452713130

`ceil(A219714(∑[n+2])/A063922(3*(n+1)))`
-/

namespace A202840.P16836775581452713130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A219714 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (A063922 (3 * (n + 1)) : ℚ)⌉

end

end A202840.P16836775581452713130

/-! ## A202840.P960400520751596245

`A247151(A023427(n))+A212365(n)`
-/

namespace A202840.P960400520751596245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247151 (A023427 n).toNat + A212365 n

end

end A202840.P960400520751596245

/-! ## A202840.P3404092946605469749

`A247151(A216116(abs(1-n)))+A212365(n)`
-/

namespace A202840.P3404092946605469749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247151 (A216116 |1 - (n : ℤ)|.toNat).toNat + A212365 n

end

end A202840.P3404092946605469749

/-! ## A202840.P2067673096012285077

`A247151(A212363(∑[n+5]+5))+A212365(n)`
-/

namespace A202840.P2067673096012285077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247151 (A212363 (∑ j ∈ Finset.range (n + 1), f1 j + 5)).toNat + A212365 n

end

end A202840.P2067673096012285077

/-!
# A202841: Triangle read by rows: T(n,k) is the number of secondary structures of size n having k stacks of length 2 (n>=0, k>=0).

The programs for A202841, there is no canonical definition to state claims against.
-/

/-! ## A202841.P1653543088696993477

`A202848(n)+A025469(A101622(n))`
-/

namespace A202841.P1653543088696993477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 n + A025469 (A101622 n).toNat

end

end A202841.P1653543088696993477

/-! ## A202841.P884680677036937812

`A202848(n)+A196096(A115205(n))`
-/

namespace A202841.P884680677036937812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 n + A196096 (A115205 n).toNat

end

end A202841.P884680677036937812

/-! ## A202841.P4139812655298535328

`A202848(n)+A185284(A171966(n))`
-/

namespace A202841.P4139812655298535328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 n + A185284 (A171966 n).toNat

end

end A202841.P4139812655298535328

/-!
# A202842: Number of secondary structures of size n having no stacks of length 2.

The programs for A202842, there is no canonical definition to state claims against.
-/

/-! ## A202842.P5966173609827543623

`A202841(lt[A166287(n), A202841(n)²])`
-/

namespace A202842.P5966173609827543623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166287 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A202842.P5966173609827543623

/-! ## A202842.P13961667871150287100

`A092629(A094057(n))`
-/

namespace A202842.P13961667871150287100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A094057 n).toNat

end

end A202842.P13961667871150287100

/-! ## A202842.P14583914068762991700

`A325369(A023431(n))`
-/

namespace A202842.P14583914068762991700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325369 (A023431 n).toNat

end

end A202842.P14583914068762991700

/-! ## A202842.P14414985302447364837

`A194982(A157133(n))`
-/

namespace A202842.P14414985302447364837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194982 (A157133 n).toNat

end

end A202842.P14414985302447364837

/-!
# A202843: Triangle read by rows: T(n,k) is the number of secondary structures of size n having k stacks of length 3.

The programs for A202843, there is no canonical definition to state claims against.
-/

/-! ## A202843.P3806193710043926917

`A378818(A276532(n))+A098083(n)`
-/

namespace A202843.P3806193710043926917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378818 (A276532 n).toNat + A098083 n

end

end A202843.P3806193710043926917

/-! ## A202843.P8286801566868952962

`A341027(A325918(n))+A097107(n)`
-/

namespace A202843.P8286801566868952962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341027 ((A325918 n).toNat + 220) + A097107 n

end

end A202843.P8286801566868952962

/-! ## A202843.P13241987895253923194

`A341027(A325918(n))+A098083(n)`
-/

namespace A202843.P13241987895253923194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341027 ((A325918 n).toNat + 220) + A098083 n

end

end A202843.P13241987895253923194

/-! ## A202843.P114841029200758422

`or(A000086(A048469(n)), A097107(n))`
-/

namespace A202843.P114841029200758422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000086 (A048469 n).toNat) (A097107 n)

end

end A202843.P114841029200758422

/-! ## A202843.P8297044981200751882

`or(A000086(A048469(n)), A098083(n))`
-/

namespace A202843.P8297044981200751882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000086 (A048469 n).toNat) (A098083 n)

end

end A202843.P8297044981200751882

/-!
# A202844: Number of secondary structures of size n having no stacks of length 3.

The programs for A202844, there is no canonical definition to state claims against.
-/

/-! ## A202844.P11473207604839698356

`A202843(lt[A202839(n), A202843(n)²])`
-/

namespace A202844.P11473207604839698356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202839 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202843 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202843 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A202844.P11473207604839698356

/-! ## A202844.P18239282067138091530

`A202843(record[A011867(A308590(n))])`
-/

namespace A202844.P18239282067138091530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011867 (A308590 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202843 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A202844.P18239282067138091530

/-! ## A202844.P544882849874952466

`A202843(lt[2^floor(n/2), A342222(n+3)])`
-/

namespace A202844.P544882849874952466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342222 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202843 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n)

end

end A202844.P544882849874952466

/-! ## A202844.P13631867805173268861

`A202843(A363246(n+1))`
-/

namespace A202844.P13631867805173268861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202843 (A363246 (n + 1)).toNat

end

end A202844.P13631867805173268861

/-!
# A202846: Number of stacks of odd length in all 2ndary structures of size n.

The programs for A202846, there is no canonical definition to state claims against.
-/

/-! ## A202846.P822980842593464681

`A171854(n)-a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A202846.P822980842593464681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A171854 n - a (n - 2)

end

end A202846.P822980842593464681

/-! ## A202846.P8262039505186520898

`A133430(A336351(2*(n+1)))`
-/

namespace A202846.P8262039505186520898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133430 (A336351 (2 * (n + 1))).toNat

end

end A202846.P8262039505186520898

/-! ## A202846.P12105005762490129696

`A008651(or(A167499(n), A347830(n)))`
-/

namespace A202846.P12105005762490129696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (Int.lor (A167499 n) (A347830 n)).toNat

end

end A202846.P12105005762490129696

/-! ## A202846.P5051070061597389751

`A071841(A151434(n+1))`
-/

namespace A202846.P5051070061597389751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071841 (A151434 (n + 1)).toNat

end

end A202846.P5051070061597389751

/-!
# A202847: Riordan array (f(x), x*f(x)) where f(x) is the g.f. of A126930.

The programs for A202847, there is no canonical definition to state claims against.
-/

/-! ## A202847.P14826173817163005163

`(-1)^(row(n)-col(n))*A054336(C(row(n)+1, 2)+col(n))`
-/

namespace A202847.P14826173817163005163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A054336 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A202847.P14826173817163005163

/-! ## A202847.P4125427966971463854

`(and(2, comp[∑[n]]+n)-1)*A054336(n)`
-/

namespace A202847.P4125427966971463854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A054336 n

end

end A202847.P4125427966971463854

/-! ## A202847.P12006436965573270124

`A054336(n)*A097807(n)`
-/

namespace A202847.P12006436965573270124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054336 n * A097807 n

end

end A202847.P12006436965573270124

/-! ## A202847.P12681879082769941172

`A034947(A099375(n))*A054336(n)`
-/

namespace A202847.P12681879082769941172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (A099375 n).toNat * A054336 n

end

end A202847.P12681879082769941172

/-! ## A202847.P13248687195236367472

`A054336(A028310(n))/A097807(n)`
-/

namespace A202847.P13248687195236367472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054336 (A028310 n).toNat : ℚ) / (A097807 n : ℚ)

end

end A202847.P13248687195236367472

/-! ## A202847.P2620116876003263477

`A054336(n)*A062157(A004736(n+1))`
-/

namespace A202847.P2620116876003263477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054336 n * A062157 (A004736 (n + 1)).toNat

end

end A202847.P2620116876003263477

/-! ## A202847.P5124574494176661059

`A054336(n)/A097807(A014132(n+1))`
-/

namespace A202847.P5124574494176661059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054336 n : ℚ) / (A097807 (A014132 (n + 1)).toNat : ℚ)

end

end A202847.P5124574494176661059

/-! ## A202847.P15448561404108230953

`A054336(n)/A104259(n)*A154930(n)`
-/

namespace A202847.P15448561404108230953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054336 n : ℚ) / (A104259 n : ℚ) * (A154930 n : ℚ)

end

end A202847.P15448561404108230953

/-! ## A202847.P1531520375607498540

`A033184(n+1)*A054336(n)/A171567(n)`
-/

namespace A202847.P1531520375607498540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033184 (n + 1) * A054336 n : ℚ) / (A171567 n : ℚ)

end

end A202847.P1531520375607498540

/-! ## A202847.P5235856814416257423

`A054336(n)*A104259(n)/A154930(n)`
-/

namespace A202847.P5235856814416257423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054336 n * A104259 n : ℚ) / (A154930 n : ℚ)

end

end A202847.P5235856814416257423

/-! ## A202847.P15098874367363327715

`A034947(A135764(n+1))*A054336(n)`
-/

namespace A202847.P15098874367363327715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (A135764 (n + 1)).toNat * A054336 n

end

end A202847.P15098874367363327715

/-!
# A202848: Triangle read by rows: T(n,k) is the number of secondary structures of size n having k stacks of even length (n>=0, k>=0).

The programs for A202848, there is no canonical definition to state claims against.
-/

/-! ## A202848.P9944561704057157107

`A202841(n)-A025469(A101622(n))`
-/

namespace A202848.P9944561704057157107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 n - A025469 (A101622 n).toNat

end

end A202848.P9944561704057157107

/-! ## A202848.P16573243176888159197

`A202841(n)-A196096(A115205(n))`
-/

namespace A202848.P16573243176888159197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 n - A196096 (A115205 n).toNat

end

end A202848.P16573243176888159197

/-! ## A202848.P148053404874616378

`A202841(n)-A185284(A171966(n))`
-/

namespace A202848.P148053404874616378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 n - A185284 (A171966 n).toNat

end

end A202848.P148053404874616378

/-! ## A202848.P4768322214558583664

`A202841(n)-A107846(A294923(3*n+1))`
-/

namespace A202848.P4768322214558583664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202841 n - A107846 (A294923 (3 * n + 1)).toNat

end

end A202848.P4768322214558583664

/-!
# A202849: Number of secondary structures of size n having no stacks of even length.

The programs for A202849, there is no canonical definition to state claims against.
-/

/-! ## A202849.P8048843774068788706

`A202848(A008620(∑[A008620(2*n)]))`
-/

namespace A202849.P8048843774068788706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 (A008620 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A202849.P8048843774068788706

/-! ## A202849.P4709041525431812082

`A202848(lt[A326981(n), A202848(n)])`
-/

namespace A202849.P4709041525431812082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326981 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202848 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A202849.P4709041525431812082

/-!
# A202850: Number of secondary structures of size n with no stacks of length >=2.

The programs for A202850, there is no canonical definition to state claims against.
-/

/-! ## A202850.P18059415735798682406

`A262689(or(1, A232687(n)))`
-/

namespace A202850.P18059415735798682406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (Int.lor 1 (A232687 n)).toNat

end

end A202850.P18059415735798682406

/-! ## A202850.P4113403378484316620

`A003056(floor(sqrt(A168365(n+1))))`
-/

namespace A202850.P4113403378484316620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.sqrt (A168365 (n + 1))).toNat

end

end A202850.P4113403378484316620

/-! ## A202850.P11241918669780601872

`ceil(A212071(n)/A129872(n+1))`
-/

namespace A202850.P11241918669780601872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A212071 n : ℚ) / (A129872 (n + 1) : ℚ)⌉

end

end A202850.P11241918669780601872

/-! ## A202850.P2822451912598337581

`A000196(A114296(n))`
-/

namespace A202850.P2822451912598337581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A114296 n).toNat

end

end A202850.P2822451912598337581

/-! ## A202850.P9974773899400559156

`A113219(A157133(n))`
-/

namespace A202850.P9974773899400559156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113219 (A157133 n).toNat

end

end A202850.P9974773899400559156

/-!
# A202851: Triangle read by rows: T(n,k) is the number of secondary structures of size n with no stacks of length >=2 and having k stacks of length 1 (n>=0, k>=0).

The programs for A202851, there is no canonical definition to state claims against.
-/

/-! ## A202851.P9237879027522796572

`gcd(A010892(A032437(2*n+1)), A202838(n))`
-/

namespace A202851.P9237879027522796572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010892 (A032437 (2 * n + 1)).toNat) (A202838 n)

end

end A202851.P9237879027522796572

/-! ## A202851.P11384393780705652058

`A202838(gcd(n, A005079(A202850(n))))`
-/

namespace A202851.P11384393780705652058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202838 (Int.gcd (n : ℤ) (A005079 (A202850 n).toNat))

end

end A202851.P11384393780705652058

/-! ## A202851.P1717999319243304689

`A202838(n)^A360675(A215788(3*(n+1)))`
-/

namespace A202851.P1717999319243304689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202838 n : ℚ) ^ (A360675 (A215788 (3 * (n + 1))).toNat : ℤ)

end

end A202851.P1717999319243304689

/-!
# A202853: Triangle read by rows: T(n,k) is the number of k-matchings of the rooted tree having Matula-Goebel number n (n>=1, k>=0).

The programs for A202853, there is no canonical definition to state claims against.
-/

/-! ## A202853.P12903509630941380255

`A115572(A314958(n+1)+1)`
-/

namespace A202853.P12903509630941380255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115572 (A314958 (n + 1) + 1).toNat

end

end A202853.P12903509630941380255

/-! ## A202853.P346244969011015773

`gcd(A037477(n), A118458(A006005(n+1)))`
-/

namespace A202853.P346244969011015773
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037477 n) (A118458 (A006005 (n + 1)).toNat)

end

end A202853.P346244969011015773

/-! ## A202853.P13098586847203398935

`gcd(A099587(n), A118458(A000040(n+1)))`
-/

namespace A202853.P13098586847203398935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A099587 n) (A118458 (A000040 (n + 1)).toNat)

end

end A202853.P13098586847203398935

/-! ## A202853.P18428182992724124930

`gcd(A118458(A301378(n+1)), A257697(n))`
-/

namespace A202853.P18428182992724124930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A118458 (A301378 (n + 1)).toNat) (A257697 n)

end

end A202853.P18428182992724124930

/-! ## A202853.P7195082896167074284

`A088530(A244986(n)+A020695(n))`
-/

namespace A202853.P7195082896167074284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088530 (A244986 n + A020695 n).toNat

end

end A202853.P7195082896167074284

/-!
# A202854: The Matula-Göbel numbers of rooted trees T for which the sequence formed by the number of k-matchings of T (k=0,1,2,...) is palindromic.

The programs for A202854, there is no canonical definition to state claims against.
-/

/-! ## A202854.P5123264121889291227

`eq[A212626(n+1), A212628(n+1)]+1`
-/

namespace A202854.P5123264121889291227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212628 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A202854.P5123264121889291227

/-! ## A202854.P16986038566702665589

`eq[A212625(n+1), A212632(n+1)]+1`
-/

namespace A202854.P16986038566702665589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212632 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A202854.P16986038566702665589

/-! ## A202854.P4015760961086750692

`eq[A212632(n+1), A347966(n+1)]+1`
-/

namespace A202854.P4015760961086750692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212632 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347966 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A202854.P4015760961086750692

/-!
# A202855: Numbers k such that phi(k) - 1 divides k, where phi is Euler's totient function.

The programs for A202855, there is no canonical definition to state claims against.
-/

/-! ## A202855.P3498465076162740519

`A055523(a(n-1)+4)-3` with `a(0)=3, a(1)=4, a(2)=6, a(3)=12`
-/

namespace A202855.P3498465076162740519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 4, 6, 12] fun n a =>
  A055523 (a (n - 1) + 4).toNat - 3

end

end A202855.P3498465076162740519

/-! ## A202855.P10919997032032429363

`A065875(A136299(n))`
-/

namespace A202855.P10919997032032429363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065875 (A136299 n).toNat

end

end A202855.P10919997032032429363

/-!
# A202856: Moments of the quadratic coefficient of the characteristic polynomial of a random matrix in SU(2) X SU(2) (inside USp(4)).

The programs for A202856, there is no canonical definition to state claims against.
-/

/-! ## A202856.P6710854991666257741

`A328034(A101850(n))`
-/

namespace A202856.P6710854991666257741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328034 (A101850 n).toNat

end

end A202856.P6710854991666257741

/-! ## A202856.P10145424253476362770

`A137687(A150873(n))`
-/

namespace A202856.P10145424253476362770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137687 (A150873 n).toNat

end

end A202856.P10145424253476362770

/-!
# A202858: Number of n X n 0..2 arrays with row and column sums one greater than the previous row and column.

The programs for A202858, there is no canonical definition to state claims against.
-/

/-! ## A202858.P10528187570506839598

`A202864(∑[n+2])`
-/

namespace A202858.P10528187570506839598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A202858.P10528187570506839598

/-! ## A202858.P9790526051348510221

`record[A202864(A204890(n+3))]`
-/

namespace A202858.P9790526051348510221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (A204890 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202858.P9790526051348510221

/-! ## A202858.P18412099252294228636

`record[or(A116949(n), A202864(n+1))]`
-/

namespace A202858.P18412099252294228636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A116949 n) (A202864 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202858.P18412099252294228636

/-!
# A202859: Number of n X n 0..3 arrays with row and column sums one greater than the previous row and column.

The programs for A202859, there is no canonical definition to state claims against.
-/

/-! ## A202859.P18360653970079462554

`A202864(∑[n+3]+1)`
-/

namespace A202859.P18360653970079462554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A202859.P18360653970079462554

/-!
# A202860: Number of n X n 0..4 arrays with row and column sums one greater than the previous row and column.

The programs for A202860, there is no canonical definition to state claims against.
-/

/-! ## A202860.P7554887356445624068

`A202864(∑[n+4]+3)`
-/

namespace A202860.P7554887356445624068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A202860.P7554887356445624068

/-!
# A202861: Number of n X n 0..5 arrays with row and column sums one greater than the previous row and column.

The programs for A202861, there is no canonical definition to state claims against.
-/

/-! ## A202861.P13957251724779736016

`A202864(Δ[A264443(n)])`
-/

namespace A202861.P13957251724779736016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (f1 (n + 1) - f1 n).toNat

end

end A202861.P13957251724779736016

/-!
# A202864: T(n,k) = Number of n X n 0..k arrays with row and column sums one greater than the previous row and column.

The programs for A202864, there is no canonical definition to state claims against.
-/

/-! ## A202864.P17647247406713539844

`A178877(A194998(n+1))`
-/

namespace A202864.P17647247406713539844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178877 (A194998 (n + 1)).toNat

end

end A202864.P17647247406713539844

/-! ## A202864.P692355620238096481

`A249727(A333788(n+1)-3)`
-/

namespace A202864.P692355620238096481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249727 (A333788 (n + 1) - 3).toNat

end

end A202864.P692355620238096481

/-! ## A202864.P668357535704356900

`A257664(A337883(n+2)+A287378(n))`
-/

namespace A202864.P668357535704356900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257664 (A337883 (n + 2) + A287378 n).toNat

end

end A202864.P668357535704356900

/-! ## A202864.P9087555104514653924

`A018676(A194998(n+1)*A287378(n))`
-/

namespace A202864.P9087555104514653924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018676 (A194998 (n + 1) * A287378 n).toNat

end

end A202864.P9087555104514653924

/-!
# A202865: Number of 3 X 3 0..n arrays with row and column sums one greater than the previous row and column.

The programs for A202865, the canonical program `A202865.P3958445544690292607` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202865 has offset 1).

The definition of A202865 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202865.P3615433705221273344

`ogf((2+30x+6x^2-2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A202865.P3615433705221273344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 30, 6, -2] [1, -6, 15, -20, 15, -6, 1] n

end

end A202865.P3615433705221273344

namespace A202865

/-- `ogf((2+30x+6x^2-2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3615433705221273344.Spec : Prop :=
  ∀ n, P3615433705221273344.a n = A202865 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3615433705221273344.correct : P3615433705221273344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A202865, Nat.add_sub_cancel, A202865.P3615433705221273344.a, A202865.P3958445544690292607.f4, A202865.P3958445544690292607.f3, A202865.P3958445544690292607.f2, A202865.P3958445544690292607.f1, A202865.P3958445544690292607.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A202865

/-! ## A202865.P3958445544690292607

`∑[∑[∑[∑[36*n]]+2]]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202865

/-- `∑[∑[∑[∑[36*n]]+2]]` -/
def P3958445544690292607.Spec : Prop :=
  ∀ n, (P3958445544690292607.a n : ℤ) = A202865 (n + 1)

theorem P3958445544690292607.correct : P3958445544690292607.Spec := by
  intro n
  simp only [A202865, Nat.add_sub_cancel]

end A202865

/-! ## A202865.P17524033782798819020

`A185355(n+2)+∑[A172075(n+1)]`
-/

namespace A202865.P17524033782798819020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185355 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A202865.P17524033782798819020

namespace A202865

/-- `A185355(n+2)+∑[A172075(n+1)]` -/
def P17524033782798819020.Spec : Prop :=
  ∀ n, P17524033782798819020.a n = A202865 (n + 1)

end A202865

/-!
# A202866: Number of 4 X 4 0..n arrays with row and column sums one greater than the previous row and column.

The programs for A202866, there is no canonical definition to state claims against.
-/

/-! ## A202866.P15135703797826997333

`A202864(∑[n+3]+7)`
-/

namespace A202866.P15135703797826997333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A202866.P15135703797826997333

/-!
# A202867: Number of 5 X 5 0..n arrays with row and column sums one greater than the previous row and column.

The programs for A202867, there is no canonical definition to state claims against.
-/

/-! ## A202867.P4935102172474583435

`A202864(A155212(n)+13)`
-/

namespace A202867.P4935102172474583435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202864 (A155212 n + 13).toNat

end

end A202867.P4935102172474583435

/-!
# A202869: Symmetric matrix based on the lower Wythoff sequence, A000201, by antidiagonals.

The programs for A202869, there is no canonical definition to state claims against.
-/

/-! ## A202869.P9005466461906873354

`A340429(n+1)+A001222(A176643(n))`
-/

namespace A202869.P9005466461906873354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340429 (n + 1) + A001222 (A176643 n).toNat

end

end A202869.P9005466461906873354

/-! ## A202869.P7736470713420284953

`A340429(n+1)+A094495(A157221(n))`
-/

namespace A202869.P7736470713420284953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340429 (n + 1) + A094495 (A157221 n).toNat

end

end A202869.P7736470713420284953

/-!
# A202871: Symmetric matrix based on the Lucas sequence, A000032, by antidiagonals.

The programs for A202871, the canonical program `A202871.P13106746787474532375` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202871 has offset 1).

The definition of A202871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202871.P13106746787474532375

`A284115(n+1)+T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A202871

/-- `A284115(n+1)+T(n-2,k-1)` -/
def P13106746787474532375.Spec : Prop :=
  ∀ n, P13106746787474532375.a n = A202871 (n + 1)

theorem P13106746787474532375.correct : P13106746787474532375.Spec := by
  intro n
  simp only [A202871, Nat.add_sub_cancel]

end A202871

/-!
# A202873: Symmetric matrix based on (1,3,7,15,31,...), by antidiagonals.

The programs for A202873, the canonical program `A202873.P12839931593717530244` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202873 has offset 1).

The definition of A202873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202873.P12839931593717530244

`T(n-2,k-1)+(2^(col(n)+1)-1)*(2^(row(n)-col(n)+1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202873

/-- `T(n-2,k-1)+(2^(col(n)+1)-1)*(2^(row(n)-col(n)+1)-1)` -/
def P12839931593717530244.Spec : Prop :=
  ∀ n, P12839931593717530244.a n = (A202873 (n + 1) : ℚ)

end A202873

/-! ## A202873.P7319754845714462046

`A003983(n+1)+2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1)` with `a(0)=1`
-/

namespace A202873.P7319754845714462046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003983 (n + 1) + (2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - 4 * SequenceMachineLib.triUp2Left a n)

end

end A202873.P7319754845714462046

namespace A202873

/-- `A003983(n+1)+2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1)` -/
def P7319754845714462046.Spec : Prop :=
  ∀ n, P7319754845714462046.a n = A202873 (n + 1)

end A202873

/-! ## A202873.P18355221454835330615

`A223317(n+1)-A114294(A223256(n))`
-/

namespace A202873.P18355221454835330615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (n + 1) - A114294 (A223256 n).toNat

end

end A202873.P18355221454835330615

namespace A202873

/-- `A223317(n+1)-A114294(A223256(n))` -/
def P18355221454835330615.Spec : Prop :=
  ∀ n, P18355221454835330615.a n = A202873 (n + 1)

end A202873

/-! ## A202873.P1470425535953716101

`A157933(n)-A056654(A331315(n))`
-/

namespace A202873.P1470425535953716101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157933 n - A056654 (A331315 n).toNat

end

end A202873.P1470425535953716101

namespace A202873

/-- `A157933(n)-A056654(A331315(n))` -/
def P1470425535953716101.Spec : Prop :=
  ∀ n, P1470425535953716101.a n = A202873 (n + 1)

end A202873

/-! ## A202873.P9254429364619591263

`A157933(n)-A319080(A118185(n))`
-/

namespace A202873.P9254429364619591263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157933 n - A319080 (A118185 n).toNat

end

end A202873.P9254429364619591263

namespace A202873

/-- `A157933(n)-A319080(A118185(n))` -/
def P9254429364619591263.Spec : Prop :=
  ∀ n, P9254429364619591263.a n = A202873 (n + 1)

end A202873

/-!
# A202874: Symmetric matrix based on (1,2,3,5,8,13,...), by antidiagonals.

The programs for A202874, there is no canonical definition to state claims against.
-/

/-! ## A202874.P8302983462834742498

`A202503(n+1)+A202453(n+2)-A202452(n+2)`
-/

namespace A202874.P8302983462834742498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202503 (n + 1) + (A202453 (n + 2) - A202452 (n + 2))

end

end A202874.P8302983462834742498

/-! ## A202874.P5140661209363576403

`A106408(n+1)+T(n-2,k-1)` with `a(0)=1, a(1)=2`
-/

namespace A202874.P5140661209363576403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A106408 (n + 1) + SequenceMachineLib.triUp2Left a n

end

end A202874.P5140661209363576403

/-! ## A202874.P8511677466214803065

`A256663(A106408(1+n))`
-/

namespace A202874.P8511677466214803065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256663 (A106408 (1 + n)).toNat

end

end A202874.P8511677466214803065

/-! ## A202874.P4578320602558480534

`A202503(A127739(n+1)+A003983(n+1))`
-/

namespace A202874.P4578320602558480534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202503 (A127739 (n + 1) + A003983 (n + 1)).toNat

end

end A202874.P4578320602558480534

/-! ## A202874.P9216150110491352275

`A316939(n)+A165560(A342889(n))`
-/

namespace A202874.P9216150110491352275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316939 n + A165560 (A342889 n).toNat

end

end A202874.P9216150110491352275

/-!
# A202875: Array: row n shows the coefficients of the characteristic polynomial of the n-th principal submatrix of the symmetric matrix A202874; by antidiagonals.

The programs for A202875, there is no canonical definition to state claims against.
-/

/-! ## A202875.P12543561466461253548

`A202673(n+1)-A051767(A134249(n+1))`
-/

namespace A202875.P12543561466461253548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202673 (n + 1) - A051767 (A134249 (n + 1)).toNat

end

end A202875.P12543561466461253548

/-!
# A202876: Symmetric matrix based on A000071, by antidiagonals.

The programs for A202876, there is no canonical definition to state claims against.
-/

/-! ## A202876.P4255679675432438227

`A379837(n)-A049076(A038234(n))`
-/

namespace A202876.P4255679675432438227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379837 n - A049076 (A038234 n).toNat

end

end A202876.P4255679675432438227

/-! ## A202876.P13145047230343491330

`A379837(n)-A059841(A007749(n+4))`
-/

namespace A202876.P13145047230343491330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379837 n - A059841 (A007749 (n + 4)).toNat

end

end A202876.P13145047230343491330

/-! ## A202876.P10960621766855194129

`A379837(n)-A064547(A394720(n+5))`
-/

namespace A202876.P10960621766855194129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379837 n - A064547 (A394720 (n + 5)).toNat

end

end A202876.P10960621766855194129

/-! ## A202876.P6050491442769910862

`A350254(A157933(n))-1`
-/

namespace A202876.P6050491442769910862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350254 (A157933 n).toNat - 1

end

end A202876.P6050491442769910862

/-! ## A202876.P881638087233623736

`A309077(A316938(n))-2`
-/

namespace A202876.P881638087233623736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309077 (A316938 n).toNat - 2

end

end A202876.P881638087233623736

/-!
# A202878: Expansion of e.g.f.: exp(16*x/(1-x)) / sqrt(1-x^2).

The programs for A202878, the canonical program `A202878.P2254645665031397715` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202878 has offset 0).

The definition of A202878 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202878.P2254645665031397715

`A202879(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A202878

/-- `A202879(n)²` -/
def P2254645665031397715.Spec : Prop :=
  ∀ n, P2254645665031397715.a n = A202878 n

theorem P2254645665031397715.correct : P2254645665031397715.Spec := by
  intro n
  simp only [A202878]

end A202878

/-! ## A202878.P337232093591235525

`∑{#}[floor(n/2), 4^(n-2*#)/2^#*n!/((n-2*#)!*#!)]²`
-/

namespace A202878.P337232093591235525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1).toNat, (4 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) / (2 ^ k : ℚ) * (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * Nat.factorial k : ℚ)) ^ 2

end

end A202878.P337232093591235525

namespace A202878

/-- `∑{#}[floor(n/2), 4^(n-2*#)/2^#*n!/((n-2*#)!*#!)]²` -/
def P337232093591235525.Spec : Prop :=
  ∀ n, P337232093591235525.a n = (A202878 n : ℚ)

end A202878

/-! ## A202878.P11374833640312081295

`∏[(n-1)/a(n-1)+4]²` with `a(0)=1`
-/

namespace A202878.P11374833640312081295
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A202878.P11374833640312081295

namespace A202878

/-- `∏[(n-1)/a(n-1)+4]²` -/
def P11374833640312081295.Spec : Prop :=
  ∀ n, P11374833640312081295.a n = (A202878 n : ℚ)

end A202878

/-! ## A202878.P13471053459183909148

`record[4*a(n-1)+(n-5)*a(n-2)]²` with `a(0)=1, a(1)=0, a(2)=-1, a(3)=0, a(4)=1`
-/

namespace A202878.P13471053459183909148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -1, 0, 1] fun n f1 =>
  4 * f1 (n - 1) + ((n : ℤ) - 5) * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A202878.P13471053459183909148

namespace A202878

/-- `record[4*a(n-1)+(n-5)*a(n-2)]²` -/
def P13471053459183909148.Spec : Prop :=
  ∀ n, P13471053459183909148.a n = A202878 n

end A202878

/-! ## A202878.P8641951884569053552

`∏[(n-1)/a(n-1)+4]*∏[(n-1)/a(n-1)+4]` with `a(0)=1`
-/

namespace A202878.P8641951884569053552
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 4

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  ((n : ℤ) - 1 : ℚ) / f2 (n - 1) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A202878.P8641951884569053552

namespace A202878

/-- `∏[(n-1)/a(n-1)+4]*∏[(n-1)/a(n-1)+4]` -/
def P8641951884569053552.Spec : Prop :=
  ∀ n, P8641951884569053552.a n = (A202878 n : ℚ)

end A202878

/-! ## A202878.P17797668072208191880

`A202879(n)^A040000(n)!`
-/

namespace A202878.P17797668072208191880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202879 n ^ Nat.factorial (A040000 n).toNat

end

end A202878.P17797668072208191880

namespace A202878

/-- `A202879(n)^A040000(n)!` -/
def P17797668072208191880.Spec : Prop :=
  ∀ n, P17797668072208191880.a n = A202878 n

end A202878

/-! ## A202878.P4679520611625575503

`A202879(n)^(2%A083886(n))`
-/

namespace A202878.P4679520611625575503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202879 n : ℚ) ^ (Int.tmod 2 (A083886 n) : ℤ)

end

end A202878.P4679520611625575503

namespace A202878

/-- `A202879(n)^(2%A083886(n))` -/
def P4679520611625575503.Spec : Prop :=
  ∀ n, P4679520611625575503.a n = (A202878 n : ℚ)

end A202878

/-! ## A202878.P2561087896842554628

`A202879(n)^A020639(A000123(n))`
-/

namespace A202878.P2561087896842554628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202879 n : ℚ) ^ (A020639 (A000123 n).toNat : ℤ)

end

end A202878.P2561087896842554628

namespace A202878

/-- `A202879(n)^A020639(A000123(n))` -/
def P2561087896842554628.Spec : Prop :=
  ∀ n, P2561087896842554628.a n = (A202878 n : ℚ)

end A202878

/-! ## A202878.P6499036344346675648

`A202879(n)^A020639(A001316(n))`
-/

namespace A202878.P6499036344346675648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202879 n : ℚ) ^ (A020639 (A001316 n).toNat : ℤ)

end

end A202878.P6499036344346675648

namespace A202878

/-- `A202879(n)^A020639(A001316(n))` -/
def P6499036344346675648.Spec : Prop :=
  ∀ n, P6499036344346675648.a n = (A202878 n : ℚ)

end A202878

/-!
# A202879: E.g.f.: exp(4*x + x^2/2).

The programs for A202879, the canonical program `A202879.P12286200823337711048` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202879 has offset 0).

The definition of A202879 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A202879.P12286200823337711048

`4*a(n-1)+(n-1)*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202879

/-- `4*a(n-1)+(n-1)*a(n-2)` -/
def P12286200823337711048.Spec : Prop :=
  ∀ n, P12286200823337711048.a n = A202879 n

theorem P12286200823337711048.correct : P12286200823337711048.Spec := by
  intro n
  simp only [A202879]

end A202879

/-! ## A202879.P15385819033746161132

`∏[(n-1)/a(n-1)+4]` with `a(0)=1`
-/

namespace A202879.P15385819033746161132
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) / f1 (n - 1) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A202879.P15385819033746161132

namespace A202879

/-- `∏[(n-1)/a(n-1)+4]` -/
def P15385819033746161132.Spec : Prop :=
  ∀ n, P15385819033746161132.a n = (A202879 n : ℚ)

end A202879

/-! ## A202879.P3268846464419123698

`4*a(n-1)-(a(n-2)-n*a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A202879.P3268846464419123698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * a (n - 1) - (a (n - 2) - (n : ℤ) * a (n - 2))

end

end A202879.P3268846464419123698

namespace A202879

/-- `4*a(n-1)-(a(n-2)-n*a(n-2))` -/
def P3268846464419123698.Spec : Prop :=
  ∀ n, P3268846464419123698.a n = A202879 n

end A202879

/-! ## A202879.P299051957794552466

`∑{#}[n, C(n, #)*A202834(#)]`
-/

namespace A202879.P299051957794552466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A202834 k

end

end A202879.P299051957794552466

namespace A202879

/-- `∑{#}[n, C(n, #)*A202834(#)]` -/
def P299051957794552466.Spec : Prop :=
  ∀ n, P299051957794552466.a n = A202879 n

end A202879

/-! ## A202879.P17085539280151859940

`sqrt(A202878(n))`
-/

namespace A202879.P17085539280151859940
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A202878 n : ℝ)

end

end A202879.P17085539280151859940

namespace A202879

/-- `sqrt(A202878(n))` -/
def P17085539280151859940.Spec : Prop :=
  ∀ n, P17085539280151859940.a n = (A202879 n : ℝ)

end A202879

/-! ## A202879.P12490169305580751737

`root(A202878(n), A040000(n))`
-/

namespace A202879.P12490169305580751737
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202878 n : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A202879.P12490169305580751737

namespace A202879

/-- `root(A202878(n), A040000(n))` -/
def P12490169305580751737.Spec : Prop :=
  ∀ n, P12490169305580751737.a n = (A202879 n : ℝ)

end A202879

/-! ## A202879.P10953020656070618385

`root(A202878(n), A004277(n))^n`
-/

namespace A202879.P10953020656070618385
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A202878 n : ℝ) ^ (1 / (A004277 n : ℝ))) ^ n

end

end A202879.P10953020656070618385

namespace A202879

/-- `root(A202878(n), A004277(n))^n` -/
def P10953020656070618385.Spec : Prop :=
  ∀ n, P10953020656070618385.a n = (A202879 n : ℝ)

end A202879

/-! ## A202879.P275775760779936765

`∑{#}[floor(n/2), 4^(n-2*#)/2^#*n!/((n-2*#)!*#!)]`
-/

namespace A202879.P275775760779936765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (4 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) / (2 ^ k : ℚ) * (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * Nat.factorial k : ℚ)

end

end A202879.P275775760779936765

namespace A202879

/-- `∑{#}[floor(n/2), 4^(n-2*#)/2^#*n!/((n-2*#)!*#!)]` -/
def P275775760779936765.Spec : Prop :=
  ∀ n, P275775760779936765.a n = (A202879 n : ℚ)

end A202879

/-!
# A202881: Number of n X n 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202881, there is no canonical definition to state claims against.
-/

/-! ## A202881.P1313859495150390921

`A202889((n+1)²+n²)`
-/

namespace A202881.P1313859495150390921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 ((n + 1) ^ 2 + n ^ 2)

end

end A202881.P1313859495150390921

/-!
# A202882: Number of n X 1 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202882, the canonical program `A202882.P17849248709654072089` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202882 has offset 1).

The definition of A202882 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 263 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202882.P3028985969598951052

`ogf((1+3x^2+x^4)/(1-3x+3x^2-4x^3+x^4-x^5))`
-/

namespace A202882.P3028985969598951052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3, 0, 1] [1, -3, 3, -4, 1, -1] n

end

end A202882.P3028985969598951052

namespace A202882

/-- `ogf((1+3x^2+x^4)/(1-3x+3x^2-4x^3+x^4-x^5))` -/
def P3028985969598951052.Spec : Prop :=
  ∀ n, P3028985969598951052.a n = A202882 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3028985969598951052.correct : P3028985969598951052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A202882, Nat.add_sub_cancel, A202882.P3028985969598951052.a, A202882.P17849248709654072089.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A202882

/-! ## A202882.P17849248709654072089

`3*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=22, a(4)=51`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202882

/-- `3*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)+a(n-5)` -/
def P17849248709654072089.Spec : Prop :=
  ∀ n, P17849248709654072089.a n = A202882 (n + 1)

theorem P17849248709654072089.correct : P17849248709654072089.Spec := by
  intro n
  simp only [A202882, Nat.add_sub_cancel]

end A202882

/-! ## A202882.P17735020484785249586

`record[gcd(A217883(n+1), A319797(n))]`
-/

namespace A202882.P17735020484785249586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A217883 (n + 1)) (A319797 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202882.P17735020484785249586

namespace A202882

/-- `record[gcd(A217883(n+1), A319797(n))]` -/
def P17735020484785249586.Spec : Prop :=
  ∀ n, (P17735020484785249586.a n : ℤ) = A202882 (n + 1)

end A202882

/-! ## A202882.P5001228700084976691

`record[and(A185331(n), A217883(n+1))]`
-/

namespace A202882.P5001228700084976691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A185331 n) (A217883 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202882.P5001228700084976691

namespace A202882

/-- `record[and(A185331(n), A217883(n+1))]` -/
def P5001228700084976691.Spec : Prop :=
  ∀ n, P5001228700084976691.a n = A202882 (n + 1)

end A202882

/-! ## A202882.P9490186943510306878

`record[A217883(n+10)%A217954(n+11)]`
-/

namespace A202882.P9490186943510306878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A217883 (n + 10)) (A217954 (n + 11))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202882.P9490186943510306878

namespace A202882

/-- `record[A217883(n+10)%A217954(n+11)]` -/
def P9490186943510306878.Spec : Prop :=
  ∀ n, P9490186943510306878.a n = A202882 (n + 1)

end A202882

/-!
# A202883: Number of n X 2 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202883, the canonical program `A202883.P10323382228774562312` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A202883 has offset 1).

The definition of A202883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A202883.P10323382228774562312

`ogf((3+17x+49x^2+51x^3+36x^4)/(1-6x-2x^2-46x^3-25x^4-36x^5))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A202883

/-- `ogf((3+17x+49x^2+51x^3+36x^4)/(1-6x-2x^2-46x^3-25x^4-36x^5))` -/
def P10323382228774562312.Spec : Prop :=
  ∀ n, P10323382228774562312.a n = A202883 (n + 1)

theorem P10323382228774562312.correct : P10323382228774562312.Spec := by
  intro n
  simp only [A202883, Nat.add_sub_cancel]

end A202883

/-! ## A202883.P12540786992971922665

`A202889(∑[n+1]+2)`
-/

namespace A202883.P12540786992971922665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A202883.P12540786992971922665

namespace A202883

/-- `A202889(∑[n+1]+2)` -/
def P12540786992971922665.Spec : Prop :=
  ∀ n, P12540786992971922665.a n = A202883 (n + 1)

end A202883

/-! ## A202883.P9821050779077553441

`record[gcd(A073200(n), A202889(n+3))]`
-/

namespace A202883.P9821050779077553441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073200 n) (A202889 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202883.P9821050779077553441

namespace A202883

/-- `record[gcd(A073200(n), A202889(n+3))]` -/
def P9821050779077553441.Spec : Prop :=
  ∀ n, (P9821050779077553441.a n : ℤ) = A202883 (n + 1)

end A202883

/-! ## A202883.P3524879582726840386

`record[root(A202889(n+3), A325007(n+1))]`
-/

namespace A202883.P3524879582726840386
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A202889 (n + 3) : ℝ) ^ (1 / (A325007 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202883.P3524879582726840386

namespace A202883

/-- `record[root(A202889(n+3), A325007(n+1))]` -/
def P3524879582726840386.Spec : Prop :=
  ∀ n, P3524879582726840386.a n = (A202883 (n + 1) : ℝ)

end A202883

/-! ## A202883.P427420877105752841

`record[A202889(Δ[A003453(n+5)])]`
-/

namespace A202883.P427420877105752841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202883.P427420877105752841

namespace A202883

/-- `record[A202889(Δ[A003453(n+5)])]` -/
def P427420877105752841.Spec : Prop :=
  ∀ n, P427420877105752841.a n = A202883 (n + 1)

end A202883

/-!
# A202884: Number of nX3 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202884, there is no canonical definition to state claims against.
-/

/-! ## A202884.P7427521431702575875

`A202889(∑[n+2]+4)`
-/

namespace A202884.P7427521431702575875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A202884.P7427521431702575875

/-!
# A202885: Number of nX4 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202885, there is no canonical definition to state claims against.
-/

/-! ## A202885.P12470406866157887329

`A202889(A141214(n)+7)`
-/

namespace A202885.P12470406866157887329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A141214 n + 7).toNat

end

end A202885.P12470406866157887329

/-! ## A202885.P16790968014726442675

`A202889(A141214(n+1))`
-/

namespace A202885.P16790968014726442675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A141214 (n + 1)).toNat

end

end A202885.P16790968014726442675

/-!
# A202886: Number of nX5 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202886, there is no canonical definition to state claims against.
-/

/-! ## A202886.P2590309110470956825

`A202889(A167499(n+3))`
-/

namespace A202886.P2590309110470956825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A167499 (n + 3)).toNat

end

end A202886.P2590309110470956825

/-! ## A202886.P1205147106799416807

`A202889(A374005(n+1))`
-/

namespace A202886.P1205147106799416807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A374005 (n + 1)).toNat

end

end A202886.P1205147106799416807

/-!
# A202887: Number of nX6 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202887, there is no canonical definition to state claims against.
-/

/-! ## A202887.P5902278768742431209

`A202889(A374007(n+1))`
-/

namespace A202887.P5902278768742431209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A374007 (n + 1)).toNat

end

end A202887.P5902278768742431209

/-!
# A202888: Number of nX7 0..2 arrays with every nonzero element less than or equal to some horizontal or vertical neighbor.

The programs for A202888, there is no canonical definition to state claims against.
-/

/-! ## A202888.P10477140491766094384

`A202889(eq[8, A131818(n+1)])`
-/

namespace A202888.P10477140491766094384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A202888.P10477140491766094384

/-! ## A202888.P15284363740247693320

`A202889(A374008(n+1))`
-/

namespace A202888.P15284363740247693320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202889 (A374008 (n + 1)).toNat

end

end A202888.P15284363740247693320

/-!
# A202890: Number of (n+2) X (n+2) binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202890, there is no canonical definition to state claims against.
-/

/-! ## A202890.P12856555348011097146

`A202898(∑[4*n]+1)`
-/

namespace A202890.P12856555348011097146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A202890.P12856555348011097146

/-! ## A202890.P6654234389591175469

`record[gcd(A114327(n), A202898(n+1))]`
-/

namespace A202890.P6654234389591175469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A202898 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202890.P6654234389591175469

/-!
# A202891: Number of (n+2)X3 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202891, there is no canonical definition to state claims against.
-/

/-! ## A202891.P4308762810039988419

`A202898(∑[n]+1)`
-/

namespace A202891.P4308762810039988419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A202891.P4308762810039988419

/-! ## A202891.P6735895009623892153

`record[A202898(n+1)/A056940(n)]`
-/

namespace A202891.P6735895009623892153
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202898 (n + 1) : ℚ) / (A056940 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202891.P6735895009623892153

/-! ## A202891.P4549752698956075423

`record[A202898(n+1)/A063007(n)]`
-/

namespace A202891.P4549752698956075423
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202898 (n + 1) : ℚ) / (A063007 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202891.P4549752698956075423

/-! ## A202891.P9552933097186430995

`record[gcd(A002262(n), A202898(n+1))]`
-/

namespace A202891.P9552933097186430995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A202898 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202891.P9552933097186430995

/-! ## A202891.P11445711755949551441

`record[(2-A007318(n))*A202898(n+1)]`
-/

namespace A202891.P11445711755949551441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A007318 n) * A202898 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202891.P11445711755949551441

/-!
# A202892: Number of (n+2) X 4 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202892, there is no canonical definition to state claims against.
-/

/-! ## A202892.P590649169382518256

`A202898(∑[n+1]+2)`
-/

namespace A202892.P590649169382518256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A202892.P590649169382518256

/-! ## A202892.P1867950369230274192

`record[gcd(A002262(n), A202898(n+2))]`
-/

namespace A202892.P1867950369230274192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A202898 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202892.P1867950369230274192

/-! ## A202892.P16445992372950152829

`record[A202898(A133263(A028242(n)))]`
-/

namespace A202892.P16445992372950152829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A133263 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202892.P16445992372950152829

/-! ## A202892.P3940195458236696433

`record[A202898(A133263(A123108(n)))]`
-/

namespace A202892.P3940195458236696433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A133263 (A123108 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202892.P3940195458236696433

/-!
# A202893: Number of (n+2)X5 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202893, there is no canonical definition to state claims against.
-/

/-! ## A202893.P12277515453630964194

`A202898(∑[n+2]+4)`
-/

namespace A202893.P12277515453630964194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A202893.P12277515453630964194

/-!
# A202894: Number of (n+2)X6 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202894, there is no canonical definition to state claims against.
-/

/-! ## A202894.P296785628849529052

`A202898(A141214(n)+7)`
-/

namespace A202894.P296785628849529052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A141214 n + 7).toNat

end

end A202894.P296785628849529052

/-! ## A202894.P5532297797225389213

`A202898(A141214(n+1))`
-/

namespace A202894.P5532297797225389213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A141214 (n + 1)).toNat

end

end A202894.P5532297797225389213

/-!
# A202895: Number of (n+2)X7 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202895, there is no canonical definition to state claims against.
-/

/-! ## A202895.P5447764129083996344

`A202898(A167499(n+3))`
-/

namespace A202895.P5447764129083996344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A167499 (n + 3)).toNat

end

end A202895.P5447764129083996344

/-! ## A202895.P1001466853302446351

`A202898(A374005(n+1))`
-/

namespace A202895.P1001466853302446351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A374005 (n + 1)).toNat

end

end A202895.P1001466853302446351

/-!
# A202896: Number of (n+2)X8 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202896, there is no canonical definition to state claims against.
-/

/-! ## A202896.P253986782708080641

`A202898(A166136(n+4))`
-/

namespace A202896.P253986782708080641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A166136 (n + 4)).toNat

end

end A202896.P253986782708080641

/-! ## A202896.P6078369083495828444

`A202898(A374007(n+1))`
-/

namespace A202896.P6078369083495828444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A374007 (n + 1)).toNat

end

end A202896.P6078369083495828444

/-!
# A202897: Number of (n+2)X9 binary arrays avoiding patterns 001 and 010 in rows, columns and nw-to-se diagonals.

The programs for A202897, there is no canonical definition to state claims against.
-/

/-! ## A202897.P34598564602588924

`A202898(A056119(n)+28)`
-/

namespace A202897.P34598564602588924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A056119 n + 28).toNat

end

end A202897.P34598564602588924

/-! ## A202897.P10017589635085983861

`A202898(A374008(n+1))`
-/

namespace A202897.P10017589635085983861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202898 (A374008 (n + 1)).toNat

end

end A202897.P10017589635085983861

/-!
# A202899: Number of n X n 0..1 arrays with every one equal to some NW, E or S neighbor.

The programs for A202899, there is no canonical definition to state claims against.
-/

/-! ## A202899.P10644153987526046806

`A202906(∑[4*n]+1)`
-/

namespace A202899.P10644153987526046806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202906 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A202899.P10644153987526046806

/-! ## A202899.P5129107399127839103

`record[gcd(A114327(n), A202906(n+1))]`
-/

namespace A202899.P5129107399127839103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A202906 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A202899.P5129107399127839103

