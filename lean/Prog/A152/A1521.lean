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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A152100: Expansion of g.f. 1 - 2*x*(-7 - 10*x + x^2)/(x - 1)^4.

The programs for A152100, the canonical program `A152100.P13212621274012771880` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152100 has offset 0).

The definition of A152100 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+10x+26x^2-6x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` (program `A152100.P13212621274012771880`, by `A152100.P13212621274012771880.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152100.P13212621274012771880

`ogf((1+10x+26x^2-6x^3+x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152100

/-- `ogf((1+10x+26x^2-6x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P13212621274012771880.Spec : Prop :=
  ∀ n, P13212621274012771880.a n = A152100 n

theorem P13212621274012771880.correct : P13212621274012771880.Spec := by
  intro n
  simp only [A152100]

end A152100

/-! ## A152100.P1025638002067290302

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=14, a(2)=76, a(3)=218, a(4)=472`
-/

namespace A152100.P1025638002067290302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14, 76, 218, 472] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A152100.P1025638002067290302

namespace A152100

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1025638002067290302.Spec : Prop :=
  ∀ n, P1025638002067290302.a n = A152100 n

/-- Found by the tactic `generating_function`. -/
theorem P1025638002067290302.correct : P1025638002067290302.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152100, Nat.add_sub_cancel, A152100.P1025638002067290302.a, A152100.P13212621274012771880.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152100

/-! ## A152100.P8115644921252801799

`A035471(n)+C(4*n, 2)`
-/

namespace A152100.P8115644921252801799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035471 n + (Nat.choose (4 * n) 2 : ℤ)

end

end A152100.P8115644921252801799

namespace A152100

/-- `A035471(n)+C(4*n, 2)` -/
def P8115644921252801799.Spec : Prop :=
  ∀ n, P8115644921252801799.a n = A152100 n

end A152100

/-! ## A152100.P11212342926724511152

`A035471(n)+A014635(n)`
-/

namespace A152100.P11212342926724511152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035471 n + A014635 n

end

end A152100.P11212342926724511152

namespace A152100

/-- `A035471(n)+A014635(n)` -/
def P11212342926724511152.Spec : Prop :=
  ∀ n, P11212342926724511152.a n = A152100 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11212342926724511152.correct : P11212342926724511152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152100, Nat.add_sub_cancel, A152100.P11212342926724511152.a, A152100.P13212621274012771880.a, A014635, A014635.P12617269699985302371.a, A035471, A035471.P11443095032712327449.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 10, 26, -6, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A152100

/-! ## A152100.P12452258396669136711

`A139271(n)+A001386(n)`
-/

namespace A152100.P12452258396669136711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139271 n + A001386 n

end

end A152100.P12452258396669136711

namespace A152100

/-- `A139271(n)+A001386(n)` -/
def P12452258396669136711.Spec : Prop :=
  ∀ n, P12452258396669136711.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12452258396669136711.correct : P12452258396669136711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P12452258396669136711.a, A152100.P13212621274012771880.a] [A001386, A001386.P3145657325654465222.a, A139271, A139271.P9268409364969855600.a, A035471, A035471.P11443095032712327449.a]

end A152100

/-! ## A152100.P7487285890968284230

`A001386(n)+2*A001107(n)`
-/

namespace A152100.P7487285890968284230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001386 n + 2 * A001107 n

end

end A152100.P7487285890968284230

namespace A152100

/-- `A001386(n)+2*A001107(n)` -/
def P7487285890968284230.Spec : Prop :=
  ∀ n, P7487285890968284230.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7487285890968284230.correct : P7487285890968284230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P7487285890968284230.a, A152100.P13212621274012771880.a] [A001107, A001107.P15766833630772781234.a, A001386, A001386.P3145657325654465222.a, A035471, A035471.P11443095032712327449.a]

end A152100

/-! ## A152100.P6620326821179479339

`A068377(n+1)+∑[A152750(n)]`
-/

namespace A152100.P6620326821179479339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152750 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068377 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152100.P6620326821179479339

namespace A152100

/-- `A068377(n+1)+∑[A152750(n)]` -/
def P6620326821179479339.Spec : Prop :=
  ∀ n, P6620326821179479339.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6620326821179479339.correct : P6620326821179479339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P6620326821179479339.f1, A152100.P6620326821179479339.a, A152100.P13212621274012771880.a] [A068377, A068377.P14171198910882807529.a, A152750, A152750.P9324821272604293728.a]

end A152100

/-! ## A152100.P3883789968140460147

`A063496(n+1)-A016813(n)%A063496(n+1)`
-/

namespace A152100.P3883789968140460147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063496 (n + 1) - Int.tmod (A016813 n) (A063496 (n + 1))

end

end A152100.P3883789968140460147

namespace A152100

/-- `A063496(n+1)-A016813(n)%A063496(n+1)` -/
def P3883789968140460147.Spec : Prop :=
  ∀ n, P3883789968140460147.a n = A152100 n

end A152100

/-! ## A152100.P551425291894997123

`A006331(2*n)+A004277(n)²`
-/

namespace A152100.P551425291894997123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (2 * n) + A004277 n ^ 2

end

end A152100.P551425291894997123

namespace A152100

/-- `A006331(2*n)+A004277(n)²` -/
def P551425291894997123.Spec : Prop :=
  ∀ n, P551425291894997123.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P551425291894997123.correct : P551425291894997123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P551425291894997123.a, A152100.P13212621274012771880.a] [A004277, A004277.P16884561295845951342.a, A006331, A006331.P17861476964948562924.a]

end A152100

/-! ## A152100.P17144442580580734307

`A006331(2*n)+A004275(n+1)²`
-/

namespace A152100.P17144442580580734307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (2 * n) + A004275 (n + 1) ^ 2

end

end A152100.P17144442580580734307

namespace A152100

/-- `A006331(2*n)+A004275(n+1)²` -/
def P17144442580580734307.Spec : Prop :=
  ∀ n, P17144442580580734307.a n = A152100 n

end A152100

/-! ## A152100.P4249099584308187727

`A006331(2*n)+A028310(2*n)²`
-/

namespace A152100.P4249099584308187727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (2 * n) + A028310 (2 * n) ^ 2

end

end A152100.P4249099584308187727

namespace A152100

/-- `A006331(2*n)+A028310(2*n)²` -/
def P4249099584308187727.Spec : Prop :=
  ∀ n, P4249099584308187727.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4249099584308187727.correct : P4249099584308187727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P4249099584308187727.a, A152100.P13212621274012771880.a] [A006331, A006331.P17861476964948562924.a, A028310, A028310.P18130301328277559831.a]

end A152100

/-! ## A152100.P1978081614938106262

`A006071(Δ[n²])`
-/

namespace A152100.P1978081614938106262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006071 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A152100.P1978081614938106262

namespace A152100

/-- `A006071(Δ[n²])` -/
def P1978081614938106262.Spec : Prop :=
  ∀ n, P1978081614938106262.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1978081614938106262.correct : P1978081614938106262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P1978081614938106262.f1, A152100.P1978081614938106262.a, A152100.P13212621274012771880.a] [A006071, A006071.P736388771912850176.a]

end A152100

/-! ## A152100.P1210066707069328948

`record[(n+1)%2*A006071(n+1)]`
-/

namespace A152100.P1210066707069328948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) * A006071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152100.P1210066707069328948

namespace A152100

/-- `record[(n+1)%2*A006071(n+1)]` -/
def P1210066707069328948.Spec : Prop :=
  ∀ n, P1210066707069328948.a n = A152100 n

end A152100

/-! ## A152100.P4191851716781832663

`A294473(2*n+1)+A004277(n)²`
-/

namespace A152100.P4191851716781832663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294473 (2 * n + 1) + A004277 n ^ 2

end

end A152100.P4191851716781832663

namespace A152100

/-- `A294473(2*n+1)+A004277(n)²` -/
def P4191851716781832663.Spec : Prop :=
  ∀ n, P4191851716781832663.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4191851716781832663.correct : P4191851716781832663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P4191851716781832663.a, A152100.P13212621274012771880.a] [A004277, A004277.P16884561295845951342.a, A294473, A294473.P13798028006280597171.a, A294286, A294286.P1159909132348186440.a]

end A152100

/-! ## A152100.P293365768856828972

`A050297(2*(n+1))-A117662(2*n)`
-/

namespace A152100.P293365768856828972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050297 (2 * (n + 1)) - A117662 (2 * n)

end

end A152100.P293365768856828972

namespace A152100

/-- `A050297(2*(n+1))-A117662(2*n)` -/
def P293365768856828972.Spec : Prop :=
  ∀ n, P293365768856828972.a n = A152100 n

end A152100

/-! ## A152100.P9732997109044239590

`A253909(2*n)+2*A000330(2*n)`
-/

namespace A152100.P9732997109044239590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 (2 * n) + 2 * A000330 (2 * n)

end

end A152100.P9732997109044239590

namespace A152100

/-- `A253909(2*n)+2*A000330(2*n)` -/
def P9732997109044239590.Spec : Prop :=
  ∀ n, P9732997109044239590.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9732997109044239590.correct : P9732997109044239590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P9732997109044239590.a, A152100.P13212621274012771880.a] [A000330, A000330.P6574240937923917945.a, A253909, A253909.P4396033400827970723.a]

end A152100

/-! ## A152100.P13994310206734715268

`∑[A004277(2*n)²]-A153152(2*n)`
-/

namespace A152100.P13994310206734715268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A153152 (2 * n)

end

end A152100.P13994310206734715268

namespace A152100

/-- `∑[A004277(2*n)²]-A153152(2*n)` -/
def P13994310206734715268.Spec : Prop :=
  ∀ n, P13994310206734715268.a n = A152100 n

end A152100

/-! ## A152100.P3381101370229855714

`record[A006331(A153733(n+1))+(n+1)²]`
-/

namespace A152100.P3381101370229855714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (A153733 (n + 1)).toNat + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152100.P3381101370229855714

namespace A152100

/-- `record[A006331(A153733(n+1))+(n+1)²]` -/
def P3381101370229855714.Spec : Prop :=
  ∀ n, P3381101370229855714.a n = A152100 n

end A152100

/-! ## A152100.P16092630127358222876

`A006331(2*n)+A131055(2*n+1)²`
-/

namespace A152100.P16092630127358222876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 (2 * n) + A131055 (2 * n + 1) ^ 2

end

end A152100.P16092630127358222876

namespace A152100

/-- `A006331(2*n)+A131055(2*n+1)²` -/
def P16092630127358222876.Spec : Prop :=
  ∀ n, P16092630127358222876.a n = A152100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16092630127358222876.correct : P16092630127358222876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152100] [A152100.P16092630127358222876.a, A152100.P13212621274012771880.a] [A006331, A006331.P17861476964948562924.a, A131055, A131055.P11987687020621173505.a]

end A152100

/-!
# A152101: a(n)=16^n - 3*2^(2*n - 1) - 1.

The programs for A152101, the canonical program `A152101.P262158236683253562` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152101 has offset 1).

The definition of A152101 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A152101.anchor (n : ℕ) : (A152101 (n + 1) : ℚ) = (16 ^ (n + 1) : ℚ) - 3 * (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ) - 1` in `Proof.A152.A152101`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152101.P262158236683253562

`16^(n+1)-3*2^(2*(n+1)-1)-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152101

/-- `16^(n+1)-3*2^(2*(n+1)-1)-1` -/
def P262158236683253562.Spec : Prop :=
  ∀ n, P262158236683253562.a n = (A152101 (n + 1) : ℚ)

end A152101

/-! ## A152101.P16650168049286126023

`A220236(Δ[n²])`
-/

namespace A152101.P16650168049286126023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220236 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A152101.P16650168049286126023

namespace A152101

/-- `A220236(Δ[n²])` -/
def P16650168049286126023.Spec : Prop :=
  ∀ n, P16650168049286126023.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P793461559946120352

`record[gcd(n%2, A220236(n+1))]`
-/

namespace A152101.P793461559946120352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A220236 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152101.P793461559946120352

namespace A152101

/-- `record[gcd(n%2, A220236(n+1))]` -/
def P793461559946120352.Spec : Prop :=
  ∀ n, (P793461559946120352.a n : ℤ) = A152101 (n + 1)

end A152101

/-! ## A152101.P1609964998668666081

`record[A220236((n+1)/2^val(n+1, 2))]`
-/

namespace A152101.P1609964998668666081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220236 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152101.P1609964998668666081

namespace A152101

/-- `record[A220236((n+1)/2^val(n+1, 2))]` -/
def P1609964998668666081.Spec : Prop :=
  ∀ n, P1609964998668666081.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P3675254594102120600

`A083420(n)*A087289(n+1)`
-/

namespace A152101.P3675254594102120600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n * A087289 (n + 1)

end

end A152101.P3675254594102120600

namespace A152101

/-- `A083420(n)*A087289(n+1)` -/
def P3675254594102120600.Spec : Prop :=
  ∀ n, P3675254594102120600.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P111587543069793019

`A084181(2*n)*A087289(n+1)`
-/

namespace A152101.P111587543069793019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084181 (2 * n) * A087289 (n + 1)

end

end A152101.P111587543069793019

namespace A152101

/-- `A084181(2*n)*A087289(n+1)` -/
def P111587543069793019.Spec : Prop :=
  ∀ n, P111587543069793019.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P10166360966928459074

`A087289(n+1)*A107663(2*n)`
-/

namespace A152101.P10166360966928459074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087289 (n + 1) * A107663 (2 * n)

end

end A152101.P10166360966928459074

namespace A152101

/-- `A087289(n+1)*A107663(2*n)` -/
def P10166360966928459074.Spec : Prop :=
  ∀ n, P10166360966928459074.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P11716412874704933376

`A087289(n+1)*A279872(2*n)`
-/

namespace A152101.P11716412874704933376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087289 (n + 1) * A279872 (2 * n)

end

end A152101.P11716412874704933376

namespace A152101

/-- `A087289(n+1)*A279872(2*n)` -/
def P11716412874704933376.Spec : Prop :=
  ∀ n, P11716412874704933376.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P6849586749521065071

`A087289(n+1)*A282413(2*n)`
-/

namespace A152101.P6849586749521065071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087289 (n + 1) * A282413 (2 * n)

end

end A152101.P6849586749521065071

namespace A152101

/-- `A087289(n+1)*A282413(2*n)` -/
def P6849586749521065071.Spec : Prop :=
  ∀ n, P6849586749521065071.a n = A152101 (n + 1)

end A152101

/-! ## A152101.P2062681807453865938

`A087289(n+1)*A282414(2*n)`
-/

namespace A152101.P2062681807453865938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087289 (n + 1) * A282414 (2 * n)

end

end A152101.P2062681807453865938

namespace A152101

/-- `A087289(n+1)*A282414(2*n)` -/
def P2062681807453865938.Spec : Prop :=
  ∀ n, P2062681807453865938.a n = A152101 (n + 1)

end A152101

/-!
# A152103: a(n) = 2^n*Product_{k=1..floor((n-1)/2)} (1 + 2*cos(k*Pi/n)^2 + 4*cos(k*Pi/n)^4).

The programs for A152103, the canonical program `A152103.P17665733262846699091` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152103 has offset 0).

The definition of A152103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152103.P2131224346657817773

`ogf((1-4x^2-4x^3+x^4)/(1-2x-4x^2-2x^3+x^4))`
-/

namespace A152103.P2131224346657817773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, -4, 1] [1, -2, -4, -2, 1] n

end

end A152103.P2131224346657817773

namespace A152103

/-- `ogf((1-4x^2-4x^3+x^4)/(1-2x-4x^2-2x^3+x^4))` -/
def P2131224346657817773.Spec : Prop :=
  ∀ n, P2131224346657817773.a n = A152103 n

/-- Found by the tactic `generating_function`. -/
theorem P2131224346657817773.correct : P2131224346657817773.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152103, Nat.add_sub_cancel, A152103.P2131224346657817773.a, A152103.P17665733262846699091.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152103

/-! ## A152103.P17665733262846699091

`2*a(n-1)+4*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=14, a(4)=48`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152103

/-- `2*a(n-1)+4*a(n-2)+2*a(n-3)-a(n-4)` -/
def P17665733262846699091.Spec : Prop :=
  ∀ n, P17665733262846699091.a n = A152103 n

theorem P17665733262846699091.correct : P17665733262846699091.Spec := by
  intro n
  simp only [A152103]

end A152103

/-! ## A152103.P5194733653472592868

`A320536(A059505(n+1)+A001700(n))`
-/

namespace A152103.P5194733653472592868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320536 (A059505 (n + 1) + A001700 n).toNat

end

end A152103.P5194733653472592868

namespace A152103

/-- `A320536(A059505(n+1)+A001700(n))` -/
def P5194733653472592868.Spec : Prop :=
  ∀ n, P5194733653472592868.a n = A152103 n

end A152103

/-!
# A152104: Quartic product sequence: a(n) = 2^n*Product_{k=1..(n-1)/2} (1 + m*cos(k*Pi/n)^2 + q*cos(k*Pi/n)^4), with m=6, q=4.

The programs for A152104, the canonical program `A152104.P13961370599622570382` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152104 has offset 0).

The definition of A152104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152104.P13961370599622570382

`ogf((1-8x^2-4x^3+x^4)/(1-2x-8x^2-2x^3+x^4))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152104

/-- `ogf((1-8x^2-4x^3+x^4)/(1-2x-8x^2-2x^3+x^4))` -/
def P13961370599622570382.Spec : Prop :=
  ∀ n, P13961370599622570382.a n = A152104 n

theorem P13961370599622570382.correct : P13961370599622570382.Spec := by
  intro n
  simp only [A152104]

end A152104

/-! ## A152104.P11710208039301500723

`A008611(A000302(n)-A335265(n))`
-/

namespace A152104.P11710208039301500723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A000302 n - A335265 n).toNat

end

end A152104.P11710208039301500723

namespace A152104

/-- `A008611(A000302(n)-A335265(n))` -/
def P11710208039301500723.Spec : Prop :=
  ∀ n, P11710208039301500723.a n = A152104 n

end A152104

/-! ## A152104.P8278829558913424614

`A047849(n)-A193531(A229468(n+4))`
-/

namespace A152104.P8278829558913424614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n - A193531 (A229468 (n + 4)).toNat

end

end A152104.P8278829558913424614

namespace A152104

/-- `A047849(n)-A193531(A229468(n+4))` -/
def P8278829558913424614.Spec : Prop :=
  ∀ n, P8278829558913424614.a n = A152104 n

end A152104

/-!
# A152105: a(n) = (10^n + 6^n)/2.

The programs for A152105, the canonical program `A152105.P10151609398638126997` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152105 has offset 0).

The definition of A152105 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10^n+6^n)/2` (program `A152105.P17503040197551720578`, by `A152105.P17503040197551720578.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152105.P491319805996839071

`ogf((1-8x)/(1-16x+60x^2))`
-/

namespace A152105.P491319805996839071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -16, 60] n

end

end A152105.P491319805996839071

namespace A152105

/-- `ogf((1-8x)/(1-16x+60x^2))` -/
def P491319805996839071.Spec : Prop :=
  ∀ n, P491319805996839071.a n = A152105 n

/-- Found by the tactic `generating_function`. -/
theorem P491319805996839071.correct : P491319805996839071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152105, Nat.add_sub_cancel, A152105.P491319805996839071.a, A152105.P10151609398638126997.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152105

/-! ## A152105.P10151609398638126997

`16*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=8`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152105

/-- `16*a(n-1)-60*a(n-2)` -/
def P10151609398638126997.Spec : Prop :=
  ∀ n, P10151609398638126997.a n = A152105 n

theorem P10151609398638126997.correct : P10151609398638126997.Spec := by
  intro n
  simp only [A152105]

end A152105

/-! ## A152105.P1593038358374428299

`2^n*A081186(n)`
-/

namespace A152105.P1593038358374428299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A081186 n

end

end A152105.P1593038358374428299

namespace A152105

/-- `2^n*A081186(n)` -/
def P1593038358374428299.Spec : Prop :=
  ∀ n, P1593038358374428299.a n = A152105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1593038358374428299.correct : P1593038358374428299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152105] [A152105.P1593038358374428299.a, A152105.P10151609398638126997.a] [A081186, A081186.P6048156065260451589.a]

end A152105

/-! ## A152105.P17503040197551720578

`(10^n+6^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152105.P17503040197551720578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 ^ n + 6 ^ n : ℚ) / 2

end

end A152105.P17503040197551720578

namespace A152105

/-- `(10^n+6^n)/2` -/
def P17503040197551720578.Spec : Prop :=
  ∀ n, P17503040197551720578.a n = (A152105 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17503040197551720578.correct : P17503040197551720578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152105, Nat.add_sub_cancel, A152105.P17503040197551720578.a, A152105.P10151609398638126997.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152105, Nat.add_sub_cancel, A152105.P17503040197551720578.a, A152105.P10151609398638126997.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152105

/-! ## A152105.P9300416952293637500

`2^(n-1)*A074606(n)`
-/

namespace A152105.P9300416952293637500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A074606 n : ℚ)

end

end A152105.P9300416952293637500

namespace A152105

/-- `2^(n-1)*A074606(n)` -/
def P9300416952293637500.Spec : Prop :=
  ∀ n, P9300416952293637500.a n = (A152105 n : ℚ)

end A152105

/-! ## A152105.P2829451239782186445

`A081203(n)+A081189(n)`
-/

namespace A152105.P2829451239782186445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 n + A081189 n

end

end A152105.P2829451239782186445

namespace A152105

/-- `A081203(n)+A081189(n)` -/
def P2829451239782186445.Spec : Prop :=
  ∀ n, P2829451239782186445.a n = A152105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2829451239782186445.correct : P2829451239782186445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152105] [A152105.P2829451239782186445.a, A152105.P10151609398638126997.a] [A081189, A081189.P3226669651347905204.a, A081203, A081203.P10701753157426835903.a]

end A152105

/-! ## A152105.P10110815746535598292

`A060531(n)-A081201(n)`
-/

namespace A152105.P10110815746535598292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060531 n - A081201 n

end

end A152105.P10110815746535598292

namespace A152105

/-- `A060531(n)-A081201(n)` -/
def P10110815746535598292.Spec : Prop :=
  ∀ n, P10110815746535598292.a n = A152105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10110815746535598292.correct : P10110815746535598292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152105] [A152105.P10110815746535598292.a, A152105.P10151609398638126997.a] [A060531, A060531.P13189546479549595170.a, A081201, A081201.P12638881587723355303.a]

end A152105

/-! ## A152105.P11980204522792724296

`A074606(n)/2*A000079(n)`
-/

namespace A152105.P11980204522792724296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074606 n : ℚ) / 2 * (A000079 n : ℚ)

end

end A152105.P11980204522792724296

namespace A152105

/-- `A074606(n)/2*A000079(n)` -/
def P11980204522792724296.Spec : Prop :=
  ∀ n, P11980204522792724296.a n = (A152105 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11980204522792724296.correct : P11980204522792724296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152105, Nat.add_sub_cancel, A152105.P11980204522792724296.a, A152105.P10151609398638126997.a, A000079, A000079.P10855139691139572931.a, A074606, A074606.P17107400510171925079.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152105, Nat.add_sub_cancel, A152105.P11980204522792724296.a, A152105.P10151609398638126997.a, A000079, A000079.P10855139691139572931.a, A074606, A074606.P17107400510171925079.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A152105

/-! ## A152105.P5482178864688145502

`A081186(n)+A000225(n)*A081186(n)`
-/

namespace A152105.P5482178864688145502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081186 n + A000225 n * A081186 n

end

end A152105.P5482178864688145502

namespace A152105

/-- `A081186(n)+A000225(n)*A081186(n)` -/
def P5482178864688145502.Spec : Prop :=
  ∀ n, P5482178864688145502.a n = A152105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5482178864688145502.correct : P5482178864688145502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152105] [A152105.P5482178864688145502.a, A152105.P10151609398638126997.a] [A000225, A000225.P6535533121115206393.a, A081186, A081186.P6048156065260451589.a]

end A152105

/-! ## A152105.P352099633272429905

`(A233106(n+2)-A233106(n+1))*A000079(n)`
-/

namespace A152105.P352099633272429905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A233106 (n + 2) - A233106 (n + 1)) * A000079 n

end

end A152105.P352099633272429905

namespace A152105

/-- `(A233106(n+2)-A233106(n+1))*A000079(n)` -/
def P352099633272429905.Spec : Prop :=
  ∀ n, P352099633272429905.a n = A152105 n

end A152105

/-! ## A152105.P5645276837923391402

`ceil(A155648(n)/2)`
-/

namespace A152105.P5645276837923391402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155648 n : ℚ) / 2⌉

end

end A152105.P5645276837923391402

namespace A152105

/-- `ceil(A155648(n)/2)` -/
def P5645276837923391402.Spec : Prop :=
  ∀ n, P5645276837923391402.a n = A152105 n

end A152105

/-!
# A152106: a(n) = (11^n + 7^n)/2.

The programs for A152106, the canonical program `A152106.P9556063246049299869` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152106 has offset 0).

The definition of A152106 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^n+7^n)/2` (program `A152106.P16574885055790234470`, by `A152106.P16574885055790234470.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152106.P6966145191225954348

`ogf((1-9x)/(1-18x+77x^2))`
-/

namespace A152106.P6966145191225954348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9] [1, -18, 77] n

end

end A152106.P6966145191225954348

namespace A152106

/-- `ogf((1-9x)/(1-18x+77x^2))` -/
def P6966145191225954348.Spec : Prop :=
  ∀ n, P6966145191225954348.a n = A152106 n

/-- Found by the tactic `generating_function`. -/
theorem P6966145191225954348.correct : P6966145191225954348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152106, Nat.add_sub_cancel, A152106.P6966145191225954348.a, A152106.P9556063246049299869.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152106

/-! ## A152106.P16574885055790234470

`(11^n+7^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152106.P16574885055790234470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 ^ n + 7 ^ n : ℚ) / 2

end

end A152106.P16574885055790234470

namespace A152106

/-- `(11^n+7^n)/2` -/
def P16574885055790234470.Spec : Prop :=
  ∀ n, P16574885055790234470.a n = (A152106 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16574885055790234470.correct : P16574885055790234470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152106, Nat.add_sub_cancel, A152106.P16574885055790234470.a, A152106.P9556063246049299869.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152106, Nat.add_sub_cancel, A152106.P16574885055790234470.a, A152106.P9556063246049299869.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152106

/-! ## A152106.P9556063246049299869

`18*a(n-1)-77*a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152106

/-- `18*a(n-1)-77*a(n-2)` -/
def P9556063246049299869.Spec : Prop :=
  ∀ n, P9556063246049299869.a n = A152106 n

theorem P9556063246049299869.correct : P9556063246049299869.Spec := by
  intro n
  simp only [A152106]

end A152106

/-! ## A152106.P11864975422167664629

`ceil(A155658(n)/2)`
-/

namespace A152106.P11864975422167664629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155658 n : ℚ) / 2⌉

end

end A152106.P11864975422167664629

namespace A152106

/-- `ceil(A155658(n)/2)` -/
def P11864975422167664629.Spec : Prop :=
  ∀ n, P11864975422167664629.a n = A152106 n

end A152106

/-! ## A152106.P17100280614788156280

`A120741(n)+A034659(n)`
-/

namespace A152106.P17100280614788156280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120741 n + A034659 n

end

end A152106.P17100280614788156280

namespace A152106

/-- `A120741(n)+A034659(n)` -/
def P17100280614788156280.Spec : Prop :=
  ∀ n, P17100280614788156280.a n = A152106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17100280614788156280.correct : P17100280614788156280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152106] [A152106.P17100280614788156280.a, A152106.P9556063246049299869.a] [A034659, A034659.P9693213874906792404.a, A120741, A120741.P5110243079029674494.a]

end A152106

/-! ## A152106.P6219458046123073575

`A152429(n)+A081200(n)`
-/

namespace A152106.P6219458046123073575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152429 n + A081200 n

end

end A152106.P6219458046123073575

namespace A152106

/-- `A152429(n)+A081200(n)` -/
def P6219458046123073575.Spec : Prop :=
  ∀ n, P6219458046123073575.a n = A152106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6219458046123073575.correct : P6219458046123073575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152106] [A152106.P6219458046123073575.a, A152106.P9556063246049299869.a] [A081200, A081200.P10632035818669258062.a, A152429, A152429.P4622419810174685208.a]

end A152106

/-! ## A152106.P6396014399263198782

`∑[(A055276(n)+A055272(n))/2]`
-/

namespace A152106.P6396014399263198782
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055276 n + A055272 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152106.P6396014399263198782

namespace A152106

/-- `∑[(A055276(n)+A055272(n))/2]` -/
def P6396014399263198782.Spec : Prop :=
  ∀ n, P6396014399263198782.a n = (A152106 n : ℚ)

end A152106

/-!
# A152107: a(n) = ((6+sqrt(5))^n+(6-sqrt(5))^n)/2.

The programs for A152107, the canonical program `A152107.P10059062708363599975` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152107 has offset 0).

The definition of A152107 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((6+sqrt(5))^n+(6-sqrt(5))^n)/2` (program `A152107.P8987732402276106530`, by `A152107.P8987732402276106530.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152107.P7834507970412615306

`ogf((1-6x)/(1-12x+31x^2))`
-/

namespace A152107.P7834507970412615306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6] [1, -12, 31] n

end

end A152107.P7834507970412615306

namespace A152107

/-- `ogf((1-6x)/(1-12x+31x^2))` -/
def P7834507970412615306.Spec : Prop :=
  ∀ n, P7834507970412615306.a n = A152107 n

/-- Found by the tactic `generating_function`. -/
theorem P7834507970412615306.correct : P7834507970412615306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152107, Nat.add_sub_cancel, A152107.P7834507970412615306.a, A152107.P10059062708363599975.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152107

/-! ## A152107.P10059062708363599975

`12*a(n-1)-31*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152107

/-- `12*a(n-1)-31*a(n-2)` -/
def P10059062708363599975.Spec : Prop :=
  ∀ n, P10059062708363599975.a n = A152107 n

theorem P10059062708363599975.correct : P10059062708363599975.Spec := by
  intro n
  simp only [A152107]

end A152107

/-! ## A152107.P8987732402276106530

`((6+sqrt(5))^n+(6-sqrt(5))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152107.P8987732402276106530
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((6 + Real.sqrt (5 : ℝ)) ^ n + (6 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A152107.P8987732402276106530

namespace A152107

/-- `((6+sqrt(5))^n+(6-sqrt(5))^n)/2` -/
def P8987732402276106530.Spec : Prop :=
  ∀ n, P8987732402276106530.a n = (A152107 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8987732402276106530.correct : P8987732402276106530.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152107, Nat.add_sub_cancel, A152107.P8987732402276106530.a, A152107.P10059062708363599975.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152107, Nat.add_sub_cancel, A152107.P8987732402276106530.a, A152107.P10059062708363599975.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A152107

/-! ## A152107.P10607886526384635289

`A163066(n)-A163146(n)`
-/

namespace A152107.P10607886526384635289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163066 n - A163146 n

end

end A152107.P10607886526384635289

namespace A152107

/-- `A163066(n)-A163146(n)` -/
def P10607886526384635289.Spec : Prop :=
  ∀ n, P10607886526384635289.a n = A152107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10607886526384635289.correct : P10607886526384635289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152107] [A152107.P10607886526384635289.a, A152107.P10059062708363599975.a] [A163066, A163066.P6030062631914876076.a, A163146, A163146.P3035225584071907266.a]

end A152107

/-! ## A152107.P2382707336223641961

`A163066(n+1)%A163066(n)`
-/

namespace A152107.P2382707336223641961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163066 (n + 1)) (A163066 n)

end

end A152107.P2382707336223641961

namespace A152107

/-- `A163066(n+1)%A163066(n)` -/
def P2382707336223641961.Spec : Prop :=
  ∀ n, P2382707336223641961.a n = A152107 n

end A152107

/-! ## A152107.P700342179530292843

`record[A163066(A057979(n))]%A163066(n)`
-/

namespace A152107.P700342179530292843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163066 (A057979 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A163066 n)

end

end A152107.P700342179530292843

namespace A152107

/-- `record[A163066(A057979(n))]%A163066(n)` -/
def P700342179530292843.Spec : Prop :=
  ∀ n, P700342179530292843.a n = A152107 n

end A152107

/-!
# A152108: a(n) = ((7+sqrt(5))^n + (7-sqrt(5))^n)/2.

The programs for A152108, the canonical program `A152108.P205280261084092528` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152108 has offset 0).

The definition of A152108 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((7+sqrt(5))^n+(7-sqrt(5))^n)/2` (program `A152108.P8671131355074718736`, by `A152108.P8671131355074718736.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152108.P411146261074945134

`ogf((1-7x)/(1-14x+44x^2))`
-/

namespace A152108.P411146261074945134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -14, 44] n

end

end A152108.P411146261074945134

namespace A152108

/-- `ogf((1-7x)/(1-14x+44x^2))` -/
def P411146261074945134.Spec : Prop :=
  ∀ n, P411146261074945134.a n = A152108 n

/-- Found by the tactic `generating_function`. -/
theorem P411146261074945134.correct : P411146261074945134.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152108, Nat.add_sub_cancel, A152108.P411146261074945134.a, A152108.P205280261084092528.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152108

/-! ## A152108.P205280261084092528

`14*a(n-1)-44*a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152108

/-- `14*a(n-1)-44*a(n-2)` -/
def P205280261084092528.Spec : Prop :=
  ∀ n, P205280261084092528.a n = A152108 n

theorem P205280261084092528.correct : P205280261084092528.Spec := by
  intro n
  simp only [A152108]

end A152108

/-! ## A152108.P8671131355074718736

`((7+sqrt(5))^n+(7-sqrt(5))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152108.P8671131355074718736
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((7 + Real.sqrt (5 : ℝ)) ^ n + (7 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A152108.P8671131355074718736

namespace A152108

/-- `((7+sqrt(5))^n+(7-sqrt(5))^n)/2` -/
def P8671131355074718736.Spec : Prop :=
  ∀ n, P8671131355074718736.a n = (A152108 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8671131355074718736.correct : P8671131355074718736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152108, Nat.add_sub_cancel, A152108.P8671131355074718736.a, A152108.P205280261084092528.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152108, Nat.add_sub_cancel, A152108.P8671131355074718736.a, A152108.P205280261084092528.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A152108

/-! ## A152108.P16107084492350951598

`A163067(n)-A163147(n)`
-/

namespace A152108.P16107084492350951598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163067 n - A163147 n

end

end A152108.P16107084492350951598

namespace A152108

/-- `A163067(n)-A163147(n)` -/
def P16107084492350951598.Spec : Prop :=
  ∀ n, P16107084492350951598.a n = A152108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16107084492350951598.correct : P16107084492350951598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152108] [A152108.P16107084492350951598.a, A152108.P205280261084092528.a] [A163067, A163067.P8064981868204016591.a, A163147, A163147.P14456569124751963176.a]

end A152108

/-! ## A152108.P4986493746530065490

`A163067(n+1)%A163067(n)`
-/

namespace A152108.P4986493746530065490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163067 (n + 1)) (A163067 n)

end

end A152108.P4986493746530065490

namespace A152108

/-- `A163067(n+1)%A163067(n)` -/
def P4986493746530065490.Spec : Prop :=
  ∀ n, P4986493746530065490.a n = A152108 n

end A152108

/-! ## A152108.P4496484721814425882

`record[A163067(A057979(n))]%A163067(n)`
-/

namespace A152108.P4496484721814425882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163067 (A057979 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A163067 n)

end

end A152108.P4496484721814425882

namespace A152108

/-- `record[A163067(A057979(n))]%A163067(n)` -/
def P4496484721814425882.Spec : Prop :=
  ∀ n, P4496484721814425882.a n = A152108 n

end A152108

/-!
# A152109: a(n) = ((8+sqrt(5))^n + (8-sqrt(5))^n)/2.

The programs for A152109, the canonical program `A152109.P2468254412403243099` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152109 has offset 0).

The definition of A152109 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((8+sqrt(5))^n+(8-sqrt(5))^n)/2` (program `A152109.P12260933639895798227`, by `A152109.P12260933639895798227.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152109.P522324207958445016

`ogf((1-8x)/(1-16x+59x^2))`
-/

namespace A152109.P522324207958445016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -16, 59] n

end

end A152109.P522324207958445016

namespace A152109

/-- `ogf((1-8x)/(1-16x+59x^2))` -/
def P522324207958445016.Spec : Prop :=
  ∀ n, P522324207958445016.a n = A152109 n

/-- Found by the tactic `generating_function`. -/
theorem P522324207958445016.correct : P522324207958445016.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152109, Nat.add_sub_cancel, A152109.P522324207958445016.a, A152109.P2468254412403243099.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152109

/-! ## A152109.P2468254412403243099

`16*a(n-1)-59*a(n-2)` with `a(0)=1, a(1)=8`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152109

/-- `16*a(n-1)-59*a(n-2)` -/
def P2468254412403243099.Spec : Prop :=
  ∀ n, P2468254412403243099.a n = A152109 n

theorem P2468254412403243099.correct : P2468254412403243099.Spec := by
  intro n
  simp only [A152109]

end A152109

/-! ## A152109.P12260933639895798227

`((8+sqrt(5))^n+(8-sqrt(5))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152109.P12260933639895798227
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((8 + Real.sqrt (5 : ℝ)) ^ n + (8 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A152109.P12260933639895798227

namespace A152109

/-- `((8+sqrt(5))^n+(8-sqrt(5))^n)/2` -/
def P12260933639895798227.Spec : Prop :=
  ∀ n, P12260933639895798227.a n = (A152109 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12260933639895798227.correct : P12260933639895798227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A152109, Nat.add_sub_cancel, A152109.P12260933639895798227.a, A152109.P2468254412403243099.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A152109, Nat.add_sub_cancel, A152109.P12260933639895798227.a, A152109.P2468254412403243099.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A152109

/-! ## A152109.P2209815797526851461

`A163068(n)-A163148(n)`
-/

namespace A152109.P2209815797526851461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163068 n - A163148 n

end

end A152109.P2209815797526851461

namespace A152109

/-- `A163068(n)-A163148(n)` -/
def P2209815797526851461.Spec : Prop :=
  ∀ n, P2209815797526851461.a n = A152109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2209815797526851461.correct : P2209815797526851461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152109] [A152109.P2209815797526851461.a, A152109.P2468254412403243099.a] [A163068, A163068.P4481308310900114138.a, A163148, A163148.P15424429852054767423.a]

end A152109

/-! ## A152109.P14616655040147175647

`A163068(n+1)%A163068(n)`
-/

namespace A152109.P14616655040147175647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163068 (n + 1)) (A163068 n)

end

end A152109.P14616655040147175647

namespace A152109

/-- `A163068(n+1)%A163068(n)` -/
def P14616655040147175647.Spec : Prop :=
  ∀ n, P14616655040147175647.a n = A152109 n

end A152109

/-!
# A152110: G.f.: -2*(-2 - 11*x - 4*x^2 + x^3)/(x - 1)^4.

The programs for A152110, the canonical program `A152110.P6665379440970141223` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152110 has offset 0).

The definition of A152110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152110.P6665379440970141223

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=4, a(1)=38, a(2)=136, a(3)=330`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152110

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6665379440970141223.Spec : Prop :=
  ∀ n, P6665379440970141223.a n = A152110 n

theorem P6665379440970141223.correct : P6665379440970141223.Spec := by
  intro n
  simp only [A152110]

end A152110

/-! ## A152110.P5175259963345926856

`A152133(2*n+1)`
-/

namespace A152110.P5175259963345926856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152133 (2 * n + 1)

end

end A152110.P5175259963345926856

namespace A152110

/-- `A152133(2*n+1)` -/
def P5175259963345926856.Spec : Prop :=
  ∀ n, P5175259963345926856.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5175259963345926856.correct : P5175259963345926856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P5175259963345926856.a, A152110.P6665379440970141223.a] [A152133, A152133.P17817758232064912030.a]

end A152110

/-! ## A152110.P3095597017621512684

`∑[2+∑[32*n]]+2`
-/

namespace A152110.P3095597017621512684
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A152110.P3095597017621512684

namespace A152110

/-- `∑[2+∑[32*n]]+2` -/
def P3095597017621512684.Spec : Prop :=
  ∀ n, (P3095597017621512684.a n : ℤ) = A152110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3095597017621512684.correct : P3095597017621512684.Spec := by
  sequence_tactic Tactics.keepers_merged [A152110] [A152110.P3095597017621512684.f2, A152110.P3095597017621512684.f1, A152110.P3095597017621512684.a, A152110.P6665379440970141223.a] []

end A152110

/-! ## A152110.P16041149186613718279

`2*(2*C(2*n+3, 3)-n)`
-/

namespace A152110.P16041149186613718279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((2 * Nat.choose (2 * n + 3) 3 : ℤ) - (n : ℤ))

end

end A152110.P16041149186613718279

namespace A152110

/-- `2*(2*C(2*n+3, 3)-n)` -/
def P16041149186613718279.Spec : Prop :=
  ∀ n, P16041149186613718279.a n = A152110 n

end A152110

/-! ## A152110.P7805639511781555437

`Δ[(C(2*n+1, 3)+1)*(n+2)]`
-/

namespace A152110.P7805639511781555437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 3 + 1) * (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152110.P7805639511781555437

namespace A152110

/-- `Δ[(C(2*n+1, 3)+1)*(n+2)]` -/
def P7805639511781555437.Spec : Prop :=
  ∀ n, P7805639511781555437.a n = A152110 n

end A152110

/-! ## A152110.P15168150307686581133

`2*(A102860(n+2)+n+2)`
-/

namespace A152110.P15168150307686581133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A102860 (n + 2) + (n + 2 : ℤ))

end

end A152110.P15168150307686581133

namespace A152110

/-- `2*(A102860(n+2)+n+2)` -/
def P15168150307686581133.Spec : Prop :=
  ∀ n, P15168150307686581133.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15168150307686581133.correct : P15168150307686581133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P15168150307686581133.a, A152110.P6665379440970141223.a] [A102860, A102860.P9705750326719857205.a]

end A152110

/-! ## A152110.P6667237371061957906

`2*(A057813(n)+A033951(n))`
-/

namespace A152110.P6667237371061957906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A057813 n + A033951 n)

end

end A152110.P6667237371061957906

namespace A152110

/-- `2*(A057813(n)+A033951(n))` -/
def P6667237371061957906.Spec : Prop :=
  ∀ n, P6667237371061957906.a n = A152110 n

end A152110

/-! ## A152110.P13330529137973593608

`∑[2*(A102083(n)+A008574(n))]`
-/

namespace A152110.P13330529137973593608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A102083 n + A008574 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152110.P13330529137973593608

namespace A152110

/-- `∑[2*(A102083(n)+A008574(n))]` -/
def P13330529137973593608.Spec : Prop :=
  ∀ n, P13330529137973593608.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13330529137973593608.correct : P13330529137973593608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P13330529137973593608.f1, A152110.P13330529137973593608.a, A152110.P6665379440970141223.a] [A008574, A008574.P1300280032690682112.a, A102083, A102083.P4890678275567249568.a]

end A152110

/-! ## A152110.P11569510903066554698

`2*(A063523(n+1)+1)`
-/

namespace A152110.P11569510903066554698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A063523 (n + 1) + 1)

end

end A152110.P11569510903066554698

namespace A152110

/-- `2*(A063523(n+1)+1)` -/
def P11569510903066554698.Spec : Prop :=
  ∀ n, P11569510903066554698.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11569510903066554698.correct : P11569510903066554698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P11569510903066554698.a, A152110.P6665379440970141223.a] [A063523, A063523.P8074895751634320080.a]

end A152110

/-! ## A152110.P4780533612119788173

`2*(A259110(n+1)-n)`
-/

namespace A152110.P4780533612119788173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A259110 (n + 1) - (n : ℤ))

end

end A152110.P4780533612119788173

namespace A152110

/-- `2*(A259110(n+1)-n)` -/
def P4780533612119788173.Spec : Prop :=
  ∀ n, P4780533612119788173.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4780533612119788173.correct : P4780533612119788173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P4780533612119788173.a, A152110.P6665379440970141223.a] [A259110, A259110.P15097758536881816686.a, A000447, A000447.P17250821094733215500.a]

end A152110

/-! ## A152110.P9852137716511803240

`2*(n+2-A136264(n+1))`
-/

namespace A152110.P9852137716511803240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 2 : ℤ) - A136264 (n + 1))

end

end A152110.P9852137716511803240

namespace A152110

/-- `2*(n+2-A136264(n+1))` -/
def P9852137716511803240.Spec : Prop :=
  ∀ n, P9852137716511803240.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9852137716511803240.correct : P9852137716511803240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P9852137716511803240.a, A152110.P6665379440970141223.a] [A136264, A136264.P1646401324049126978.a]

end A152110

/-! ## A152110.P3178351701536181034

`A006071(2*(n+1))`
-/

namespace A152110.P3178351701536181034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006071 (2 * (n + 1))

end

end A152110.P3178351701536181034

namespace A152110

/-- `A006071(2*(n+1))` -/
def P3178351701536181034.Spec : Prop :=
  ∀ n, P3178351701536181034.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3178351701536181034.correct : P3178351701536181034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P3178351701536181034.a, A152110.P6665379440970141223.a] [A006071, A006071.P736388771912850176.a]

end A152110

/-! ## A152110.P14389784085561873633

`2*(A064842(2*(n+1))+n)`
-/

namespace A152110.P14389784085561873633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A064842 (2 * (n + 1)) + (n : ℤ))

end

end A152110.P14389784085561873633

namespace A152110

/-- `2*(A064842(2*(n+1))+n)` -/
def P14389784085561873633.Spec : Prop :=
  ∀ n, P14389784085561873633.a n = A152110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14389784085561873633.correct : P14389784085561873633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152110] [A152110.P14389784085561873633.a, A152110.P6665379440970141223.a] [A064842, A064842.P2116390271037652079.a]

end A152110

/-! ## A152110.P13982750223802423474

`∩[A006071(n+1), A152133(n+1)]`
-/

namespace A152110.P13982750223802423474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152110.P13982750223802423474

namespace A152110

/-- `∩[A006071(n+1), A152133(n+1)]` -/
def P13982750223802423474.Spec : Prop :=
  ∀ n, (P13982750223802423474.a n : ℤ) = A152110 n

end A152110

/-! ## A152110.P7339088367634274616

`2*(A084990(A004273(n+1))+n+1)`
-/

namespace A152110.P7339088367634274616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A084990 (A004273 (n + 1)).toNat + (n : ℤ) + 1)

end

end A152110.P7339088367634274616

namespace A152110

/-- `2*(A084990(A004273(n+1))+n+1)` -/
def P7339088367634274616.Spec : Prop :=
  ∀ n, P7339088367634274616.a n = A152110 n

end A152110

/-! ## A152110.P12757440436028792703

`(A008412(2*n+1)-A035597(2*n))/2`
-/

namespace A152110.P12757440436028792703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008412 (2 * n + 1) - A035597 (2 * n) : ℚ) / 2

end

end A152110.P12757440436028792703

namespace A152110

/-- `(A008412(2*n+1)-A035597(2*n))/2` -/
def P12757440436028792703.Spec : Prop :=
  ∀ n, P12757440436028792703.a n = (A152110 n : ℚ)

end A152110

/-! ## A152110.P12116556494615660918

`2*(A000982(2*n+1)+A000330(2*n+1))`
-/

namespace A152110.P12116556494615660918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000982 (2 * n + 1) + A000330 (2 * n + 1))

end

end A152110.P12116556494615660918

namespace A152110

/-- `2*(A000982(2*n+1)+A000330(2*n+1))` -/
def P12116556494615660918.Spec : Prop :=
  ∀ n, P12116556494615660918.a n = A152110 n

end A152110

/-! ## A152110.P11844225979566444276

`A109622(4*n+2)`
-/

namespace A152110.P11844225979566444276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109622 (4 * n + 2)

end

end A152110.P11844225979566444276

namespace A152110

/-- `A109622(4*n+2)` -/
def P11844225979566444276.Spec : Prop :=
  ∀ n, P11844225979566444276.a n = A152110 n

end A152110

/-!
# A152111: An increasing basis of order 3. See Comments for full definition.

The programs for A152111, there is no canonical definition to state claims against.
-/

/-! ## A152111.P7030346989340202064

`eq[0, A342697(A319656(n))]`
-/

namespace A152111.P7030346989340202064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342697 (A319656 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A152111.P7030346989340202064

/-! ## A152111.P18301761987223827294

`record[and(n, A033138(A070939(n)))]`
-/

namespace A152111.P18301761987223827294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A033138 (A070939 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152111.P18301761987223827294

/-! ## A152111.P13471878033144813465

`eq[A000120(n), A053829(A030101(n))]`
-/

namespace A152111.P13471878033144813465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (A030101 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152111.P13471878033144813465

/-! ## A152111.P6637545597949375445

`record[gcd(A055118(n), A184615(n))]`
-/

namespace A152111.P6637545597949375445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055118 n) (A184615 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152111.P6637545597949375445

/-! ## A152111.P5860454179154077624

`record[and(A011371(n), A033138(n+1))]`
-/

namespace A152111.P5860454179154077624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A011371 n) (A033138 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152111.P5860454179154077624

/-!
# A152112: Number of increasing initial sequences of bases of order 3.

The programs for A152112, there is no canonical definition to state claims against.
-/

/-! ## A152112.P12794227411485848549

`∏{e}[2^n, A167810(#)]`
-/

namespace A152112.P12794227411485848549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A167810 (Nat.factorization (f1 n) p)

end

end A152112.P12794227411485848549

/-! ## A152112.P13354833155558703655

`A167810(floor(acot(n)+n))`
-/

namespace A152112.P13354833155558703655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167810 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

end

end A152112.P13354833155558703655

/-!
# A152113: A001333 with terms repeated.

The programs for A152113, the canonical program `A152113.P8080247494691833911` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152113 has offset 1).

The definition of A152113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152113.P13499054453470320110

`ogf((1+x+x^2+x^3)/(1-2x^2-x^4))`
-/

namespace A152113.P13499054453470320110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, 0, -2, 0, -1] n

end

end A152113.P13499054453470320110

namespace A152113

/-- `ogf((1+x+x^2+x^3)/(1-2x^2-x^4))` -/
def P13499054453470320110.Spec : Prop :=
  ∀ n, P13499054453470320110.a n = A152113 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13499054453470320110.correct : P13499054453470320110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152113, Nat.add_sub_cancel, A152113.P13499054453470320110.a, A152113.P8080247494691833911.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152113

/-! ## A152113.P8080247494691833911

`2*a(n-2)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152113

/-- `2*a(n-2)+a(n-4)` -/
def P8080247494691833911.Spec : Prop :=
  ∀ n, (P8080247494691833911.a n : ℤ) = A152113 (n + 1)

theorem P8080247494691833911.correct : P8080247494691833911.Spec := by
  intro n
  simp only [A152113, Nat.add_sub_cancel]

end A152113

/-! ## A152113.P14731841994325383544

`A135153(n)+A135153(n+2)`
-/

namespace A152113.P14731841994325383544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135153 n + A135153 (n + 2)

end

end A152113.P14731841994325383544

namespace A152113

/-- `A135153(n)+A135153(n+2)` -/
def P14731841994325383544.Spec : Prop :=
  ∀ n, P14731841994325383544.a n = A152113 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14731841994325383544.correct : P14731841994325383544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152113] [A152113.P14731841994325383544.a, A152113.P8080247494691833911.a] [A135153, A135153.P17321168764094808209.a]

end A152113

/-! ## A152113.P2144215142627221289

`or(1, floor((sqrt(2)+1)*a(n-2)))` with `a(0)=1, a(1)=1`
-/

namespace A152113.P2144215142627221289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.lor 1 ⌊(Real.sqrt (2 : ℝ) + 1) * (a (n - 2) : ℝ)⌋

end

end A152113.P2144215142627221289

namespace A152113

/-- `or(1, floor((sqrt(2)+1)*a(n-2)))` -/
def P2144215142627221289.Spec : Prop :=
  ∀ n, P2144215142627221289.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P6921695008888294793

`or(1, floor(a(n-2)/(sqrt(2)-1)))` with `a(0)=1, a(1)=1`
-/

namespace A152113.P6921695008888294793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.lor 1 ⌊(a (n - 2) : ℝ) / (Real.sqrt (2 : ℝ) - 1)⌋

end

end A152113.P6921695008888294793

namespace A152113

/-- `or(1, floor(a(n-2)/(sqrt(2)-1)))` -/
def P6921695008888294793.Spec : Prop :=
  ∀ n, P6921695008888294793.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P12415154865813484889

`a(n-2)+a(n-2)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A152113.P12415154865813484889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3, 3] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 4))

end

end A152113.P12415154865813484889

namespace A152113

/-- `a(n-2)+a(n-2)+a(n-4)` -/
def P12415154865813484889.Spec : Prop :=
  ∀ n, (P12415154865813484889.a n : ℤ) = A152113 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12415154865813484889.correct : P12415154865813484889.Spec := by
  intro n
  simp only [A152113, Nat.add_sub_cancel, A152113.P12415154865813484889.a, A152113.P8080247494691833911.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152113

/-! ## A152113.P14779623756264848999

`A155046(or(1, n))`
-/

namespace A152113.P14779623756264848999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155046 (Nat.lor 1 n)

end

end A152113.P14779623756264848999

namespace A152113

/-- `A155046(or(1, n))` -/
def P14779623756264848999.Spec : Prop :=
  ∀ n, P14779623756264848999.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P2451326127094798576

`A078057(floor(n/2))`
-/

namespace A152113.P2451326127094798576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 ⌊(n : ℚ) / 2⌋.toNat

end

end A152113.P2451326127094798576

namespace A152113

/-- `A078057(floor(n/2))` -/
def P2451326127094798576.Spec : Prop :=
  ∀ n, P2451326127094798576.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P10269520402418070262

`A082766(or(1, n)+1)`
-/

namespace A152113.P10269520402418070262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (Nat.lor 1 n + 1)

end

end A152113.P10269520402418070262

namespace A152113

/-- `A082766(or(1, n)+1)` -/
def P10269520402418070262.Spec : Prop :=
  ∀ n, P10269520402418070262.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P2292152760004262854

`A119016(or(1, n)+1)`
-/

namespace A152113.P2292152760004262854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (Nat.lor 1 n + 1)

end

end A152113.P2292152760004262854

namespace A152113

/-- `A119016(or(1, n)+1)` -/
def P2292152760004262854.Spec : Prop :=
  ∀ n, P2292152760004262854.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P15939561459763543072

`A002965(or(1, n+2))`
-/

namespace A152113.P15939561459763543072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (Nat.lor 1 (n + 2))

end

end A152113.P15939561459763543072

namespace A152113

/-- `A002965(or(1, n+2))` -/
def P15939561459763543072.Spec : Prop :=
  ∀ n, P15939561459763543072.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P12165468097926495288

`A001333(∑[char[2*n]])`
-/

namespace A152113.P12165468097926495288
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152113.P12165468097926495288

namespace A152113

/-- `A001333(∑[char[2*n]])` -/
def P12165468097926495288.Spec : Prop :=
  ∀ n, P12165468097926495288.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P13492426781243163005

`max(A155046(n+1), a(n-1))` with `a(0)=1`
-/

namespace A152113.P13492426781243163005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A155046 (n + 1)) (a (n - 1))

end

end A152113.P13492426781243163005

namespace A152113

/-- `max(A155046(n+1), a(n-1))` -/
def P13492426781243163005.Spec : Prop :=
  ∀ n, P13492426781243163005.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P16845769789590262681

`A092550(A168236(n+1))`
-/

namespace A152113.P16845769789590262681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092550 (A168236 (n + 1)).toNat

end

end A152113.P16845769789590262681

namespace A152113

/-- `A092550(A168236(n+1))` -/
def P16845769789590262681.Spec : Prop :=
  ∀ n, P16845769789590262681.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P4229726361724713214

`A116560(A168301(n+2))`
-/

namespace A152113.P4229726361724713214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (A168301 (n + 2)).toNat

end

end A152113.P4229726361724713214

namespace A152113

/-- `A116560(A168301(n+2))` -/
def P4229726361724713214.Spec : Prop :=
  ∀ n, P4229726361724713214.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P17905139490123966608

`A097564(A168233(n+2)-2)`
-/

namespace A152113.P17905139490123966608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (A168233 (n + 2) - 2).toNat

end

end A152113.P17905139490123966608

namespace A152113

/-- `A097564(A168233(n+2)-2)` -/
def P17905139490123966608.Spec : Prop :=
  ∀ n, P17905139490123966608.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P12739580568201114225

`A097564(A001651(n+2))`
-/

namespace A152113.P12739580568201114225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (A001651 (n + 2)).toNat

end

end A152113.P12739580568201114225

namespace A152113

/-- `A097564(A001651(n+2))` -/
def P12739580568201114225.Spec : Prop :=
  ∀ n, P12739580568201114225.a n = A152113 (n + 1)

end A152113

/-! ## A152113.P18190873148277763872

`A266505(n+1)-2*A002965(n)`
-/

namespace A152113.P18190873148277763872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266505 (n + 1) - 2 * A002965 n

end

end A152113.P18190873148277763872

namespace A152113

/-- `A266505(n+1)-2*A002965(n)` -/
def P18190873148277763872.Spec : Prop :=
  ∀ n, P18190873148277763872.a n = A152113 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18190873148277763872.correct : P18190873148277763872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152113] [A152113.P18190873148277763872.a, A152113.P8080247494691833911.a] [A002965, A002965.P15097078351005189053.a, A266505, A266505.P4340666111786564972.a]

end A152113

/-! ## A152113.P587949834938095462

`A266504(n+1)+A002965(n)-A002965(n+1)`
-/

namespace A152113.P587949834938095462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266504 (n + 1) + A002965 n - A002965 (n + 1)

end

end A152113.P587949834938095462

namespace A152113

/-- `A266504(n+1)+A002965(n)-A002965(n+1)` -/
def P587949834938095462.Spec : Prop :=
  ∀ n, P587949834938095462.a n = A152113 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P587949834938095462.correct : P587949834938095462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152113] [A152113.P587949834938095462.a, A152113.P8080247494691833911.a] [A002965, A002965.P15097078351005189053.a, A266504, A266504.P10630628196492703254.a]

end A152113

/-! ## A152113.P7561121608450961234

`Δ[A082766(n+3)]`
-/

namespace A152113.P7561121608450961234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152113.P7561121608450961234

namespace A152113

/-- `Δ[A082766(n+3)]` -/
def P7561121608450961234.Spec : Prop :=
  ∀ n, P7561121608450961234.a n = A152113 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7561121608450961234.correct : P7561121608450961234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152113] [A152113.P7561121608450961234.f1, A152113.P7561121608450961234.a, A152113.P8080247494691833911.a] [A082766, A082766.P396328281695764804.a]

end A152113

/-!
# A152114: Numbers a(n) are obtained by the application of an algorithm which is similar to sieve of Eratosthenes for A000045: retaining A000045(3)=2, we delete all multiples of 2, which are more than 2; retaining A000045(4)=3, we delete all multiples of 3, which are more than 3, etc.

The programs for A152114, there is no canonical definition to state claims against.
-/

/-! ## A152114.P18339509790784387895

`A000045(xor(1, p?[xor(1, n)])+1)`
-/

namespace A152114.P18339509790784387895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.xor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) + 1)

end

end A152114.P18339509790784387895

/-! ## A152114.P13960394228286058613

`record[A005247(A331044(n))]`
-/

namespace A152114.P13960394228286058613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 (A331044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152114.P13960394228286058613

/-! ## A152114.P10465269003508684284

`A053602(A073582(1+n))`
-/

namespace A152114.P10465269003508684284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (A073582 (1 + n)).toNat

end

end A152114.P10465269003508684284

/-! ## A152114.P1159784105756714705

`A178767(A000040(n+1))`
-/

namespace A152114.P1159784105756714705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178767 (A000040 (n + 1)).toNat

end

end A152114.P1159784105756714705

/-! ## A152114.P10978994011327411532

`A178766(A068499(n+2))`
-/

namespace A152114.P10978994011327411532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178766 (A068499 (n + 2)).toNat

end

end A152114.P10978994011327411532

/-! ## A152114.P14999044686367659771

`A103609(A161344(n+2))`
-/

namespace A152114.P14999044686367659771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A161344 (n + 2)).toNat

end

end A152114.P14999044686367659771

/-! ## A152114.P3685389565189306498

`max(A000040(n+1), A030426(n+1))`
-/

namespace A152114.P3685389565189306498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A000040 (n + 1)) (A030426 (n + 1))

end

end A152114.P3685389565189306498

/-! ## A152114.P14256141651466195138

`max(A030426(n+1), A074691(n+1))`
-/

namespace A152114.P14256141651466195138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A030426 (n + 1)) (A074691 (n + 1))

end

end A152114.P14256141651466195138

/-! ## A152114.P13128957885507269989

`A105800(A063534(n+1))`
-/

namespace A152114.P13128957885507269989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105800 (A063534 (n + 1)).toNat

end

end A152114.P13128957885507269989

/-! ## A152114.P6913469170550300690

`A105602(A073582(n+1))`
-/

namespace A152114.P6913469170550300690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105602 (A073582 (n + 1)).toNat

end

end A152114.P6913469170550300690

/-!
# A152116: Sixth degree product sequence: a(n) = Product_{k=1..(n-1)/2} (1 + 4*cos(k*Pi/n)^2 + 16*cos(k*Pi/n)^4 + 64*cos(k*Pi/n)^6).

The programs for A152116, the canonical program `A152116.P3723570968264930007` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152116 has offset 0).

The definition of A152116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152116.P3723570968264930007

`ogf((1-7x^2-10x^3+6x^4+10x^5-7x^6+x^8)/(1-x-7x^2-6x^3+8x^4+6x^5-7x^6+x^7+x^8))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152116

/-- `ogf((1-7x^2-10x^3+6x^4+10x^5-7x^6+x^8)/(1-x-7x^2-6x^3+8x^4+6x^5-7x^6+x^7+x^8))` -/
def P3723570968264930007.Spec : Prop :=
  ∀ n, P3723570968264930007.a n = A152116 n

theorem P3723570968264930007.correct : P3723570968264930007.Spec := by
  intro n
  simp only [A152116]

end A152116

/-! ## A152116.P10993044062519711759

`or(A003982(n), A187188(A279218(n)))`
-/

namespace A152116.P10993044062519711759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003982 n) (A187188 (A279218 n).toNat)

end

end A152116.P10993044062519711759

namespace A152116

/-- `or(A003982(n), A187188(A279218(n)))` -/
def P10993044062519711759.Spec : Prop :=
  ∀ n, P10993044062519711759.a n = A152116 n

end A152116

/-! ## A152116.P15903229522485732027

`or(A187188(A279218(n)), A294927(2*(n+2)))`
-/

namespace A152116.P15903229522485732027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A187188 (A279218 n).toNat) (A294927 (2 * (n + 2)))

end

end A152116.P15903229522485732027

namespace A152116

/-- `or(A187188(A279218(n)), A294927(2*(n+2)))` -/
def P15903229522485732027.Spec : Prop :=
  ∀ n, P15903229522485732027.a n = A152116 n

end A152116

/-!
# A152117: a(n) = n*(n-th prime) + (n+1)*((n+1)-th prime).

The programs for A152117, the canonical program `A152117.P889453854447432266` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152117 has offset 1).

The definition of A152117 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152117.P889453854447432266

`(n+1)*A000040(n+1)+(n+2)*A000040(n+2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152117

/-- `(n+1)*A000040(n+1)+(n+2)*A000040(n+2)` -/
def P889453854447432266.Spec : Prop :=
  ∀ n, P889453854447432266.a n = A152117 (n + 1)

theorem P889453854447432266.correct : P889453854447432266.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel]

end A152117

/-! ## A152117.P16867731651987369157

`A097240(n+1)+A001223(n+1)`
-/

namespace A152117.P16867731651987369157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + A001223 (n + 1)

end

end A152117.P16867731651987369157

namespace A152117

/-- `A097240(n+1)+A001223(n+1)` -/
def P16867731651987369157.Spec : Prop :=
  ∀ n, P16867731651987369157.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16867731651987369157.correct : P16867731651987369157.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P16867731651987369157.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P11277774929824883791

`abs(Δ[(n+1)*A273960(n+1)])`
-/

namespace A152117.P11277774929824883791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A273960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A152117.P11277774929824883791

namespace A152117

/-- `abs(Δ[(n+1)*A273960(n+1)])` -/
def P11277774929824883791.Spec : Prop :=
  ∀ n, P11277774929824883791.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P13237769398885700186

`A033286(n+1)+A033286(2+n)`
-/

namespace A152117.P13237769398885700186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033286 (n + 1) + A033286 (2 + n)

end

end A152117.P13237769398885700186

namespace A152117

/-- `A033286(n+1)+A033286(2+n)` -/
def P13237769398885700186.Spec : Prop :=
  ∀ n, P13237769398885700186.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P12163488448401617053

`A097240(n+1)+Δ[A000040(n+1)]`
-/

namespace A152117.P12163488448401617053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + (f1 (n + 1) - f1 n)

end

end A152117.P12163488448401617053

namespace A152117

/-- `A097240(n+1)+Δ[A000040(n+1)]` -/
def P12163488448401617053.Spec : Prop :=
  ∀ n, P12163488448401617053.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12163488448401617053.correct : P12163488448401617053.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P12163488448401617053.f1, A152117.P12163488448401617053.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P17492756875934114127

`A097240(n+1)+Δ[A006093(n+1)]`
-/

namespace A152117.P17492756875934114127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + (f1 (n + 1) - f1 n)

end

end A152117.P17492756875934114127

namespace A152117

/-- `A097240(n+1)+Δ[A006093(n+1)]` -/
def P17492756875934114127.Spec : Prop :=
  ∀ n, P17492756875934114127.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17492756875934114127.correct : P17492756875934114127.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P17492756875934114127.f1, A152117.P17492756875934114127.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P17277067519454347608

`A097240(n+1)+Δ[A008864(n+1)]`
-/

namespace A152117.P17277067519454347608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + (f1 (n + 1) - f1 n)

end

end A152117.P17277067519454347608

namespace A152117

/-- `A097240(n+1)+Δ[A008864(n+1)]` -/
def P17277067519454347608.Spec : Prop :=
  ∀ n, P17277067519454347608.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17277067519454347608.correct : P17277067519454347608.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P17277067519454347608.f1, A152117.P17277067519454347608.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P14389396067992663544

`A097240(n+1)+Δ[A040976(n+1)]`
-/

namespace A152117.P14389396067992663544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + (f1 (n + 1) - f1 n)

end

end A152117.P14389396067992663544

namespace A152117

/-- `A097240(n+1)+Δ[A040976(n+1)]` -/
def P14389396067992663544.Spec : Prop :=
  ∀ n, P14389396067992663544.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14389396067992663544.correct : P14389396067992663544.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P14389396067992663544.f1, A152117.P14389396067992663544.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P9428966732766067921

`∑[A090942(n+2)+A090942(n+1)]+2`
-/

namespace A152117.P9428966732766067921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090942 (n + 2) + A090942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A152117.P9428966732766067921

namespace A152117

/-- `∑[A090942(n+2)+A090942(n+1)]+2` -/
def P9428966732766067921.Spec : Prop :=
  ∀ n, P9428966732766067921.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P17594303793274352013

`A000040(n+2)+(n+1)*A001043(n+1)`
-/

namespace A152117.P17594303793274352013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) + (n + 1 : ℤ) * A001043 (n + 1)

end

end A152117.P17594303793274352013

namespace A152117

/-- `A000040(n+2)+(n+1)*A001043(n+1)` -/
def P17594303793274352013.Spec : Prop :=
  ∀ n, P17594303793274352013.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17594303793274352013.correct : P17594303793274352013.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P17594303793274352013.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P5891337430798357465

`A152535(n+1)+A362419(n+1)+A189892(n+2)`
-/

namespace A152117.P5891337430798357465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152535 (n + 1) + (A362419 (n + 1) + A189892 (n + 2))

end

end A152117.P5891337430798357465

namespace A152117

/-- `A152535(n+1)+A362419(n+1)+A189892(n+2)` -/
def P5891337430798357465.Spec : Prop :=
  ∀ n, P5891337430798357465.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P4742490685297445424

`A097240(n+1)+A000040(n+2)-A000040(n+1)`
-/

namespace A152117.P4742490685297445424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097240 (n + 1) + (A000040 (n + 2) - A000040 (n + 1))

end

end A152117.P4742490685297445424

namespace A152117

/-- `A097240(n+1)+A000040(n+2)-A000040(n+1)` -/
def P4742490685297445424.Spec : Prop :=
  ∀ n, P4742490685297445424.a n = A152117 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4742490685297445424.correct : P4742490685297445424.Spec := by
  intro n
  simp only [A152117, Nat.add_sub_cancel, A152117.P4742490685297445424.a, A152117.P889453854447432266.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A097240, A097240.P202497919192875445.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152117

/-! ## A152117.P16941281646937117068

`p?[A034707(n+2)]+(n+1)*A001043(n+1)`
-/

namespace A152117.P16941281646937117068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034707 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (n + 1 : ℤ) * A001043 (n + 1)

end

end A152117.P16941281646937117068

namespace A152117

/-- `p?[A034707(n+2)]+(n+1)*A001043(n+1)` -/
def P16941281646937117068.Spec : Prop :=
  ∀ n, P16941281646937117068.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P17482597123916541250

`∑{p}[A006094(n+1), #*A000720(#)]`
-/

namespace A152117.P17482597123916541250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℤ) * A000720 p

end

end A152117.P17482597123916541250

namespace A152117

/-- `∑{p}[A006094(n+1), #*A000720(#)]` -/
def P17482597123916541250.Spec : Prop :=
  ∀ n, P17482597123916541250.a n = A152117 (n + 1)

end A152117

/-! ## A152117.P5958596300388381732

`∑{p}[A006094(n+1), #*A049084(#)]`
-/

namespace A152117.P5958596300388381732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℤ) * A049084 p

end

end A152117.P5958596300388381732

namespace A152117

/-- `∑{p}[A006094(n+1), #*A049084(#)]` -/
def P5958596300388381732.Spec : Prop :=
  ∀ n, P5958596300388381732.a n = A152117 (n + 1)

end A152117

/-!
# A152118: a(n) = Product_{k=1..floor((n-1)/2)} (4 + 4*cos(k*Pi/n)^2).

The programs for A152118, the canonical program `A152118.P6150262562706169769` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152118 has offset 0).

The definition of A152118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152118.P10926447195842637743

`ogf((1+x-5x^2-x^3+x^4)/(1-6x^2+x^4))`
-/

namespace A152118.P10926447195842637743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -5, -1, 1] [1, 0, -6, 0, 1] n

end

end A152118.P10926447195842637743

namespace A152118

/-- `ogf((1+x-5x^2-x^3+x^4)/(1-6x^2+x^4))` -/
def P10926447195842637743.Spec : Prop :=
  ∀ n, P10926447195842637743.a n = A152118 n

/-- Found by the tactic `generating_function`. -/
theorem P10926447195842637743.correct : P10926447195842637743.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152118, Nat.add_sub_cancel, A152118.P10926447195842637743.a, A152118.P6150262562706169769.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152118

/-! ## A152118.P6150262562706169769

`6*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5, a(4)=6`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152118

/-- `6*a(n-2)-a(n-4)` -/
def P6150262562706169769.Spec : Prop :=
  ∀ n, P6150262562706169769.a n = A152118 n

theorem P6150262562706169769.correct : P6150262562706169769.Spec := by
  intro n
  simp only [A152118]

end A152118

/-! ## A152118.P15293403569081037566

`A041011(abs(1-n))`
-/

namespace A152118.P15293403569081037566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041011 |1 - (n : ℤ)|.toNat

end

end A152118.P15293403569081037566

namespace A152118

/-- `A041011(abs(1-n))` -/
def P15293403569081037566.Spec : Prop :=
  ∀ n, P15293403569081037566.a n = A152118 n

end A152118

/-! ## A152118.P2615348408682447602

`lcm(2, A215928(n))/2`
-/

namespace A152118.P2615348408682447602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A215928 n) : ℚ) / 2

end

end A152118.P2615348408682447602

namespace A152118

/-- `lcm(2, A215928(n))/2` -/
def P2615348408682447602.Spec : Prop :=
  ∀ n, P2615348408682447602.a n = (A152118 n : ℚ)

end A152118

/-! ## A152118.P2533155798857608435

`a(n-1)+a(n-1)+a(n-2)-A215936(n+1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A152118.P2533155798857608435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2)) - A215936 (n + 1)

end

end A152118.P2533155798857608435

namespace A152118

/-- `a(n-1)+a(n-1)+a(n-2)-A215936(n+1)` -/
def P2533155798857608435.Spec : Prop :=
  ∀ n, P2533155798857608435.a n = A152118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2533155798857608435.correct : P2533155798857608435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152118] [A152118.P2533155798857608435.a, A152118.P6150262562706169769.a] [A215936, A215936.P2239609118540211987.a]

end A152118

/-! ## A152118.P1618630859934210790

`A215928(n)/A040001(n)`
-/

namespace A152118.P1618630859934210790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215928 n : ℚ) / (A040001 n : ℚ)

end

end A152118.P1618630859934210790

namespace A152118

/-- `A215928(n)/A040001(n)` -/
def P1618630859934210790.Spec : Prop :=
  ∀ n, P1618630859934210790.a n = (A152118 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1618630859934210790.correct : P1618630859934210790.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152118] [A152118.P1618630859934210790.a, A152118.P6150262562706169769.a] [A040001, A040001.P3736219326973752799.a, A215928, A215928.P9292469542158918024.a]

end A152118

/-! ## A152118.P3524913907223076868

`abs(A215928(n)/A280193(n))`
-/

namespace A152118.P3524913907223076868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A215928 n : ℚ) / (A280193 n : ℚ)|

end

end A152118.P3524913907223076868

namespace A152118

/-- `abs(A215928(n)/A280193(n))` -/
def P3524913907223076868.Spec : Prop :=
  ∀ n, P3524913907223076868.a n = (A152118 n : ℚ)

end A152118

/-! ## A152118.P7511599601459568674

`A215928(n)/(Δ[A065033(n)]+1)`
-/

namespace A152118.P7511599601459568674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215928 n : ℚ) / (f1 (n + 1) - f1 n + 1 : ℚ)

end

end A152118.P7511599601459568674

namespace A152118

/-- `A215928(n)/(Δ[A065033(n)]+1)` -/
def P7511599601459568674.Spec : Prop :=
  ∀ n, P7511599601459568674.a n = (A152118 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7511599601459568674.correct : P7511599601459568674.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152118] [A152118.P7511599601459568674.f1, A152118.P7511599601459568674.a, A152118.P6150262562706169769.a] [A065033, A065033.P13150710762287634520.a, A215928, A215928.P9292469542158918024.a]

end A152118

/-! ## A152118.P15844764709608330115

`ceil(A215928(n)/A215926(3*(n+1)))`
-/

namespace A152118.P15844764709608330115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A215928 n : ℚ) / (A215926 (3 * (n + 1)) : ℚ)⌉

end

end A152118.P15844764709608330115

namespace A152118

/-- `ceil(A215928(n)/A215926(3*(n+1)))` -/
def P15844764709608330115.Spec : Prop :=
  ∀ n, P15844764709608330115.a n = A152118 n

end A152118

/-! ## A152118.P179678713451786083

`A215928(n)/A133310(Δ[A065033(n)])`
-/

namespace A152118.P179678713451786083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215928 n : ℚ) / (A133310 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A152118.P179678713451786083

namespace A152118

/-- `A215928(n)/A133310(Δ[A065033(n)])` -/
def P179678713451786083.Spec : Prop :=
  ∀ n, P179678713451786083.a n = (A152118 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P179678713451786083.correct : P179678713451786083.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152118] [A152118.P179678713451786083.f1, A152118.P179678713451786083.a, A152118.P6150262562706169769.a] [A065033, A065033.P13150710762287634520.a, A133310, A133310.P8393006786652813398.a, A215928, A215928.P9292469542158918024.a]

end A152118

/-! ## A152118.P9256165017801648123

`A000007(n)+A000129(n)/A000034(n+1)`
-/

namespace A152118.P9256165017801648123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n : ℚ) + (A000129 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A152118.P9256165017801648123

namespace A152118

/-- `A000007(n)+A000129(n)/A000034(n+1)` -/
def P9256165017801648123.Spec : Prop :=
  ∀ n, P9256165017801648123.a n = (A152118 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9256165017801648123.correct : P9256165017801648123.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152118] [A152118.P9256165017801648123.a, A152118.P6150262562706169769.a] [A000007, A000007.P6599383543502402472.a, A000034, A000034.P10773112074177680709.a, A000129, A000129.P3563729298025900801.a]

end A152118

/-! ## A152118.P13706593042738743127

`A052542(n)/A000079(n)%6`
-/

namespace A152118.P13706593042738743127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052542 n : ℚ) / (Int.tmod (A000079 n) 6 : ℚ)

end

end A152118.P13706593042738743127

namespace A152118

/-- `A052542(n)/A000079(n)%6` -/
def P13706593042738743127.Spec : Prop :=
  ∀ n, P13706593042738743127.a n = (A152118 n : ℚ)

end A152118

/-! ## A152118.P4491418254044400491

`lcm(4, A052542(n))/4`
-/

namespace A152118.P4491418254044400491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 4 (A052542 n) : ℚ) / 4

end

end A152118.P4491418254044400491

namespace A152118

/-- `lcm(4, A052542(n))/4` -/
def P4491418254044400491.Spec : Prop :=
  ∀ n, P4491418254044400491.a n = (A152118 n : ℚ)

end A152118

/-!
# A152119: a(n) = Product_{k=1..(n-1)/2} (5 + 4*cos(k*Pi/n)^2).

The programs for A152119, the canonical program `A152119.P7709531089762811087` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152119 has offset 0).

The definition of A152119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152119.P10974073219973821678

`ogf((1+x-6x^2-x^3+x^4)/(1-7x^2+x^4))`
-/

namespace A152119.P10974073219973821678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -6, -1, 1] [1, 0, -7, 0, 1] n

end

end A152119.P10974073219973821678

namespace A152119

/-- `ogf((1+x-6x^2-x^3+x^4)/(1-7x^2+x^4))` -/
def P10974073219973821678.Spec : Prop :=
  ∀ n, P10974073219973821678.a n = A152119 n

/-- Found by the tactic `generating_function`. -/
theorem P10974073219973821678.correct : P10974073219973821678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152119, Nat.add_sub_cancel, A152119.P10974073219973821678.a, A152119.P7709531089762811087.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152119

/-! ## A152119.P7709531089762811087

`7*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=6, a(4)=7`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152119

/-- `7*a(n-2)-a(n-4)` -/
def P7709531089762811087.Spec : Prop :=
  ∀ n, P7709531089762811087.a n = A152119 n

theorem P7709531089762811087.correct : P7709531089762811087.Spec := by
  intro n
  simp only [A152119]

end A152119

/-! ## A152119.P1620968247679742115

`gcd(A099483(2*n), A099484(comp[2*(n+1)]))`
-/

namespace A152119.P1620968247679742115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A099483 (2 * n)) (A099484 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A152119.P1620968247679742115

namespace A152119

/-- `gcd(A099483(2*n), A099484(comp[2*(n+1)]))` -/
def P1620968247679742115.Spec : Prop :=
  ∀ n, (P1620968247679742115.a n : ℤ) = A152119 n

end A152119

/-! ## A152119.P15687413037367338596

`gcd(A004187(n), A099483(A004277(n)))`
-/

namespace A152119.P15687413037367338596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004187 n) (A099483 (A004277 n).toNat)

end

end A152119.P15687413037367338596

namespace A152119

/-- `gcd(A004187(n), A099483(A004277(n)))` -/
def P15687413037367338596.Spec : Prop :=
  ∀ n, (P15687413037367338596.a n : ℤ) = A152119 n

end A152119

/-! ## A152119.P11057880874637701968

`A008620(floor(A212804(3*n+1)/A005247(n)))`
-/

namespace A152119.P11057880874637701968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 ⌊(A212804 (3 * n + 1) : ℚ) / (A005247 n : ℚ)⌋.toNat

end

end A152119.P11057880874637701968

namespace A152119

/-- `A008620(floor(A212804(3*n+1)/A005247(n)))` -/
def P11057880874637701968.Spec : Prop :=
  ∀ n, P11057880874637701968.a n = A152119 n

end A152119

/-!
# A152120: a(n) = 2^n * Product_{k=1..(n-1)/2} (2 + 3*cos(k*Pi/n)^2).

The programs for A152120, the canonical program `A152120.P11051798432868211722` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152120 has offset 0).

The definition of A152120 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152120.P11051798432868211722

`ogf((1+2x-10x^2-6x^3+9x^4)/(1-14x^2+9x^4))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152120

/-- `ogf((1+2x-10x^2-6x^3+9x^4)/(1-14x^2+9x^4))` -/
def P11051798432868211722.Spec : Prop :=
  ∀ n, P11051798432868211722.a n = A152120 n

theorem P11051798432868211722.correct : P11051798432868211722.Spec := by
  intro n
  simp only [A152120]

end A152120

/-! ## A152120.P13496051817675312253

`14*a(n-2)-9*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=22, a(4)=56`
-/

namespace A152120.P13496051817675312253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 22, 56] fun n a =>
  14 * a (n - 2) - 9 * a (n - 4)

end

end A152120.P13496051817675312253

namespace A152120

/-- `14*a(n-2)-9*a(n-4)` -/
def P13496051817675312253.Spec : Prop :=
  ∀ n, P13496051817675312253.a n = A152120 n

/-- Found by the tactic `generating_function`. -/
theorem P13496051817675312253.correct : P13496051817675312253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152120, Nat.add_sub_cancel, A152120.P13496051817675312253.a, A152120.P11051798432868211722.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152120

/-!
# A152121: a(0) = 4; for n>0, a(n) = a(n-1)^2 - 2^(1+2^(n-1)).

The programs for A152121, the canonical program `A152121.P7074042358979531884` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152121 has offset 0).

The definition of A152121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152121.P7074042358979531884

`a(n-1)²-2^(1+2^(n-1))` with `a(0)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152121

/-- `a(n-1)²-2^(1+2^(n-1))` -/
def P7074042358979531884.Spec : Prop :=
  ∀ n, P7074042358979531884.a n = (A152121 n : ℝ)

end A152121

/-! ## A152121.P4213642993731950868

`A056236(2^n)`
-/

namespace A152121.P4213642993731950868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 (2 ^ n)

end

end A152121.P4213642993731950868

namespace A152121

/-- `A056236(2^n)` -/
def P4213642993731950868.Spec : Prop :=
  ∀ n, P4213642993731950868.a n = A152121 n

end A152121

/-! ## A152121.P1456530592237258132

`A030435(2^(n+1))`
-/

namespace A152121.P1456530592237258132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030435 (2 ^ (n + 1))

end

end A152121.P1456530592237258132

namespace A152121

/-- `A030435(2^(n+1))` -/
def P1456530592237258132.Spec : Prop :=
  ∀ n, P1456530592237258132.a n = A152121 n

end A152121

/-! ## A152121.P18073784100072034757

`2*A006012(2^n)`
-/

namespace A152121.P18073784100072034757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006012 (2 ^ n)

end

end A152121.P18073784100072034757

namespace A152121

/-- `2*A006012(2^n)` -/
def P18073784100072034757.Spec : Prop :=
  ∀ n, P18073784100072034757.a n = A152121 n

end A152121

/-!
# A152122: a(n) = Product_{k=1..(n-1)/2} 1 + 4*cos(k*Pi/n)^2 + 16*cos(k*Pi/n)^4 + 64*cos(k*Pi/n)^6 + 256*cos(k*Pi/n)^8.

The programs for A152122, there is no canonical definition to state claims against.
-/

/-! ## A152122.P16352001051438722643

`A028234(A329345(n+1)+A062569(n))`
-/

namespace A152122.P16352001051438722643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A329345 (n + 1) + A062569 n).toNat

end

end A152122.P16352001051438722643

/-! ## A152122.P9538879692949586477

`A147336(comp[n²]+n)`
-/

namespace A152122.P9538879692949586477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147336 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A152122.P9538879692949586477

/-!
# A152123: 3^a(n) is the order of the free commutative Moufang loop of exponent 3 on n generators.

The programs for A152123, there is no canonical definition to state claims against.
-/

/-! ## A152123.P10520918882732630539

`A013929(A086405(n))`
-/

namespace A152123.P10520918882732630539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (A086405 n).toNat

end

end A152123.P10520918882732630539

/-!
# A152124: Number of partitions of a 2 x n rectangle into connected pieces consisting of unit squares cut along lattice lines (like a 2-d analog of a partition into integers) in which each piece has rotational symmetry.

The programs for A152124, there is no canonical definition to state claims against.
-/

/-! ## A152124.P15829645845275558705

`A026922(A150868(n+1))`
-/

namespace A152124.P15829645845275558705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A150868 (n + 1)).toNat

end

end A152124.P15829645845275558705

/-! ## A152124.P4988710562892479960

`A147722(n)-A350386(A159289(n))`
-/

namespace A152124.P4988710562892479960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n - A350386 (A159289 n).toNat

end

end A152124.P4988710562892479960

/-!
# A152125: Consider a square grid with side n consisting of n^2 cells (or points); a(n) is the minimal number of points that can be painted black so that, out of any four points forming a square with sides parallel to the sides of the grid, at least one of the four is black.

The programs for A152125, there is no canonical definition to state claims against.
-/

/-! ## A152125.P13960945709989409916

`∑[comp[12*n]-(2-char[n²])]`
-/

namespace A152125.P13960945709989409916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (2 - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152125.P13960945709989409916

/-! ## A152125.P2840018586092970951

`fp[sqrt(A283794(n+1))]`
-/

namespace A152125.P2840018586092970951
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A283794 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A152125.P2840018586092970951

/-! ## A152125.P9579767424637956244

`round(∑[log(A132220(n+1))])`
-/

namespace A152125.P9579767424637956244
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A132220 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152125.P9579767424637956244

/-! ## A152125.P12403425567869295721

`floor(∑[log2(A179807(n+2))])`
-/

namespace A152125.P12403425567869295721
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A179807 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A152125.P12403425567869295721

/-! ## A152125.P14714185234100556720

`(n+1)²-A227133(n+1)`
-/

namespace A152125.P14714185234100556720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A227133 (n + 1)

end

end A152125.P14714185234100556720

/-!
# A152126: If f(x) = x^3+x^5+x^11+x^17+x^29+x^41+..., where the exponents are the smaller twin of twin prime pairs, consider {f(x)}^2 and write the exponents of that expansion down : x^6+2x^8+x^10+2x^12+.... The proposed sequence is that sequence of exponents.

The programs for A152126, there is no canonical definition to state claims against.
-/

/-! ## A152126.P16060922496616652559

`A249628(1+n)-2`
-/

namespace A152126.P16060922496616652559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249628 (1 + n) - 2

end

end A152126.P16060922496616652559

/-! ## A152126.P2971023545495132085

`A023444(A249628(1+n))`
-/

namespace A152126.P2971023545495132085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A249628 (1 + n)).toNat

end

end A152126.P2971023545495132085

/-! ## A152126.P17076798967623402311

`A023445(A249628(1+n)+1)`
-/

namespace A152126.P17076798967623402311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A249628 (1 + n) + 1).toNat

end

end A152126.P17076798967623402311

/-! ## A152126.P13829615812717359217

`A023448(A249628(n+1)+4)`
-/

namespace A152126.P13829615812717359217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A249628 (n + 1) + 4).toNat

end

end A152126.P13829615812717359217

/-! ## A152126.P5528583572219086660

`A152832(2*A249628(n+1))`
-/

namespace A152126.P5528583572219086660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152832 (2 * A249628 (n + 1)).toNat

end

end A152126.P5528583572219086660

/-! ## A152126.P15026784346230922678

`A004275(A249628(n+1)/2)`
-/

namespace A152126.P15026784346230922678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (SequenceMachineLib.roundAway ((A249628 (n + 1) : ℚ) / 2)).toNat

end

end A152126.P15026784346230922678

/-! ## A152126.P3294705922482907587

`A046666(lcm(2, A249628(n+1)))`
-/

namespace A152126.P3294705922482907587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046666 (Int.lcm 2 (A249628 (n + 1)))

end

end A152126.P3294705922482907587

/-! ## A152126.P6635322739969940664

`2*A258071(A249628(n+1)/2)`
-/

namespace A152126.P6635322739969940664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A258071 (SequenceMachineLib.roundAway ((A249628 (n + 1) : ℚ) / 2)).toNat

end

end A152126.P6635322739969940664

/-! ## A152126.P15442151878325224263

`A258071(A249628(n+1)+log2(1/2))`
-/

namespace A152126.P15442151878325224263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258071 (SequenceMachineLib.roundAway ((A249628 (n + 1) : ℝ) + Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat

end

end A152126.P15442151878325224263

/-! ## A152126.P14271356094919909523

`(A249628(n+1)+A187797(n+1))%A334160(n+1)`
-/

namespace A152126.P14271356094919909523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A249628 (n + 1) + A187797 (n + 1)) (A334160 (n + 1))

end

end A152126.P14271356094919909523

/-!
# A152132: Maximal length of rook tour on an n X n+1 board.

The programs for A152132, the canonical program `A152132.P4518160449913239837` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152132 has offset 1).

The definition of A152132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152132.P15024237307445744901

`ogf((2+2x+6x^2+4x^3+4x^4-2x^5)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A152132.P15024237307445744901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 6, 4, 4, -2] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A152132.P15024237307445744901

namespace A152132

/-- `ogf((2+2x+6x^2+4x^3+4x^4-2x^5)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P15024237307445744901.Spec : Prop :=
  ∀ n, P15024237307445744901.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P4518160449913239837

`2*(n+1)^3/3+(n+1)²-7*(n+1)/6+3/4-(-1)^(n+1)/4-A087960(n+1)/2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152132

/-- `2*(n+1)^3/3+(n+1)²-7*(n+1)/6+3/4-(-1)^(n+1)/4-A087960(n+1)/2` -/
def P4518160449913239837.Spec : Prop :=
  ∀ n, P4518160449913239837.a n = (A152132 (n + 1) : ℚ)

end A152132

/-! ## A152132.P7080965132962196628

`∑[2*or((n+2)*n, char[4*n])]`
-/

namespace A152132.P7080965132962196628
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lor ((n + 2) * n) (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152132.P7080965132962196628

namespace A152132

/-- `∑[2*or((n+2)*n, char[4*n])]` -/
def P7080965132962196628.Spec : Prop :=
  ∀ n, (P7080965132962196628.a n : ℤ) = A152132 (n + 1)

end A152132

/-! ## A152132.P14600823039061259677

`∑[2*(A047411(1+n)+n²)]`
-/

namespace A152132.P14600823039061259677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047411 (1 + n) + (n ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152132.P14600823039061259677

namespace A152132

/-- `∑[2*(A047411(1+n)+n²)]` -/
def P14600823039061259677.Spec : Prop :=
  ∀ n, P14600823039061259677.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P1402291652484583894

`∑[2*((n+1)²-A166486(n))]`
-/

namespace A152132.P1402291652484583894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n + 1) ^ 2 : ℤ) - A166486 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152132.P1402291652484583894

namespace A152132

/-- `∑[2*((n+1)²-A166486(n))]` -/
def P1402291652484583894.Spec : Prop :=
  ∀ n, P1402291652484583894.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P3158952492386268866

`2*(∑[(n+1)²]-A057353(n+1))`
-/

namespace A152132.P3158952492386268866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A057353 (n + 1))

end

end A152132.P3158952492386268866

namespace A152132

/-- `2*(∑[(n+1)²]-A057353(n+1))` -/
def P3158952492386268866.Spec : Prop :=
  ∀ n, P3158952492386268866.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P5520132909775839440

`2*(A008621(n)+∑[A005563(n)])`
-/

namespace A152132.P5520132909775839440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008621 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152132.P5520132909775839440

namespace A152132

/-- `2*(A008621(n)+∑[A005563(n)])` -/
def P5520132909775839440.Spec : Prop :=
  ∀ n, P5520132909775839440.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P10914421462311128717

`2*(A047732(n)+A004526(A004526(n)))`
-/

namespace A152132.P10914421462311128717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047732 n + A004526 (A004526 n).toNat)

end

end A152132.P10914421462311128717

namespace A152132

/-- `2*(A047732(n)+A004526(A004526(n)))` -/
def P10914421462311128717.Spec : Prop :=
  ∀ n, P10914421462311128717.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P4769653355224301725

`2*(A011848(n)+∑[A014848(n+1)])`
-/

namespace A152132.P4769653355224301725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A011848 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152132.P4769653355224301725

namespace A152132

/-- `2*(A011848(n)+∑[A014848(n+1)])` -/
def P4769653355224301725.Spec : Prop :=
  ∀ n, P4769653355224301725.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P5330173594642856103

`∑[2*(n+1)²]-A071934(2*(n+1))`
-/

namespace A152132.P5330173594642856103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A071934 (2 * (n + 1))

end

end A152132.P5330173594642856103

namespace A152132

/-- `∑[2*(n+1)²]-A071934(2*(n+1))` -/
def P5330173594642856103.Spec : Prop :=
  ∀ n, P5330173594642856103.a n = A152132 (n + 1)

end A152132

/-! ## A152132.P15467612718430787862

`∑[A188653(2*(n+1))+A164660(n+1)]`
-/

namespace A152132.P15467612718430787862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188653 (2 * (n + 1)) + A164660 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152132.P15467612718430787862

namespace A152132

/-- `∑[A188653(2*(n+1))+A164660(n+1)]` -/
def P15467612718430787862.Spec : Prop :=
  ∀ n, P15467612718430787862.a n = A152132 (n + 1)

end A152132

/-!
# A152133: Maximal length of rook tour on an n X n+2 board.

The programs for A152133, the canonical program `A152133.P17817758232064912030` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152133 has offset 1).

The definition of A152133 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152133.P17817758232064912030

`ogf((4+4x-2x^2+4x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152133

/-- `ogf((4+4x-2x^2+4x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P17817758232064912030.Spec : Prop :=
  ∀ n, P17817758232064912030.a n = A152133 (n + 1)

theorem P17817758232064912030.correct : P17817758232064912030.Spec := by
  intro n
  simp only [A152133, Nat.add_sub_cancel]

end A152133

/-! ## A152133.P2673062860309636519

`2*(n+1)^3/3+2*(n+1)²+(n+1)/3+3/2+(-1)^(n+1)/2`
-/

namespace A152133.P2673062860309636519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ 3 : ℚ) / 3 + (2 * (n + 1) ^ 2 : ℚ) + (n + 1 : ℚ) / 3 + (3 : ℚ) / 2 + ((-1) ^ (n + 1) : ℚ) / 2

end

end A152133.P2673062860309636519

namespace A152133

/-- `2*(n+1)^3/3+2*(n+1)²+(n+1)/3+3/2+(-1)^(n+1)/2` -/
def P2673062860309636519.Spec : Prop :=
  ∀ n, P2673062860309636519.a n = (A152133 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2673062860309636519.correct : P2673062860309636519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152133, Nat.add_sub_cancel, A152133.P2673062860309636519.a, A152133.P17817758232064912030.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152133

/-! ## A152133.P2969359088818903736

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=4, a(1)=16, a(2)=38, a(3)=78, a(4)=136`
-/

namespace A152133.P2969359088818903736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 16, 38, 78, 136] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A152133.P2969359088818903736

namespace A152133

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P2969359088818903736.Spec : Prop :=
  ∀ n, P2969359088818903736.a n = A152133 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2969359088818903736.correct : P2969359088818903736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152133, Nat.add_sub_cancel, A152133.P2969359088818903736.a, A152133.P17817758232064912030.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152133

/-! ## A152133.P8461911778575399623

`2*(1+∑[∑[A163980(n+1)]])`
-/

namespace A152133.P8461911778575399623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163980 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152133.P8461911778575399623

namespace A152133

/-- `2*(1+∑[∑[A163980(n+1)]])` -/
def P8461911778575399623.Spec : Prop :=
  ∀ n, P8461911778575399623.a n = A152133 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8461911778575399623.correct : P8461911778575399623.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152133] [A152133.P8461911778575399623.f2, A152133.P8461911778575399623.f1, A152133.P8461911778575399623.a, A152133.P17817758232064912030.a] [A163980, A163980.P5773084726298285759.a]

end A152133

/-! ## A152133.P6889941312149647438

`2*(∑[A007310(n+1)+n²]+1)`
-/

namespace A152133.P6889941312149647438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A152133.P6889941312149647438

namespace A152133

/-- `2*(∑[A007310(n+1)+n²]+1)` -/
def P6889941312149647438.Spec : Prop :=
  ∀ n, P6889941312149647438.a n = A152133 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6889941312149647438.correct : P6889941312149647438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152133] [A152133.P6889941312149647438.f1, A152133.P6889941312149647438.a, A152133.P17817758232064912030.a] [A007310, A007310.P9946423629536973135.a]

end A152133

/-! ## A152133.P5139963841186993230

`2*(A099392(n+2)+∑[(n+1)²])`
-/

namespace A152133.P5139963841186993230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A099392 (n + 2) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A152133.P5139963841186993230

namespace A152133

/-- `2*(A099392(n+2)+∑[(n+1)²])` -/
def P5139963841186993230.Spec : Prop :=
  ∀ n, P5139963841186993230.a n = A152133 (n + 1)

end A152133

/-!
# A152134: Maximal length of rook tour on an n X n+3 board.

The programs for A152134, the canonical program `A152134.P920986117813902000` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152134 has offset 1).

The definition of A152134 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152134.P14422868005673579864

`ogf((8+6x^2+4x^3-2x^4)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A152134.P14422868005673579864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 0, 6, 4, -2] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A152134.P14422868005673579864

namespace A152134

/-- `ogf((8+6x^2+4x^3-2x^4)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P14422868005673579864.Spec : Prop :=
  ∀ n, P14422868005673579864.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P920986117813902000

`17*(n+1)/6+3/4+2*(n+1)^3/3+3*(n+1)²+A132429(n+4)/4`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152134

/-- `17*(n+1)/6+3/4+2*(n+1)^3/3+3*(n+1)²+A132429(n+4)/4` -/
def P920986117813902000.Spec : Prop :=
  ∀ n, P920986117813902000.a n = (A152134 (n + 1) : ℚ)

end A152134

/-! ## A152134.P11284098806814319774

`∑[2*(A047414(n+2)+(n+1)²)]`
-/

namespace A152134.P11284098806814319774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047414 (n + 2) + ((n + 1) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152134.P11284098806814319774

namespace A152134

/-- `∑[2*(A047414(n+2)+(n+1)²)]` -/
def P11284098806814319774.Spec : Prop :=
  ∀ n, P11284098806814319774.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P13253642294201375610

`∑[∑[A063218(A066530(n+1))]]`
-/

namespace A152134.P13253642294201375610
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063218 (A066530 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152134.P13253642294201375610

namespace A152134

/-- `∑[∑[A063218(A066530(n+1))]]` -/
def P13253642294201375610.Spec : Prop :=
  ∀ n, P13253642294201375610.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P6878876242927059484

`2*(A008621(n)+∑[A005563(n+1)])`
-/

namespace A152134.P6878876242927059484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008621 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152134.P6878876242927059484

namespace A152134

/-- `2*(A008621(n)+∑[A005563(n+1)])` -/
def P6878876242927059484.Spec : Prop :=
  ∀ n, P6878876242927059484.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P239546651855857483

`∑[∑[A317613(2*n+1)+A005408(n+2)]]`
-/

namespace A152134.P239546651855857483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317613 (2 * n + 1) + A005408 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152134.P239546651855857483

namespace A152134

/-- `∑[∑[A317613(2*n+1)+A005408(n+2)]]` -/
def P239546651855857483.Spec : Prop :=
  ∀ n, P239546651855857483.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P16809126790073512147

`∑[∑[A005843(A116966(n+1)+1+n)]]`
-/

namespace A152134.P16809126790073512147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A116966 (n + 1) + 1 + (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152134.P16809126790073512147

namespace A152134

/-- `∑[∑[A005843(A116966(n+1)+1+n)]]` -/
def P16809126790073512147.Spec : Prop :=
  ∀ n, P16809126790073512147.a n = A152134 (n + 1)

end A152134

/-! ## A152134.P15997634650667594993

`∑[A282939(n+1)+∑[4*(n+1)]]`
-/

namespace A152134.P15997634650667594993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282939 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152134.P15997634650667594993

namespace A152134

/-- `∑[A282939(n+1)+∑[4*(n+1)]]` -/
def P15997634650667594993.Spec : Prop :=
  ∀ n, P15997634650667594993.a n = A152134 (n + 1)

end A152134

/-!
# A152135: Maximal length of rook tour on an n X n+4 board.

The programs for A152135, the canonical program `A152135.P12300025240775283503` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152135 has offset 1).

The definition of A152135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152135.P12300025240775283503

`ogf((12-10x^2+8x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152135

/-- `ogf((12-10x^2+8x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P12300025240775283503.Spec : Prop :=
  ∀ n, P12300025240775283503.a n = A152135 (n + 1)

theorem P12300025240775283503.correct : P12300025240775283503.Spec := by
  intro n
  simp only [A152135, Nat.add_sub_cancel]

end A152135

/-! ## A152135.P11854048473093832987

`19*(n+1)/3+3/2+2*(n+1)^3/3+4*(n+1)²+(-1)^(n+1)/2`
-/

namespace A152135.P11854048473093832987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (19 * (n + 1) : ℚ) / 3 + (3 : ℚ) / 2 + (2 * (n + 1) ^ 3 : ℚ) / 3 + (4 * (n + 1) ^ 2 : ℚ) + ((-1) ^ (n + 1) : ℚ) / 2

end

end A152135.P11854048473093832987

namespace A152135

/-- `19*(n+1)/3+3/2+2*(n+1)^3/3+4*(n+1)²+(-1)^(n+1)/2` -/
def P11854048473093832987.Spec : Prop :=
  ∀ n, P11854048473093832987.a n = (A152135 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11854048473093832987.correct : P11854048473093832987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152135, Nat.add_sub_cancel, A152135.P11854048473093832987.a, A152135.P12300025240775283503.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152135

/-! ## A152135.P6802771273342257220

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=12, a(1)=36, a(2)=74, a(3)=134, a(4)=216`
-/

namespace A152135.P6802771273342257220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 36, 74, 134, 216] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A152135.P6802771273342257220

namespace A152135

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P6802771273342257220.Spec : Prop :=
  ∀ n, P6802771273342257220.a n = A152135 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6802771273342257220.correct : P6802771273342257220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152135, Nat.add_sub_cancel, A152135.P6802771273342257220.a, A152135.P12300025240775283503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152135

/-! ## A152135.P2497026718163778083

`2*(∑[∑[Δ[A085046(n+1)]+1]+2]+1)`
-/

namespace A152135.P2497026718163778083
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A152135.P2497026718163778083

namespace A152135

/-- `2*(∑[∑[Δ[A085046(n+1)]+1]+2]+1)` -/
def P2497026718163778083.Spec : Prop :=
  ∀ n, P2497026718163778083.a n = A152135 (n + 1)

end A152135

/-! ## A152135.P7341165373235575724

`2*(A008619(n+1)+∑[A028387(n+1)])`
-/

namespace A152135.P7341165373235575724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008619 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152135.P7341165373235575724

namespace A152135

/-- `2*(A008619(n+1)+∑[A028387(n+1)])` -/
def P7341165373235575724.Spec : Prop :=
  ∀ n, P7341165373235575724.a n = A152135 (n + 1)

end A152135

/-! ## A152135.P7163441918816547154

`Δ[A007972(n+3)-A000982(n)]`
-/

namespace A152135.P7163441918816547154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007972 (n + 3) - A000982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152135.P7163441918816547154

namespace A152135

/-- `Δ[A007972(n+3)-A000982(n)]` -/
def P7163441918816547154.Spec : Prop :=
  ∀ n, P7163441918816547154.a n = A152135 (n + 1)

end A152135

/-!
# A152136: a(0) = 0; thereafter a(n) is always the smallest integer > a(n-1) not leading to a contradiction, such that the concatenation of any two consecutive digits in the sequence is a prime.

The programs for A152136, there is no canonical definition to state claims against.
-/

/-! ## A152136.P12410516324921159066

`A152607(C(2, n²)+n)%A152601(n)`
-/

namespace A152136.P12410516324921159066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152607 (Nat.choose 2 (n ^ 2) + n)) (A152601 n)

end

end A152136.P12410516324921159066

/-! ## A152136.P5366371480759870567

`A152607(or(n, C(3, n²)))%A152601(n)`
-/

namespace A152136.P5366371480759870567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152607 (Nat.lor n (Nat.choose 3 (n ^ 2)))) (A152601 n)

end

end A152136.P5366371480759870567

/-!
# A152138: a(n) is the smallest N such that the {n,n+1}-leaper graph with 2n+1 rows and N columns has a Hamiltonian cycle.

The programs for A152138, there is no canonical definition to state claims against.
-/

/-! ## A152138.P2267000758220292268

`filter[A363488(n+4), A201439(#)]`
-/

namespace A152138.P2267000758220292268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363488 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A201439 (f1 j).toNat = 1) n)

end

end A152138.P2267000758220292268

/-! ## A152138.P11862236475871454567

`eq[A040001(n), A326404(A038722(n+1))]`
-/

namespace A152138.P11862236475871454567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326404 (A038722 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152138.P11862236475871454567

/-! ## A152138.P780924494365451693

`lt[A125746(A128710(n)+1), A000005(n+1)]+1`
-/

namespace A152138.P780924494365451693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125746 (A128710 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A152138.P780924494365451693

/-!
# A152140: Triangle read by rows: T(n,k) (n>=0, 0<=k<=n) = number of partitions of n into k odd parts.

The programs for A152140, there is no canonical definition to state claims against.
-/

/-! ## A152140.P12797427665200011545

`A257540(A313822(A342770(n)))`
-/

namespace A152140.P12797427665200011545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257540 (A313822 (A342770 n).toNat).toNat

end

end A152140.P12797427665200011545

/-! ## A152140.P6076691351180678025

`A332761(A136630(n))`
-/

namespace A152140.P6076691351180678025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332761 (A136630 n).toNat

end

end A152140.P6076691351180678025

/-! ## A152140.P15241786724593357097

`row(A057515(A136630(n)²))`
-/

namespace A152140.P15241786724593357097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A057515 (A136630 n ^ 2).toNat).toNat

end

end A152140.P15241786724593357097

/-! ## A152140.P16253162479761255089

`A340102(A281442(n)²)`
-/

namespace A152140.P16253162479761255089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340102 (A281442 n ^ 2).toNat

end

end A152140.P16253162479761255089

/-! ## A152140.P11106491893405869850

`A078082(A147312(n))`
-/

namespace A152140.P11106491893405869850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078082 (A147312 n).toNat

end

end A152140.P11106491893405869850

/-!
# A152142: a(n) = Product_{k=1..floor((n-1)/2)} (1 + 4*sin(k*Pi/n)^2 + 16*sin(k*Pi/n)^4).

The programs for A152142, the canonical program `A152142.P5332717033805046698` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152142 has offset 0).

The definition of A152142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152142.P5332717033805046698

`ogf((1+x-6x^2+6x^3+9x^4-6x^5-8x^6-x^7+x^8)/(1-7x^2+9x^4-7x^6+x^8))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152142

/-- `ogf((1+x-6x^2+6x^3+9x^4-6x^5-8x^6-x^7+x^8)/(1-7x^2+9x^4-7x^6+x^8))` -/
def P5332717033805046698.Spec : Prop :=
  ∀ n, P5332717033805046698.a n = A152142 n

theorem P5332717033805046698.correct : P5332717033805046698.Spec := by
  intro n
  simp only [A152142]

end A152142

/-!
# A152143: A sixth degree product form sequence: a(n)=Product[(1 + 4*Sin[k*Pi/n]^2 + 16*Sin[k*Pi/n]^4 + 64*Sin[k*Pi/n]^6), {k, 1, Floor[(n - 1)/2]}].

The programs for A152143, there is no canonical definition to state claims against.
-/

/-! ## A152143.P17890287317253314458

`A266285(A014612(n+2)^A393093(n))`
-/

namespace A152143.P17890287317253314458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266285 (SequenceMachineLib.roundAway ((A014612 (n + 2) : ℚ) ^ (A393093 n : ℤ))).toNat

end

end A152143.P17890287317253314458

/-!
# A152146: Triangle read by rows: T(n,k) (n >= 0, 0 <= k <= n) = number of partitions of 2n into 2k odd parts.

The programs for A152146, there is no canonical definition to state claims against.
-/

/-! ## A152146.P2912345122223274473

`A152140(C(2*row(n)+1, 2)+2*col(n))`
-/

namespace A152146.P2912345122223274473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152140 (Nat.choose (2 * SequenceMachineLib.triRow n + 1) 2 + 2 * SequenceMachineLib.triCol n)

end

end A152146.P2912345122223274473

/-! ## A152146.P17456086850924998506

`A072233(A245300(n)+col(n))`
-/

namespace A152146.P17456086850924998506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (A245300 n + (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A152146.P17456086850924998506

/-! ## A152146.P9272970154976366363

`A060500(A246609(n))`
-/

namespace A152146.P9272970154976366363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A246609 n).toNat

end

end A152146.P9272970154976366363

/-! ## A152146.P15176372334141176587

`A124769(A184182(n))`
-/

namespace A152146.P15176372334141176587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 (A184182 n).toNat

end

end A152146.P15176372334141176587

/-! ## A152146.P2052142418823844703

`A086342(A281446(n))`
-/

namespace A152146.P2052142418823844703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (A281446 n).toNat

end

end A152146.P2052142418823844703

/-!
# A152148: Riordan array [exp(-x/2)(1-2x)^(-1/4),x].

The programs for A152148, there is no canonical definition to state claims against.
-/

/-! ## A152148.P1572998339551997362

`A341936(A152151(n))`
-/

namespace A152148.P1572998339551997362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341936 (A152151 n).toNat

end

end A152148.P1572998339551997362

/-! ## A152148.P16468639072870964834

`A309952(A152151(n)²)`
-/

namespace A152148.P16468639072870964834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309952 (A152151 n ^ 2).toNat

end

end A152148.P16468639072870964834

/-! ## A152148.P16258468442654291085

`A340327(A152151(n)²)`
-/

namespace A152148.P16258468442654291085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340327 (A152151 n ^ 2).toNat

end

end A152148.P16258468442654291085

/-! ## A152148.P961465343455097664

`A008290(n)*A138121(A336021(n))`
-/

namespace A152148.P961465343455097664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008290 n * A138121 (A336021 n).toNat

end

end A152148.P961465343455097664

/-!
# A152150: Riordan array [exp(x^2/2+x^4/4),x].

The programs for A152150, there is no canonical definition to state claims against.
-/

/-! ## A152150.P1036991820868606510

`A099174(n)*A163352(A155038(n+1))`
-/

namespace A152150.P1036991820868606510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099174 n * A163352 (A155038 (n + 1)).toNat

end

end A152150.P1036991820868606510

/-! ## A152150.P1990986827388191357

`A000217(A053121(n))*A163352(A155038(n+1))`
-/

namespace A152150.P1990986827388191357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A053121 n).toNat * A163352 (A155038 (n + 1)).toNat

end

end A152150.P1990986827388191357

/-! ## A152150.P5204566551436545145

`A099174(n)*A232551(A288386(n))`
-/

namespace A152150.P5204566551436545145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099174 n * A232551 (A288386 n).toNat

end

end A152150.P5204566551436545145

/-! ## A152150.P9287258734802094383

`A008290(n)%A118551(A147309(n))`
-/

namespace A152150.P9287258734802094383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008290 n) (A118551 (A147309 n).toNat)

end

end A152150.P9287258734802094383

/-! ## A152150.P4584677283852160029

`lcm(A008290(n), A008683(A135892(n)))`
-/

namespace A152150.P4584677283852160029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008290 n) (A008683 (A135892 n).toNat)

end

end A152150.P4584677283852160029

/-!
# A152151: Riordan array [(1-x)exp(x/(1-x)),x].

The programs for A152151, there is no canonical definition to state claims against.
-/

/-! ## A152151.P8257751148100958726

`A007318(n)*A288268(A025581(n))`
-/

namespace A152151.P8257751148100958726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A288268 (A025581 n).toNat

end

end A152151.P8257751148100958726

/-! ## A152151.P14875966582856421182

`abs(A130595(n)*A288268(A025581(n)))`
-/

namespace A152151.P14875966582856421182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n * A288268 (A025581 n).toNat|

end

end A152151.P14875966582856421182

/-! ## A152151.P3750169395581954826

`A341936(A152148(n))`
-/

namespace A152151.P3750169395581954826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341936 (A152148 n).toNat

end

end A152151.P3750169395581954826

/-! ## A152151.P6300894610284886833

`A000196(A374757(n)*A399479(n))`
-/

namespace A152151.P6300894610284886833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A374757 n * A399479 n).toNat

end

end A152151.P6300894610284886833

/-! ## A152151.P7119018250308665071

`and(A150647(A025581(n)), A154823(3*n+2))`
-/

namespace A152151.P7119018250308665071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A150647 (A025581 n).toNat) (A154823 (3 * n + 2))

end

end A152151.P7119018250308665071

/-!
# A152152: a(n) = Product_{k=1..n} (1 + 4*sin(2*Pi*k/n)^2).

The programs for A152152, the canonical program `A152152.P6350815298251437724` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152152 has offset 0).

The definition of A152152 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152152.P6350815298251437724

`A001350(n)²`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152152

/-- `A001350(n)²` -/
def P6350815298251437724.Spec : Prop :=
  ∀ n, P6350815298251437724.a n = A152152 n

theorem P6350815298251437724.correct : P6350815298251437724.Spec := by
  intro n
  simp only [A152152]

end A152152

/-! ## A152152.P5449415188472574800

`(1+(-1)^n-A000032(n))²`
-/

namespace A152152.P5449415188472574800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (-1) ^ n - A000032 n) ^ 2

end

end A152152.P5449415188472574800

namespace A152152

/-- `(1+(-1)^n-A000032(n))²` -/
def P5449415188472574800.Spec : Prop :=
  ∀ n, P5449415188472574800.a n = A152152 n

end A152152

/-! ## A152152.P4595030091040627906

`(1+A000045(n)-2*A000045(n+1)+(-1)^n)²`
-/

namespace A152152.P4595030091040627906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A000045 n - 2 * A000045 (n + 1) + (-1) ^ n) ^ 2

end

end A152152.P4595030091040627906

namespace A152152

/-- `(1+A000045(n)-2*A000045(n+1)+(-1)^n)²` -/
def P4595030091040627906.Spec : Prop :=
  ∀ n, P4595030091040627906.a n = A152152 n

end A152152

/-! ## A152152.P1511335464623859752

`ogf((x-2x^2+10x^3-14x^4+10x^5-2x^6+x^7)/(1-3x-3x^2+12x^3-12x^5+3x^6+3x^7-x^8))`
-/

namespace A152152.P1511335464623859752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 10, -14, 10, -2, 1] [1, -3, -3, 12, 0, -12, 3, 3, -1] n

end

end A152152.P1511335464623859752

namespace A152152

/-- `ogf((x-2x^2+10x^3-14x^4+10x^5-2x^6+x^7)/(1-3x-3x^2+12x^3-12x^5+3x^6+3x^7-x^8))` -/
def P1511335464623859752.Spec : Prop :=
  ∀ n, P1511335464623859752.a n = A152152 n

end A152152

/-! ## A152152.P6160929097901350318

`(abs(floor((-ϕ)^n))-1)²`
-/

namespace A152152.P6160929097901350318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|⌊(-Real.goldenRatio) ^ n⌋| - 1) ^ 2

end

end A152152.P6160929097901350318

namespace A152152

/-- `(abs(floor((-ϕ)^n))-1)²` -/
def P6160929097901350318.Spec : Prop :=
  ∀ n, P6160929097901350318.a n = A152152 n

end A152152

/-! ## A152152.P9123286145753832249

`∑{d}[n, A324484(#)]`
-/

namespace A152152.P9123286145753832249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A324484 d

end

end A152152.P9123286145753832249

namespace A152152

/-- `∑{d}[n, A324484(#)]` -/
def P9123286145753832249.Spec : Prop :=
  ∀ n, P9123286145753832249.a n = A152152 n

end A152152

/-! ## A152152.P4460477839499622039

`(2-A020878(n))^2`
-/

namespace A152152.P4460477839499622039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A020878 n) ^ 2

end

end A152152.P4460477839499622039

namespace A152152

/-- `(2-A020878(n))^2` -/
def P4460477839499622039.Spec : Prop :=
  ∀ n, P4460477839499622039.a n = A152152 n

/-- Found by the tactic `unfold_references`. -/
theorem P4460477839499622039.correct : P4460477839499622039.Spec := by
  intro n
  simp only [A152152, Nat.add_sub_cancel, A152152.P4460477839499622039.a, A152152.P6350815298251437724.a, A001350, A001350.P9806914175357381787.a, A020878, A020878.P2717610554730428774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152152

/-! ## A152152.P7735110752676698395

`∑{d}[n, #*A324485(#)]`
-/

namespace A152152.P7735110752676698395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A324485 d

end

end A152152.P7735110752676698395

namespace A152152

/-- `∑{d}[n, #*A324485(#)]` -/
def P7735110752676698395.Spec : Prop :=
  ∀ n, P7735110752676698395.a n = A152152 n

end A152152

/-! ## A152152.P2378305407733729346

`(A098600(n)-1)*A001350(n)`
-/

namespace A152152.P2378305407733729346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A098600 n - 1) * A001350 n

end

end A152152.P2378305407733729346

namespace A152152

/-- `(A098600(n)-1)*A001350(n)` -/
def P2378305407733729346.Spec : Prop :=
  ∀ n, P2378305407733729346.a n = A152152 n

end A152152

/-! ## A152152.P3185830768325029269

`A324487(n)^(2/3)`
-/

namespace A152152.P3185830768325029269
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A324487 n : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A152152.P3185830768325029269

namespace A152152

/-- `A324487(n)^(2/3)` -/
def P3185830768325029269.Spec : Prop :=
  ∀ n, P3185830768325029269.a n = (A152152 n : ℝ)

end A152152

/-!
# A152153: Positive residues of Pepin's Test for Fermat numbers using the base 3.

The programs for A152153, there is no canonical definition to state claims against.
-/

/-! ## A152153.P3209479135215274473

`(A152155(n)+A000215(n))%A000215(n)`
-/

namespace A152153.P3209479135215274473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152155 n + A000215 n) (A000215 n)

end

end A152153.P3209479135215274473

/-!
# A152154: Positive residues of Pepin's Test for Fermat numbers using either 5 or 10 for the base.

The programs for A152154, there is no canonical definition to state claims against.
-/

/-! ## A152154.P6563394644189277564

`(A152156(n)+A000215(n))%A000215(n)`
-/

namespace A152154.P6563394644189277564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152156 n + A000215 n) (A000215 n)

end

end A152154.P6563394644189277564

/-!
# A152157: Triangle read by rows: T(n,k) (n>=0, 0<=k<=n) = number of partitions of 2n+1 into 2k+1 odd parts.

The programs for A152157, the canonical program `A152157.P9371655048565318043` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152157 has offset 0).

The definition of A152157 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5150 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152157.P6912583986001331256

`A152140(C(2*row(n)+2, 2)+2*col(n)+1)`
-/

namespace A152157.P6912583986001331256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152140 (Nat.choose (2 * SequenceMachineLib.triRow n + 2) 2 + (2 * SequenceMachineLib.triCol n + 1))

end

end A152157.P6912583986001331256

namespace A152157

/-- `A152140(C(2*row(n)+2, 2)+2*col(n)+1)` -/
def P6912583986001331256.Spec : Prop :=
  ∀ n, P6912583986001331256.a n = A152157 n

end A152157

/-! ## A152157.P9371655048565318043

`A008284(A245300(n)+A002260(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152157

/-- `A008284(A245300(n)+A002260(n+1))` -/
def P9371655048565318043.Spec : Prop :=
  ∀ n, P9371655048565318043.a n = A152157 n

theorem P9371655048565318043.correct : P9371655048565318043.Spec := by
  intro n
  simp only [A152157]

end A152157

/-! ## A152157.P14312384698699807405

`A097304(A185868(n+1))`
-/

namespace A152157.P14312384698699807405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097304 (A185868 (n + 1)).toNat

end

end A152157.P14312384698699807405

namespace A152157

/-- `A097304(A185868(n+1))` -/
def P14312384698699807405.Spec : Prop :=
  ∀ n, P14312384698699807405.a n = A152157 n

end A152157

/-! ## A152157.P11205000772827334855

`A362960(A370771(n))`
-/

namespace A152157.P11205000772827334855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362960 (A370771 n).toNat

end

end A152157.P11205000772827334855

namespace A152157

/-- `A362960(A370771(n))` -/
def P11205000772827334855.Spec : Prop :=
  ∀ n, P11205000772827334855.a n = A152157 n

end A152157

/-! ## A152157.P14691218657526354088

`A122027(A370771(n))`
-/

namespace A152157.P14691218657526354088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122027 (A370771 n).toNat

end

end A152157.P14691218657526354088

namespace A152157

/-- `A122027(A370771(n))` -/
def P14691218657526354088.Spec : Prop :=
  ∀ n, P14691218657526354088.a n = A152157 n

end A152157

/-!
# A152158: A sequence set up on the first 1000 base ten Pi digits: a(n)=a(n-1)+a(n-2)*Floor[Mod[N[Pi*10^(n - 2), 1000], 10]].

The programs for A152158, there is no canonical definition to state claims against.
-/

/-! ## A152158.P7150040941854708698

`A000196(n)*A000196(A227941(n)²)`
-/

namespace A152158.P7150040941854708698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n * A000196 (A227941 n ^ 2).toNat

end

end A152158.P7150040941854708698

/-!
# A152159: A sequence set up on the base 16 Pi digits BBP: a(n)=Floor[Mod[(4/(8*n + 1) - 2/(8*n + 4) - 1/(8*n + 5) - 1/(8*n + 6))*16^n, 4]].

The programs for A152159, there is no canonical definition to state claims against.
-/

/-! ## A152159.P6134672274573402800

`A256993(A100585(2*(n+1)))-n`
-/

namespace A152159.P6134672274573402800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256993 (A100585 (2 * (n + 1))).toNat - (n : ℤ)

end

end A152159.P6134672274573402800

/-!
# A152161: a(n) = 100*n^2 + 100*n + 21.

The programs for A152161, the canonical program `A152161.P9122304770913121613` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152161 has offset 0).

The definition of A152161 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*n²+100*n+21` (program `A152161.P9122304770913121613`, by `A152161.P9122304770913121613.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152161.P17454712827528889220

`100*n*(n+1)+21`
-/

namespace A152161.P17454712827528889220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  100 * n * (n + 1) + 21

end

end A152161.P17454712827528889220

namespace A152161

/-- `100*n*(n+1)+21` -/
def P17454712827528889220.Spec : Prop :=
  ∀ n, (P17454712827528889220.a n : ℤ) = A152161 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17454712827528889220.correct : P17454712827528889220.Spec := by
  intro n
  simp only [A152161, Nat.add_sub_cancel, A152161.P17454712827528889220.a, A152161.P9122304770913121613.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152161

/-! ## A152161.P5401396208321253582

`ogf((21+158x+21x^2)/(1-3x+3x^2-x^3))`
-/

namespace A152161.P5401396208321253582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, 158, 21] [1, -3, 3, -1] n

end

end A152161.P5401396208321253582

namespace A152161

/-- `ogf((21+158x+21x^2)/(1-3x+3x^2-x^3))` -/
def P5401396208321253582.Spec : Prop :=
  ∀ n, P5401396208321253582.a n = A152161 n

/-- Found by the tactic `generating_function`. -/
theorem P5401396208321253582.correct : P5401396208321253582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152161, Nat.add_sub_cancel, A152161.P5401396208321253582.a, A152161.P9122304770913121613.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152161

/-! ## A152161.P9122304770913121613

`100*n²+100*n+21`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152161

/-- `100*n²+100*n+21` -/
def P9122304770913121613.Spec : Prop :=
  ∀ n, (P9122304770913121613.a n : ℤ) = A152161 n

theorem P9122304770913121613.correct : P9122304770913121613.Spec := by
  intro n
  simp only [A152161]

end A152161

/-! ## A152161.P2088775993843468736

`A017305(n)*A017353(n)`
-/

namespace A152161.P2088775993843468736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n * A017353 n

end

end A152161.P2088775993843468736

namespace A152161

/-- `A017305(n)*A017353(n)` -/
def P2088775993843468736.Spec : Prop :=
  ∀ n, P2088775993843468736.a n = A152161 n

/-- Found by the tactic `unfold_references`. -/
theorem P2088775993843468736.correct : P2088775993843468736.Spec := by
  intro n
  simp only [A152161, Nat.add_sub_cancel, A152161.P2088775993843468736.a, A152161.P9122304770913121613.a, A017305, A017305.P18400868229800390008.a, A017353, A017353.P13300573628236260796.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152161

/-! ## A152161.P4976280046165338946

`A061037(10*n+3+2)`
-/

namespace A152161.P4976280046165338946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061037 (10 * n + 3 + 2)

end

end A152161.P4976280046165338946

namespace A152161

/-- `A061037(10*n+3+2)` -/
def P4976280046165338946.Spec : Prop :=
  ∀ n, P4976280046165338946.a n = A152161 n

end A152161

/-! ## A152161.P6281495924534586484

`∑[200+a(n-1)]` with `a(0)=21, a(1)=200`
-/

namespace A152161.P6281495924534586484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [21, 200] fun n f1 =>
  200 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152161.P6281495924534586484

namespace A152161

/-- `∑[200+a(n-1)]` -/
def P6281495924534586484.Spec : Prop :=
  ∀ n, (P6281495924534586484.a n : ℤ) = A152161 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6281495924534586484.correct : P6281495924534586484.Spec := by
  sequence_tactic Tactics.keepers_merged [A152161] [A152161.P6281495924534586484.f1, A152161.P6281495924534586484.a, A152161.P9122304770913121613.a] []

end A152161

/-! ## A152161.P13091364120689818100

`lcm(A067870(n+1), A322490(n+1))`
-/

namespace A152161.P13091364120689818100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A067870 (n + 1)) (A322490 (n + 1))

end

end A152161.P13091364120689818100

namespace A152161

/-- `lcm(A067870(n+1), A322490(n+1))` -/
def P13091364120689818100.Spec : Prop :=
  ∀ n, (P13091364120689818100.a n : ℤ) = A152161 n

end A152161

/-! ## A152161.P1946021804002757282

`A078371(A016861(n))`
-/

namespace A152161.P1946021804002757282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078371 (A016861 n).toNat

end

end A152161.P1946021804002757282

namespace A152161

/-- `A078371(A016861(n))` -/
def P1946021804002757282.Spec : Prop :=
  ∀ n, P1946021804002757282.a n = A152161 n

end A152161

/-! ## A152161.P16861936917423601567

`A276704(A016897(n))`
-/

namespace A152161.P16861936917423601567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276704 (A016897 n).toNat

end

end A152161.P16861936917423601567

namespace A152161

/-- `A276704(A016897(n))` -/
def P16861936917423601567.Spec : Prop :=
  ∀ n, P16861936917423601567.a n = A152161 n

end A152161

/-! ## A152161.P17946129589220916955

`A028347(5*(2*n+1))`
-/

namespace A152161.P17946129589220916955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028347 (5 * (2 * n + 1))

end

end A152161.P17946129589220916955

namespace A152161

/-- `A028347(5*(2*n+1))` -/
def P17946129589220916955.Spec : Prop :=
  ∀ n, P17946129589220916955.a n = A152161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17946129589220916955.correct : P17946129589220916955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152161] [A152161.P17946129589220916955.a, A152161.P9122304770913121613.a] [A028347, A028347.P8641798902418417454.a]

end A152161

/-! ## A152161.P9844643651840042459

`A100451(5*(2*n+1))`
-/

namespace A152161.P9844643651840042459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100451 (5 * (2 * n + 1))

end

end A152161.P9844643651840042459

namespace A152161

/-- `A100451(5*(2*n+1))` -/
def P9844643651840042459.Spec : Prop :=
  ∀ n, P9844643651840042459.a n = A152161 n

end A152161

/-! ## A152161.P16009271886493916707

`A171621(5*(2*n+1))`
-/

namespace A152161.P16009271886493916707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171621 (5 * (2 * n + 1))

end

end A152161.P16009271886493916707

namespace A152161

/-- `A171621(5*(2*n+1))` -/
def P16009271886493916707.Spec : Prop :=
  ∀ n, P16009271886493916707.a n = A152161 n

end A152161

/-! ## A152161.P7283733138438025963

`A249859(5*(2*n+1))`
-/

namespace A152161.P7283733138438025963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249859 (5 * (2 * n + 1))

end

end A152161.P7283733138438025963

namespace A152161

/-- `A249859(5*(2*n+1))` -/
def P7283733138438025963.Spec : Prop :=
  ∀ n, P7283733138438025963.a n = A152161 n

end A152161

/-! ## A152161.P4982074968685533281

`A070262(A017305(n))`
-/

namespace A152161.P4982074968685533281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070262 (A017305 n).toNat

end

end A152161.P4982074968685533281

namespace A152161

/-- `A070262(A017305(n))` -/
def P4982074968685533281.Spec : Prop :=
  ∀ n, P4982074968685533281.a n = A152161 n

end A152161

/-! ## A152161.P7331307434756714382

`A142717(A017317(n))`
-/

namespace A152161.P7331307434756714382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142717 (A017317 n).toNat

end

end A152161.P7331307434756714382

namespace A152161

/-- `A142717(A017317(n))` -/
def P7331307434756714382.Spec : Prop :=
  ∀ n, P7331307434756714382.a n = A152161 n

end A152161

/-! ## A152161.P533292616881320779

`A247829(A164284(n+1))`
-/

namespace A152161.P533292616881320779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247829 (A164284 (n + 1)).toNat

end

end A152161.P533292616881320779

namespace A152161

/-- `A247829(A164284(n+1))` -/
def P533292616881320779.Spec : Prop :=
  ∀ n, P533292616881320779.a n = A152161 n

end A152161

/-! ## A152161.P15808316652377099771

`A265056(A016873(n))`
-/

namespace A152161.P15808316652377099771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 (A016873 n).toNat

end

end A152161.P15808316652377099771

namespace A152161

/-- `A265056(A016873(n))` -/
def P15808316652377099771.Spec : Prop :=
  ∀ n, P15808316652377099771.a n = A152161 n

end A152161

/-! ## A152161.P17650827738419803447

`A341092(A139245(n+1))`
-/

namespace A152161.P17650827738419803447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341092 (A139245 (n + 1)).toNat

end

end A152161.P17650827738419803447

namespace A152161

/-- `A341092(A139245(n+1))` -/
def P17650827738419803447.Spec : Prop :=
  ∀ n, P17650827738419803447.a n = A152161 n

end A152161

/-! ## A152161.P17049541320954797155

`A236203(A017377(2*n))`
-/

namespace A152161.P17049541320954797155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236203 (A017377 (2 * n)).toNat

end

end A152161.P17049541320954797155

namespace A152161

/-- `A236203(A017377(2*n))` -/
def P17049541320954797155.Spec : Prop :=
  ∀ n, P17049541320954797155.a n = A152161 n

end A152161

/-!
# A152163: a(n) = a(n-1)+a(n-2), n>1 ; a(0)=1, a(1)=-1.

The programs for A152163, the canonical program `A152163.P15912959983015136417` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152163 has offset 0).

The definition of A152163 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)` (program `A152163.P15912959983015136417`, by `A152163.P15912959983015136417.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152163.P1821476412131250878

`ogf((1-2x)/(1-x-x^2))`
-/

namespace A152163.P1821476412131250878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -1, -1] n

end

end A152163.P1821476412131250878

namespace A152163

/-- `ogf((1-2x)/(1-x-x^2))` -/
def P1821476412131250878.Spec : Prop :=
  ∀ n, P1821476412131250878.a n = A152163 n

/-- Found by the tactic `generating_function`. -/
theorem P1821476412131250878.correct : P1821476412131250878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152163, Nat.add_sub_cancel, A152163.P1821476412131250878.a, A152163.P15912959983015136417.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152163

/-! ## A152163.P15912959983015136417

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152163

/-- `a(n-1)+a(n-2)` -/
def P15912959983015136417.Spec : Prop :=
  ∀ n, P15912959983015136417.a n = A152163 n

theorem P15912959983015136417.correct : P15912959983015136417.Spec := by
  intro n
  simp only [A152163]

end A152163

/-! ## A152163.P8769731063646040294

`A000045(n+1)-2*A000045(n)`
-/

namespace A152163.P8769731063646040294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - 2 * A000045 n

end

end A152163.P8769731063646040294

namespace A152163

/-- `A000045(n+1)-2*A000045(n)` -/
def P8769731063646040294.Spec : Prop :=
  ∀ n, P8769731063646040294.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8769731063646040294.correct : P8769731063646040294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P8769731063646040294.a, A152163.P15912959983015136417.a] [A000045, A000045.P11838749114346432762.a]

end A152163

/-! ## A152163.P13293269424468619150

`a(n-2)-abs(a(n-1))` with `a(0)=1, a(1)=-1`
-/

namespace A152163.P13293269424468619150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  a (n - 2) - |a (n - 1)|

end

end A152163.P13293269424468619150

namespace A152163

/-- `a(n-2)-abs(a(n-1))` -/
def P13293269424468619150.Spec : Prop :=
  ∀ n, P13293269424468619150.a n = A152163 n

end A152163

/-! ## A152163.P16235400480506294411

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=-1`

`floor` is left out, it is the identity on integers.
-/

namespace A152163.P16235400480506294411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A152163.P16235400480506294411

namespace A152163

/-- `a(n-1)-floor(-a(n-2))` -/
def P16235400480506294411.Spec : Prop :=
  ∀ n, P16235400480506294411.a n = A152163 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16235400480506294411.correct : P16235400480506294411.Spec := by
  intro n
  simp only [A152163, Nat.add_sub_cancel, A152163.P16235400480506294411.a, A152163.P15912959983015136417.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152163

/-! ## A152163.P11876393672402979733

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=-1`

`round` is left out, it is the identity on integers.
-/

namespace A152163.P11876393672402979733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A152163.P11876393672402979733

namespace A152163

/-- `a(n-1)-round(-a(n-2))` -/
def P11876393672402979733.Spec : Prop :=
  ∀ n, P11876393672402979733.a n = A152163 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11876393672402979733.correct : P11876393672402979733.Spec := by
  intro n
  simp only [A152163, Nat.add_sub_cancel, A152163.P11876393672402979733.a, A152163.P15912959983015136417.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152163

/-! ## A152163.P14037113570913567687

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=-1`

`floor` is left out, it is the identity on integers.
-/

namespace A152163.P14037113570913567687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A152163.P14037113570913567687

namespace A152163

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P14037113570913567687.Spec : Prop :=
  ∀ n, P14037113570913567687.a n = A152163 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14037113570913567687.correct : P14037113570913567687.Spec := by
  intro n
  simp only [A152163, Nat.add_sub_cancel, A152163.P14037113570913567687.a, A152163.P15912959983015136417.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152163

/-! ## A152163.P10130171955741666667

`a(n-1)-(a(n-3)-a(n-1))` with `a(0)=1, a(1)=-1, a(2)=0`
-/

namespace A152163.P10130171955741666667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A152163.P10130171955741666667

namespace A152163

/-- `a(n-1)-(a(n-3)-a(n-1))` -/
def P10130171955741666667.Spec : Prop :=
  ∀ n, P10130171955741666667.a n = A152163 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10130171955741666667.correct : P10130171955741666667.Spec := by
  sequence_tactic Tactics.keepers_merged [A152163] [A152163.P10130171955741666667.a, A152163.P15912959983015136417.a] []

end A152163

/-! ## A152163.P14672114329363882570

`1-(A210673(n)+n)`
-/

namespace A152163.P14672114329363882570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A210673 n + (n : ℤ))

end

end A152163.P14672114329363882570

namespace A152163

/-- `1-(A210673(n)+n)` -/
def P14672114329363882570.Spec : Prop :=
  ∀ n, P14672114329363882570.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14672114329363882570.correct : P14672114329363882570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P14672114329363882570.a, A152163.P15912959983015136417.a] [A210673, A210673.P16713211653767744176.a]

end A152163

/-! ## A152163.P445341110221406485

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=-1, a(2)=0`
-/

namespace A152163.P445341110221406485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A152163.P445341110221406485

namespace A152163

/-- `2*a(n-1)-a(n-3)` -/
def P445341110221406485.Spec : Prop :=
  ∀ n, P445341110221406485.a n = A152163 n

/-- Found by the tactic `keepers_merged`. -/
theorem P445341110221406485.correct : P445341110221406485.Spec := by
  sequence_tactic Tactics.keepers_merged [A152163] [A152163.P445341110221406485.a, A152163.P15912959983015136417.a] []

end A152163

/-! ## A152163.P16528631581445210660

`Δ[a(n-1)-(1-a(n-2))]` with `a(0)=0, a(1)=1`
-/

namespace A152163.P16528631581445210660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152163.P16528631581445210660

namespace A152163

/-- `Δ[a(n-1)-(1-a(n-2))]` -/
def P16528631581445210660.Spec : Prop :=
  ∀ n, P16528631581445210660.a n = A152163 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16528631581445210660.correct : P16528631581445210660.Spec := by
  sequence_tactic Tactics.keepers_merged [A152163] [A152163.P16528631581445210660.f1, A152163.P16528631581445210660.a, A152163.P15912959983015136417.a] []

end A152163

/-! ## A152163.P16766934237399070

`Δ[-A212804(n)]`
-/

namespace A152163.P16766934237399070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152163.P16766934237399070

namespace A152163

/-- `Δ[-A212804(n)]` -/
def P16766934237399070.Spec : Prop :=
  ∀ n, P16766934237399070.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16766934237399070.correct : P16766934237399070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P16766934237399070.f1, A152163.P16766934237399070.a, A152163.P15912959983015136417.a] [A212804, A212804.P11720252403142705008.a]

end A152163

/-! ## A152163.P361586639428339036

`3-Δ[A037141(n)]`
-/

namespace A152163.P361586639428339036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037141 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (f1 (n + 1) - f1 n)

end

end A152163.P361586639428339036

namespace A152163

/-- `3-Δ[A037141(n)]` -/
def P361586639428339036.Spec : Prop :=
  ∀ n, P361586639428339036.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P361586639428339036.correct : P361586639428339036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P361586639428339036.f1, A152163.P361586639428339036.a, A152163.P15912959983015136417.a] [A037141, A037141.P16849334896881435502.a]

end A152163

/-! ## A152163.P6729102629279625836

`-Δ[A000045(abs(1-n))]`
-/

namespace A152163.P6729102629279625836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A152163.P6729102629279625836

namespace A152163

/-- `-Δ[A000045(abs(1-n))]` -/
def P6729102629279625836.Spec : Prop :=
  ∀ n, P6729102629279625836.a n = A152163 n

end A152163

/-! ## A152163.P12777423077015728714

`A212804(n)-A000045(n)`
-/

namespace A152163.P12777423077015728714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n - A000045 n

end

end A152163.P12777423077015728714

namespace A152163

/-- `A212804(n)-A000045(n)` -/
def P12777423077015728714.Spec : Prop :=
  ∀ n, P12777423077015728714.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12777423077015728714.correct : P12777423077015728714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P12777423077015728714.a, A152163.P15912959983015136417.a] [A000045, A000045.P11838749114346432762.a, A212804, A212804.P11720252403142705008.a]

end A152163

/-! ## A152163.P10299383699826060448

`A212804(n)-A212804(n+1)`
-/

namespace A152163.P10299383699826060448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n - A212804 (n + 1)

end

end A152163.P10299383699826060448

namespace A152163

/-- `A212804(n)-A212804(n+1)` -/
def P10299383699826060448.Spec : Prop :=
  ∀ n, P10299383699826060448.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10299383699826060448.correct : P10299383699826060448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P10299383699826060448.a, A152163.P15912959983015136417.a] [A212804, A212804.P11720252403142705008.a]

end A152163

/-! ## A152163.P7384188081441019986

`A000045(abs(1-n))-A000045(n)`
-/

namespace A152163.P7384188081441019986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |1 - (n : ℤ)|.toNat - A000045 n

end

end A152163.P7384188081441019986

namespace A152163

/-- `A000045(abs(1-n))-A000045(n)` -/
def P7384188081441019986.Spec : Prop :=
  ∀ n, P7384188081441019986.a n = A152163 n

end A152163

/-! ## A152163.P8921230554272705721

`A008346(n)-A181716(n)`
-/

namespace A152163.P8921230554272705721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008346 n - A181716 n

end

end A152163.P8921230554272705721

namespace A152163

/-- `A008346(n)-A181716(n)` -/
def P8921230554272705721.Spec : Prop :=
  ∀ n, P8921230554272705721.a n = A152163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8921230554272705721.correct : P8921230554272705721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152163] [A152163.P8921230554272705721.a, A152163.P15912959983015136417.a] [A008346, A008346.P8004040718753913505.a, A181716, A181716.P17974223439602299086.a, A000045, A000045.P11838749114346432762.a]

end A152163

/-!
# A152166: a(2*n) = 2^n; a(2*n+1) = -(2^(n+1)).

The programs for A152166, the canonical program `A152166.P11103362206813854241` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152166 has offset 0).

The definition of A152166 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152166.P10732058991782704326

`ogf((1-2x)/(1-2x^2))`
-/

namespace A152166.P10732058991782704326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 0, -2] n

end

end A152166.P10732058991782704326

namespace A152166

/-- `ogf((1-2x)/(1-2x^2))` -/
def P10732058991782704326.Spec : Prop :=
  ∀ n, P10732058991782704326.a n = A152166 n

/-- Found by the tactic `generating_function`. -/
theorem P10732058991782704326.correct : P10732058991782704326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152166, Nat.add_sub_cancel, A152166.P10732058991782704326.a, A152166.P11103362206813854241.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152166

/-! ## A152166.P11103362206813854241

`2*a(n-2)` with `a(0)=1, a(1)=-2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152166

/-- `2*a(n-2)` -/
def P11103362206813854241.Spec : Prop :=
  ∀ n, P11103362206813854241.a n = A152166 n

theorem P11103362206813854241.correct : P11103362206813854241.Spec := by
  intro n
  simp only [A152166]

end A152166

/-! ## A152166.P468951290027013158

`∑{#}[n, A147703(C(n+1, 2)+#)*(-3)^#]`
-/

namespace A152166.P468951290027013158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A147703 (Nat.choose (n + 1) 2 + k) * (-3) ^ k

end

end A152166.P468951290027013158

namespace A152166

/-- `∑{#}[n, A147703(C(n+1, 2)+#)*(-3)^#]` -/
def P468951290027013158.Spec : Prop :=
  ∀ n, P468951290027013158.a n = A152166 n

end A152166

/-! ## A152166.P13712854581497319847

`-∏[gcd(2, n)-3]`
-/

namespace A152166.P13712854581497319847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P13712854581497319847

namespace A152166

/-- `-∏[gcd(2, n)-3]` -/
def P13712854581497319847.Spec : Prop :=
  ∀ n, P13712854581497319847.a n = A152166 n

end A152166

/-! ## A152166.P4333181962235837335

`Δ[ogf(1/(-1+2x^2))]`
-/

namespace A152166.P4333181962235837335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1] [1, 0, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152166.P4333181962235837335

namespace A152166

/-- `Δ[ogf(1/(-1+2x^2))]` -/
def P4333181962235837335.Spec : Prop :=
  ∀ n, P4333181962235837335.a n = A152166 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4333181962235837335.correct : P4333181962235837335.Spec := by
  sequence_tactic Tactics.keepers_merged [A152166] [A152166.P4333181962235837335.f1, A152166.P4333181962235837335.a, A152166.P11103362206813854241.a] []

end A152166

/-! ## A152166.P7689193404239508421

`-∏[-(1+n%2)]`
-/

namespace A152166.P7689193404239508421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((1 + n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P7689193404239508421

namespace A152166

/-- `-∏[-(1+n%2)]` -/
def P7689193404239508421.Spec : Prop :=
  ∀ n, P7689193404239508421.a n = A152166 n

end A152166

/-! ## A152166.P5856178063630426146

`-∏[-(and(1, n)+1)]`
-/

namespace A152166.P5856178063630426146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.land 1 n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P5856178063630426146

namespace A152166

/-- `-∏[-(and(1, n)+1)]` -/
def P5856178063630426146.Spec : Prop :=
  ∀ n, P5856178063630426146.a n = A152166 n

end A152166

/-! ## A152166.P1158353492922574456

`-∏[or(n+1, -2)]`
-/

namespace A152166.P1158353492922574456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P1158353492922574456

namespace A152166

/-- `-∏[or(n+1, -2)]` -/
def P1158353492922574456.Spec : Prop :=
  ∀ n, P1158353492922574456.a n = A152166 n

end A152166

/-! ## A152166.P16072990584920694506

`-∏[2/or(n, -2)]`
-/

namespace A152166.P16072990584920694506
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (Int.lor (n : ℤ) (-2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P16072990584920694506

namespace A152166

/-- `-∏[2/or(n, -2)]` -/
def P16072990584920694506.Spec : Prop :=
  ∀ n, P16072990584920694506.a n = (A152166 n : ℚ)

end A152166

/-! ## A152166.P15783824614151191176

`-∏[-2^and(1, n)]`
-/

namespace A152166.P15783824614151191176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 ^ Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P15783824614151191176

namespace A152166

/-- `-∏[-2^and(1, n)]` -/
def P15783824614151191176.Spec : Prop :=
  ∀ n, P15783824614151191176.a n = A152166 n

end A152166

/-! ## A152166.P15413890056816105356

`-∏[char[2*n]-2]`
-/

namespace A152166.P15413890056816105356
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152166.P15413890056816105356

namespace A152166

/-- `-∏[char[2*n]-2]` -/
def P15413890056816105356.Spec : Prop :=
  ∀ n, P15413890056816105356.a n = A152166 n

end A152166

/-! ## A152166.P17381592065670187196

`∏[abs(a(n-1))-3]` with `a(0)=1`
-/

namespace A152166.P17381592065670187196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  |f1 (n - 1)| - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152166.P17381592065670187196

namespace A152166

/-- `∏[abs(a(n-1))-3]` -/
def P17381592065670187196.Spec : Prop :=
  ∀ n, P17381592065670187196.a n = A152166 n

end A152166

/-! ## A152166.P13843117028882473681

`∏[xor(-2, (n-1)%2)]`
-/

namespace A152166.P13843117028882473681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-2) (Int.tmod ((n : ℤ) - 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152166.P13843117028882473681

namespace A152166

/-- `∏[xor(-2, (n-1)%2)]` -/
def P13843117028882473681.Spec : Prop :=
  ∀ n, P13843117028882473681.a n = A152166 n

end A152166

/-! ## A152166.P15995960454196597254

`∏[dr(a(n-1))-3]` with `a(0)=1`
-/

namespace A152166.P15995960454196597254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (SequenceMachineLib.digitalRoot (f1 (n - 1)) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152166.P15995960454196597254

namespace A152166

/-- `∏[dr(a(n-1))-3]` -/
def P15995960454196597254.Spec : Prop :=
  ∀ n, P15995960454196597254.a n = A152166 n

end A152166

/-! ## A152166.P3751663429146538795

`∏[3%a(n-1)-2]` with `a(0)=1`
-/

namespace A152166.P3751663429146538795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.tmod 3 (f1 (n - 1)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152166.P3751663429146538795

namespace A152166

/-- `∏[3%a(n-1)-2]` -/
def P3751663429146538795.Spec : Prop :=
  ∀ n, P3751663429146538795.a n = A152166 n

end A152166

/-! ## A152166.P6584483233978762083

`a(n-2)+a(n-2)` with `a(0)=1, a(1)=-2`
-/

namespace A152166.P6584483233978762083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  a (n - 2) + a (n - 2)

end

end A152166.P6584483233978762083

namespace A152166

/-- `a(n-2)+a(n-2)` -/
def P6584483233978762083.Spec : Prop :=
  ∀ n, P6584483233978762083.a n = A152166 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6584483233978762083.correct : P6584483233978762083.Spec := by
  intro n
  simp only [A152166, Nat.add_sub_cancel, A152166.P6584483233978762083.a, A152166.P11103362206813854241.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152166

/-! ## A152166.P8064443347775243761

`Δ[a(n-2)-(1-a(n-2))]` with `a(0)=0, a(1)=1`
-/

namespace A152166.P8064443347775243761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152166.P8064443347775243761

namespace A152166

/-- `Δ[a(n-2)-(1-a(n-2))]` -/
def P8064443347775243761.Spec : Prop :=
  ∀ n, P8064443347775243761.a n = A152166 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8064443347775243761.correct : P8064443347775243761.Spec := by
  sequence_tactic Tactics.keepers_merged [A152166] [A152166.P8064443347775243761.f1, A152166.P8064443347775243761.a, A152166.P11103362206813854241.a] []

end A152166

/-! ## A152166.P9559691419360654677

`a(n-1)/(floor((n-1)/2)-n/2)` with `a(0)=1`
-/

namespace A152166.P9559691419360654677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((⌊((n : ℤ) - 1 : ℚ) / 2⌋ : ℚ) - (n : ℚ) / 2)

end

end A152166.P9559691419360654677

namespace A152166

/-- `a(n-1)/(floor((n-1)/2)-n/2)` -/
def P9559691419360654677.Spec : Prop :=
  ∀ n, P9559691419360654677.a n = (A152166 n : ℚ)

end A152166

/-! ## A152166.P5923785703921564829

`1-floor(1-a(n-2)-a(n-2))` with `a(0)=1, a(1)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A152166.P5923785703921564829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  1 - (1 - a (n - 2) - a (n - 2))

end

end A152166.P5923785703921564829

namespace A152166

/-- `1-floor(1-a(n-2)-a(n-2))` -/
def P5923785703921564829.Spec : Prop :=
  ∀ n, P5923785703921564829.a n = A152166 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5923785703921564829.correct : P5923785703921564829.Spec := by
  intro n
  simp only [A152166, Nat.add_sub_cancel, A152166.P5923785703921564829.a, A152166.P11103362206813854241.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152166

/-! ## A152166.P1427670821200580545

`Δ[-A052552(n)]`
-/

namespace A152166.P1427670821200580545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A052552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152166.P1427670821200580545

namespace A152166

/-- `Δ[-A052552(n)]` -/
def P1427670821200580545.Spec : Prop :=
  ∀ n, P1427670821200580545.a n = A152166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1427670821200580545.correct : P1427670821200580545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152166] [A152166.P1427670821200580545.f1, A152166.P1427670821200580545.a, A152166.P11103362206813854241.a] [A052552, A052552.P5617847279663752581.a]

end A152166

/-!
# A152167: a(n)=-a(n-1)+3*a(n-2), n>1 ; a(0)=1, a(1)=-3 .

The programs for A152167, the canonical program `A152167.P14971680503400531231` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152167 has offset 0).

The definition of A152167 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-a(n-1)+3*a(n-2)` (program `A152167.P14971680503400531231`, by `A152167.P14971680503400531231.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152167.P2072914501088339096

`ogf((1-2x)/(1+x-3x^2))`
-/

namespace A152167.P2072914501088339096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 1, -3] n

end

end A152167.P2072914501088339096

namespace A152167

/-- `ogf((1-2x)/(1+x-3x^2))` -/
def P2072914501088339096.Spec : Prop :=
  ∀ n, P2072914501088339096.a n = A152167 n

/-- Found by the tactic `generating_function`. -/
theorem P2072914501088339096.correct : P2072914501088339096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152167, Nat.add_sub_cancel, A152167.P2072914501088339096.a, A152167.P14971680503400531231.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152167

/-! ## A152167.P14971680503400531231

`-a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=-3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152167

/-- `-a(n-1)+3*a(n-2)` -/
def P14971680503400531231.Spec : Prop :=
  ∀ n, P14971680503400531231.a n = A152167 n

theorem P14971680503400531231.correct : P14971680503400531231.Spec := by
  intro n
  simp only [A152167]

end A152167

/-! ## A152167.P2244906489104834007

`(-1)^n*A105476(n+1)`
-/

namespace A152167.P2244906489104834007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A105476 (n + 1)

end

end A152167.P2244906489104834007

namespace A152167

/-- `(-1)^n*A105476(n+1)` -/
def P2244906489104834007.Spec : Prop :=
  ∀ n, P2244906489104834007.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2244906489104834007.correct : P2244906489104834007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P2244906489104834007.a, A152167.P14971680503400531231.a] [A105476, A105476.P5613325516819084270.a]

end A152167

/-! ## A152167.P11952796477507611499

`3*a(n-2)-a(n-1)` with `a(0)=1, a(1)=-3`
-/

namespace A152167.P11952796477507611499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n a =>
  3 * a (n - 2) - a (n - 1)

end

end A152167.P11952796477507611499

namespace A152167

/-- `3*a(n-2)-a(n-1)` -/
def P11952796477507611499.Spec : Prop :=
  ∀ n, P11952796477507611499.a n = A152167 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11952796477507611499.correct : P11952796477507611499.Spec := by
  sequence_tactic Tactics.keepers_merged [A152167] [A152167.P11952796477507611499.a, A152167.P14971680503400531231.a] []

end A152167

/-! ## A152167.P6710981586123096502

`a(n-2)+a(n-2)+a(n-2)-a(n-1)` with `a(0)=1, a(1)=-3`
-/

namespace A152167.P6710981586123096502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) - a (n - 1)))

end

end A152167.P6710981586123096502

namespace A152167

/-- `a(n-2)+a(n-2)+a(n-2)-a(n-1)` -/
def P6710981586123096502.Spec : Prop :=
  ∀ n, P6710981586123096502.a n = A152167 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6710981586123096502.correct : P6710981586123096502.Spec := by
  sequence_tactic Tactics.keepers_merged [A152167] [A152167.P6710981586123096502.a, A152167.P14971680503400531231.a] []

end A152167

/-! ## A152167.P6476859055399247888

`a(n-2)-(a(n-1)-a(n-2)-a(n-2))` with `a(0)=1, a(1)=-3`
-/

namespace A152167.P6476859055399247888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n a =>
  a (n - 2) - (a (n - 1) - a (n - 2) - a (n - 2))

end

end A152167.P6476859055399247888

namespace A152167

/-- `a(n-2)-(a(n-1)-a(n-2)-a(n-2))` -/
def P6476859055399247888.Spec : Prop :=
  ∀ n, P6476859055399247888.a n = A152167 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6476859055399247888.correct : P6476859055399247888.Spec := by
  sequence_tactic Tactics.keepers_merged [A152167] [A152167.P6476859055399247888.a, A152167.P14971680503400531231.a] []

end A152167

/-! ## A152167.P2898834609592548479

`(-1)^n*Δ[A006138(n)]`
-/

namespace A152167.P2898834609592548479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (f1 (n + 1) - f1 n)

end

end A152167.P2898834609592548479

namespace A152167

/-- `(-1)^n*Δ[A006138(n)]` -/
def P2898834609592548479.Spec : Prop :=
  ∀ n, P2898834609592548479.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2898834609592548479.correct : P2898834609592548479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P2898834609592548479.f1, A152167.P2898834609592548479.a, A152167.P14971680503400531231.a] [A006138, A006138.P15860689588633707279.a]

end A152167

/-! ## A152167.P913546118713221941

`Δ[(3-2*gcd(2, n))*A052533(n)]`
-/

namespace A152167.P913546118713221941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (2 * Nat.gcd 2 n : ℤ)) * A052533 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152167.P913546118713221941

namespace A152167

/-- `Δ[(3-2*gcd(2, n))*A052533(n)]` -/
def P913546118713221941.Spec : Prop :=
  ∀ n, P913546118713221941.a n = A152167 n

end A152167

/-! ## A152167.P15472574743462924533

`Δ[A182228(n)]-A182228(n)`
-/

namespace A152167.P15472574743462924533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182228 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A182228 n

end

end A152167.P15472574743462924533

namespace A152167

/-- `Δ[A182228(n)]-A182228(n)` -/
def P15472574743462924533.Spec : Prop :=
  ∀ n, P15472574743462924533.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15472574743462924533.correct : P15472574743462924533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P15472574743462924533.f1, A152167.P15472574743462924533.a, A152167.P14971680503400531231.a] [A182228, A182228.P11946368153864818958.a]

end A152167

/-! ## A152167.P6313239778000278371

`Δ[A006138(n)]*A033999(n)`
-/

namespace A152167.P6313239778000278371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A033999 n

end

end A152167.P6313239778000278371

namespace A152167

/-- `Δ[A006138(n)]*A033999(n)` -/
def P6313239778000278371.Spec : Prop :=
  ∀ n, P6313239778000278371.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6313239778000278371.correct : P6313239778000278371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P6313239778000278371.f1, A152167.P6313239778000278371.a, A152167.P14971680503400531231.a] [A006138, A006138.P15860689588633707279.a, A033999, A033999.P17703899380244199787.a]

end A152167

/-! ## A152167.P10804387280727553790

`Δ[A006138(n)]*A009001(2*n)`
-/

namespace A152167.P10804387280727553790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A009001 (2 * n)

end

end A152167.P10804387280727553790

namespace A152167

/-- `Δ[A006138(n)]*A009001(2*n)` -/
def P10804387280727553790.Spec : Prop :=
  ∀ n, P10804387280727553790.a n = A152167 n

end A152167

/-! ## A152167.P6699106390270425732

`A182228(n)-A182228(n+2)`
-/

namespace A152167.P6699106390270425732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182228 n - A182228 (n + 2)

end

end A152167.P6699106390270425732

namespace A152167

/-- `A182228(n)-A182228(n+2)` -/
def P6699106390270425732.Spec : Prop :=
  ∀ n, P6699106390270425732.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6699106390270425732.correct : P6699106390270425732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P6699106390270425732.a, A152167.P14971680503400531231.a] [A182228, A182228.P11946368153864818958.a]

end A152167

/-! ## A152167.P4972932501331778985

`A182228(n)+A140167(n+2)`
-/

namespace A152167.P4972932501331778985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182228 n + A140167 (n + 2)

end

end A152167.P4972932501331778985

namespace A152167

/-- `A182228(n)+A140167(n+2)` -/
def P4972932501331778985.Spec : Prop :=
  ∀ n, P4972932501331778985.a n = A152167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4972932501331778985.correct : P4972932501331778985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152167] [A152167.P4972932501331778985.a, A152167.P14971680503400531231.a] [A140167, A140167.P5487309893553693771.a, A182228, A182228.P11946368153864818958.a]

end A152167

/-! ## A152167.P15681747303168888928

`Δ[A006138(n)]/A033999(n²)`
-/

namespace A152167.P15681747303168888928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A033999 (n ^ 2) : ℚ)

end

end A152167.P15681747303168888928

namespace A152167

/-- `Δ[A006138(n)]/A033999(n²)` -/
def P15681747303168888928.Spec : Prop :=
  ∀ n, P15681747303168888928.a n = (A152167 n : ℚ)

end A152167

/-!
# A152168: Number of binary digits in (n!)!.

The programs for A152168, there is no canonical definition to state claims against.
-/

/-! ## A152168.P14759898840148835020

`A072831(n!)`
-/

namespace A152168.P14759898840148835020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072831 (Nat.factorial n)

end

end A152168.P14759898840148835020

/-! ## A152168.P9283677383743107471

`A067850(n!)+1`
-/

namespace A152168.P9283677383743107471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067850 (Nat.factorial n) + 1

end

end A152168.P9283677383743107471

/-! ## A152168.P9893949207148299266

`A258782(n!)+1`
-/

namespace A152168.P9893949207148299266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258782 (Nat.factorial n) + 1

end

end A152168.P9893949207148299266

/-!
# A152169: Number of positions that are exactly n moves from the starting position in the 2 X 2 X 2 Rubik cube puzzle using only one-way quarter moves.

The programs for A152169, there is no canonical definition to state claims against.
-/

/-! ## A152169.P5268785872095952799

`∑[∑[A000006(A004148(2*n+1))]]`
-/

namespace A152169.P5268785872095952799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A004148 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152169.P5268785872095952799

/-! ## A152169.P13747633181153300987

`A278496(A361844(n))+A000081(n)`
-/

namespace A152169.P13747633181153300987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278496 (A361844 n).toNat + A000081 n

end

end A152169.P13747633181153300987

/-!
# A152170: a(n) is the total size of all the image sets of all functions from [n] to [n]. I.e., a(n) is the sum of the cardinalities of every image set of every function whose domain and co-domain is {1,2,...,n}.

The programs for A152170, the canonical program `A152170.P555791724256594392` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152170 has offset 0).

The definition of A152170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152170.P555791724256594392

`n*(n^n-(n-1)^n)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152170

/-- `n*(n^n-(n-1)^n)` -/
def P555791724256594392.Spec : Prop :=
  ∀ n, P555791724256594392.a n = A152170 n

theorem P555791724256594392.correct : P555791724256594392.Spec := by
  intro n
  simp only [A152170]

end A152170

/-! ## A152170.P4659003777482786468

`∑{#}[n-1, A090657(C(n+1, 2)+#+1)*(#+1)]`
-/

namespace A152170.P4659003777482786468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A090657 (Nat.choose (n + 1) 2 + (k + 1)) * (k + 1 : ℤ)

end

end A152170.P4659003777482786468

namespace A152170

/-- `∑{#}[n-1, A090657(C(n+1, 2)+#+1)*(#+1)]` -/
def P4659003777482786468.Spec : Prop :=
  ∀ n, P4659003777482786468.a n = A152170 n

end A152170

/-! ## A152170.P10786569549308580273

`record[row(n)*A246049(n)]`
-/

namespace A152170.P10786569549308580273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) * A246049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152170.P10786569549308580273

namespace A152170

/-- `record[row(n)*A246049(n)]` -/
def P10786569549308580273.Spec : Prop :=
  ∀ n, P10786569549308580273.a n = A152170 n

end A152170

/-! ## A152170.P5892565072430961303

`lcm(n, record[A246049(n+1)])`
-/

namespace A152170.P5892565072430961303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246049 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A152170.P5892565072430961303

namespace A152170

/-- `lcm(n, record[A246049(n+1)])` -/
def P5892565072430961303.Spec : Prop :=
  ∀ n, (P5892565072430961303.a n : ℤ) = A152170 n

end A152170

/-! ## A152170.P3560388194184966061

`A085283(n)-(n-1)^n`
-/

namespace A152170.P3560388194184966061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085283 n - ((n : ℤ) - 1) ^ n

end

end A152170.P3560388194184966061

namespace A152170

/-- `A085283(n)-(n-1)^n` -/
def P3560388194184966061.Spec : Prop :=
  ∀ n, P3560388194184966061.a n = A152170 n

/-- Found by the tactic `unfold_references`. -/
theorem P3560388194184966061.correct : P3560388194184966061.Spec := by
  intro n
  simp only [A152170, Nat.add_sub_cancel, A152170.P3560388194184966061.a, A152170.P555791724256594392.a, A085283, A085283.P5394755465249716377.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152170

/-! ## A152170.P10182618010848354352

`lcm(n, A045531(A028310(n)))`
-/

namespace A152170.P10182618010848354352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A045531 (A028310 n).toNat)

end

end A152170.P10182618010848354352

namespace A152170

/-- `lcm(n, A045531(A028310(n)))` -/
def P10182618010848354352.Spec : Prop :=
  ∀ n, (P10182618010848354352.a n : ℤ) = A152170 n

end A152170

/-! ## A152170.P18366173780590508161

`record[A003056(n)*A246049(n)]`
-/

namespace A152170.P18366173780590508161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n * A246049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152170.P18366173780590508161

namespace A152170

/-- `record[A003056(n)*A246049(n)]` -/
def P18366173780590508161.Spec : Prop :=
  ∀ n, P18366173780590508161.a n = A152170 n

end A152170

/-! ## A152170.P10744502746047721994

`A007778(n)-n*A065440(n)`
-/

namespace A152170.P10744502746047721994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007778 n - (n : ℤ) * A065440 n

end

end A152170.P10744502746047721994

namespace A152170

/-- `A007778(n)-n*A065440(n)` -/
def P10744502746047721994.Spec : Prop :=
  ∀ n, P10744502746047721994.a n = A152170 n

/-- Found by the tactic `unfold_references`. -/
theorem P10744502746047721994.correct : P10744502746047721994.Spec := by
  intro n
  simp only [A152170, Nat.add_sub_cancel, A152170.P10744502746047721994.a, A152170.P555791724256594392.a, A007778, A007778.P16810824566142427032.a, A065440, A065440.P10983116689325036244.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152170

/-!
# A152171: G.f. := (1-sqrt(1-4*x+4*x^2-4*x^3))/(2(1-x+x^2)x).

The programs for A152171, there is no canonical definition to state claims against.
-/

/-! ## A152171.P4995596339178385323

`A024417(A135310(n)-A334484(n))`
-/

namespace A152171.P4995596339178385323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A135310 n - A334484 n).toNat

end

end A152171.P4995596339178385323

/-! ## A152171.P10984531521043920556

`A325353(A025065(2*n+1)-A260124(n))`
-/

namespace A152171.P10984531521043920556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325353 (A025065 (2 * n + 1) - A260124 n).toNat

end

end A152171.P10984531521043920556

/-! ## A152171.P2496282429937799577

`A351290(A306721(n+2))+A000931(3*n)`
-/

namespace A152171.P2496282429937799577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351290 (A306721 (n + 2)).toNat + A000931 (3 * n)

end

end A152171.P2496282429937799577

/-!
# A152172: a(n) is the number of Dyck paths of semilength n without height of peaks 0 (mod 3) and height of valleys 1 (mod 3).

The programs for A152172, there is no canonical definition to state claims against.
-/

/-! ## A152172.P17065575974934915141

`A086625(abs(ceil(n*sin(11))))`
-/

namespace A152172.P17065575974934915141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086625 |⌈(n : ℝ) * Real.sin (11 : ℝ)⌉|.toNat

end

end A152172.P17065575974934915141

/-! ## A152172.P7244314083854083326

`abs(∑[A025243(n+1)]-2)`
-/

namespace A152172.P7244314083854083326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025243 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 2|

end

end A152172.P7244314083854083326

/-! ## A152172.P11357983613513850930

`∑[A025243(n+1)%A025238(n+1)]`
-/

namespace A152172.P11357983613513850930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025243 (n + 1)) (A025238 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152172.P11357983613513850930

/-! ## A152172.P6906664238549805553

`A377442(∑[n+3])`
-/

namespace A152172.P6906664238549805553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377442 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152172.P6906664238549805553

/-! ## A152172.P11516196206365074247

`A261104(A148927(n))`
-/

namespace A152172.P11516196206365074247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A148927 n).toNat

end

end A152172.P11516196206365074247

/-!
# A152173: a(n) is the number of Dyck paths of length n without height of peaks 1 (mod 3) and height of valleys 2 (mod 3).

The programs for A152173, there is no canonical definition to state claims against.
-/

/-! ## A152173.P6536760088415103264

`A127389(1+n)`
-/

namespace A152173.P6536760088415103264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127389 (1 + n)

end

end A152173.P6536760088415103264

/-! ## A152173.P8144380534298746817

`A025243(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A152173.P8144380534298746817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025243 (n + 2) - a (n - 1)

end

end A152173.P8144380534298746817

/-! ## A152173.P12336324318750226134

`A263316(1+n)+A263316(n)`
-/

namespace A152173.P12336324318750226134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263316 (1 + n) + A263316 n

end

end A152173.P12336324318750226134

/-! ## A152173.P4505704014613084033

`A273349(∑[n-1]+3)-a(n-1)` with `a(0)=1`
-/

namespace A152173.P4505704014613084033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273349 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat - a (n - 1)

end

end A152173.P4505704014613084033

/-! ## A152173.P4125825708592242101

`abs(a(n-1)-A273349(3-∑[1-n]))` with `a(0)=1`
-/

namespace A152173.P4125825708592242101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |a (n - 1) - A273349 (3 - ∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A152173.P4125825708592242101

/-!
# A152174: a(n) = -2*a(n-1)+4*a(n-2), n>1 ; a(0) = 1, a(1) = -4.

The programs for A152174, the canonical program `A152174.P5260135789818931454` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152174 has offset 0).

The definition of A152174 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-2*a(n-1)+4*a(n-2)` (program `A152174.P5260135789818931454`, by `A152174.P5260135789818931454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152174.P13126057363335128396

`ogf((1-2x)/(1+2x-4x^2))`
-/

namespace A152174.P13126057363335128396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 2, -4] n

end

end A152174.P13126057363335128396

namespace A152174

/-- `ogf((1-2x)/(1+2x-4x^2))` -/
def P13126057363335128396.Spec : Prop :=
  ∀ n, P13126057363335128396.a n = A152174 n

/-- Found by the tactic `generating_function`. -/
theorem P13126057363335128396.correct : P13126057363335128396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152174, Nat.add_sub_cancel, A152174.P13126057363335128396.a, A152174.P5260135789818931454.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152174

/-! ## A152174.P5260135789818931454

`-2*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=-4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152174

/-- `-2*a(n-1)+4*a(n-2)` -/
def P5260135789818931454.Spec : Prop :=
  ∀ n, P5260135789818931454.a n = A152174 n

theorem P5260135789818931454.correct : P5260135789818931454.Spec := by
  intro n
  simp only [A152174]

end A152174

/-! ## A152174.P7593574203410622721

`(-1)^n*A087206(n)`
-/

namespace A152174.P7593574203410622721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A087206 n

end

end A152174.P7593574203410622721

namespace A152174

/-- `(-1)^n*A087206(n)` -/
def P7593574203410622721.Spec : Prop :=
  ∀ n, P7593574203410622721.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7593574203410622721.correct : P7593574203410622721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P7593574203410622721.a, A152174.P5260135789818931454.a] [A087206, A087206.P3833868936067658996.a]

end A152174

/-! ## A152174.P11774463463979127669

`∑{#}[n, A147703(C(n+1, 2)+#)*(-5)^#]`
-/

namespace A152174.P11774463463979127669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A147703 (Nat.choose (n + 1) 2 + k) * (-5) ^ k

end

end A152174.P11774463463979127669

namespace A152174

/-- `∑{#}[n, A147703(C(n+1, 2)+#)*(-5)^#]` -/
def P11774463463979127669.Spec : Prop :=
  ∀ n, P11774463463979127669.a n = A152174 n

end A152174

/-! ## A152174.P5038734547453511522

`2*(2*a(n-2)-a(n-1))` with `a(0)=1, a(1)=-4`
-/

namespace A152174.P5038734547453511522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -4] fun n a =>
  2 * (2 * a (n - 2) - a (n - 1))

end

end A152174.P5038734547453511522

namespace A152174

/-- `2*(2*a(n-2)-a(n-1))` -/
def P5038734547453511522.Spec : Prop :=
  ∀ n, P5038734547453511522.a n = A152174 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5038734547453511522.correct : P5038734547453511522.Spec := by
  sequence_tactic Tactics.keepers_merged [A152174] [A152174.P5038734547453511522.a, A152174.P5260135789818931454.a] []

end A152174

/-! ## A152174.P577837359912675869

`Δ[-A086344(n)]`
-/

namespace A152174.P577837359912675869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A086344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152174.P577837359912675869

namespace A152174

/-- `Δ[-A086344(n)]` -/
def P577837359912675869.Spec : Prop :=
  ∀ n, P577837359912675869.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P577837359912675869.correct : P577837359912675869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P577837359912675869.f1, A152174.P577837359912675869.a, A152174.P5260135789818931454.a] [A086344, A086344.P680796685895574886.a]

end A152174

/-! ## A152174.P8451155297314982982

`(-2)^n*A000045(n+2)`
-/

namespace A152174.P8451155297314982982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * A000045 (n + 2)

end

end A152174.P8451155297314982982

namespace A152174

/-- `(-2)^n*A000045(n+2)` -/
def P8451155297314982982.Spec : Prop :=
  ∀ n, P8451155297314982982.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8451155297314982982.correct : P8451155297314982982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P8451155297314982982.a, A152174.P5260135789818931454.a] [A000045, A000045.P11838749114346432762.a]

end A152174

/-! ## A152174.P13673249777306718562

`(-2)^n*record[Δ[A000045(n)]]`
-/

namespace A152174.P13673249777306718562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152174.P13673249777306718562

namespace A152174

/-- `(-2)^n*record[Δ[A000045(n)]]` -/
def P13673249777306718562.Spec : Prop :=
  ∀ n, P13673249777306718562.a n = A152174 n

end A152174

/-! ## A152174.P9883213415378884126

`(-2)^n*record[A000045(abs(1-n))]`
-/

namespace A152174.P9883213415378884126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152174.P9883213415378884126

namespace A152174

/-- `(-2)^n*record[A000045(abs(1-n))]` -/
def P9883213415378884126.Spec : Prop :=
  ∀ n, P9883213415378884126.a n = A152174 n

end A152174

/-! ## A152174.P11303235320169111138

`A086344(n)-A086344(n+1)`
-/

namespace A152174.P11303235320169111138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086344 n - A086344 (n + 1)

end

end A152174.P11303235320169111138

namespace A152174

/-- `A086344(n)-A086344(n+1)` -/
def P11303235320169111138.Spec : Prop :=
  ∀ n, P11303235320169111138.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11303235320169111138.correct : P11303235320169111138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P11303235320169111138.a, A152174.P5260135789818931454.a] [A086344, A086344.P680796685895574886.a]

end A152174

/-! ## A152174.P18279314580493751748

`A000045(n+2)*A122803(n)`
-/

namespace A152174.P18279314580493751748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A122803 n

end

end A152174.P18279314580493751748

namespace A152174

/-- `A000045(n+2)*A122803(n)` -/
def P18279314580493751748.Spec : Prop :=
  ∀ n, P18279314580493751748.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18279314580493751748.correct : P18279314580493751748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P18279314580493751748.a, A152174.P5260135789818931454.a] [A000045, A000045.P11838749114346432762.a, A122803, A122803.P220057073400853330.a]

end A152174

/-! ## A152174.P10025449226958931475

`Δ[A119282(n+1)]*A000079(n)`
-/

namespace A152174.P10025449226958931475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000079 n

end

end A152174.P10025449226958931475

namespace A152174

/-- `Δ[A119282(n+1)]*A000079(n)` -/
def P10025449226958931475.Spec : Prop :=
  ∀ n, P10025449226958931475.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10025449226958931475.correct : P10025449226958931475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P10025449226958931475.f1, A152174.P10025449226958931475.a, A152174.P5260135789818931454.a] [A000079, A000079.P10855139691139572931.a, A119282, A119282.P657726413145377931.a]

end A152174

/-! ## A152174.P14340302475556496477

`A000045(n+2)*A117575(2*n+1)`
-/

namespace A152174.P14340302475556496477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A117575 (2 * n + 1)

end

end A152174.P14340302475556496477

namespace A152174

/-- `A000045(n+2)*A117575(2*n+1)` -/
def P14340302475556496477.Spec : Prop :=
  ∀ n, P14340302475556496477.a n = A152174 n

end A152174

/-! ## A152174.P6400281624136951932

`A009116(2*n+1)*A333378(n+2)`
-/

namespace A152174.P6400281624136951932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 (2 * n + 1) * A333378 (n + 2)

end

end A152174.P6400281624136951932

namespace A152174

/-- `A009116(2*n+1)*A333378(n+2)` -/
def P6400281624136951932.Spec : Prop :=
  ∀ n, P6400281624136951932.a n = A152174 n

end A152174

/-! ## A152174.P9606355505705550513

`A101501(n+1)-A101502(n+1)`
-/

namespace A152174.P9606355505705550513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101501 (n + 1) - A101502 (n + 1)

end

end A152174.P9606355505705550513

namespace A152174

/-- `A101501(n+1)-A101502(n+1)` -/
def P9606355505705550513.Spec : Prop :=
  ∀ n, P9606355505705550513.a n = A152174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9606355505705550513.correct : P9606355505705550513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152174] [A152174.P9606355505705550513.a, A152174.P5260135789818931454.a] [A101501, A101501.P4796860947762391432.a, A101502, A101502.P8897392815076853214.a]

end A152174

/-! ## A152174.P14799991046860039726

`∑{#}[n, C(n, #)*A099843(#)]`
-/

namespace A152174.P14799991046860039726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A099843 k

end

end A152174.P14799991046860039726

namespace A152174

/-- `∑{#}[n, C(n, #)*A099843(#)]` -/
def P14799991046860039726.Spec : Prop :=
  ∀ n, P14799991046860039726.a n = A152174 n

end A152174

/-!
# A152175: Triangle read by rows: T(n,k) is the number of k-block partitions of an n-set up to rotations.

The programs for A152175, there is no canonical definition to state claims against.
-/

/-! ## A152175.P5862139076858130160

`2*A152176(n+1)-A304972(n+1)`
-/

namespace A152175.P5862139076858130160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A152176 (n + 1) - A304972 (n + 1)

end

end A152175.P5862139076858130160

/-! ## A152175.P13917300737033197050

`A054722(∑[char[∑[n]]]²-n)`
-/

namespace A152175.P13917300737033197050
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054722 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A152175.P13917300737033197050

/-! ## A152175.P5221489073089237544

`A320647(1+n)+A152176(n+1)`
-/

namespace A152175.P5221489073089237544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320647 (1 + n) + A152176 (n + 1)

end

end A152175.P5221489073089237544

/-! ## A152175.P7222867133766204867

`A304972(n+1)+2*A320647(n+1)`
-/

namespace A152175.P7222867133766204867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304972 (n + 1) + 2 * A320647 (n + 1)

end

end A152175.P7222867133766204867

/-! ## A152175.P18210549241685355169

`A152176(n+1)+(A152176(n+1)+A008277(n+1))%A284949(n+1)`
-/

namespace A152175.P18210549241685355169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152176 (n + 1) + Int.tmod (A152176 (n + 1) + A008277 (n + 1)) (A284949 (n + 1))

end

end A152175.P18210549241685355169

/-! ## A152175.P6013053932757510309

`A004277(A152176(n+1))-A304972(n+1)`
-/

namespace A152175.P6013053932757510309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A152176 (n + 1)).toNat - A304972 (n + 1)

end

end A152175.P6013053932757510309

/-!
# A152176: Triangle read by rows: T(n,k) is the number of k-block partitions of an n-set up to rotations and reflections.

The programs for A152176, there is no canonical definition to state claims against.
-/

/-! ## A152176.P9069839741476243132

`(A304972(n+1)+A152175(n+1))/2`
-/

namespace A152176.P9069839741476243132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304972 (n + 1) + A152175 (n + 1) : ℚ) / 2

end

end A152176.P9069839741476243132

/-! ## A152176.P6220857138217927379

`A320647(n+1)+A304972(n+1)`
-/

namespace A152176.P6220857138217927379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320647 (n + 1) + A304972 (n + 1)

end

end A152176.P6220857138217927379

/-! ## A152176.P11648638439506643445

`A152175(1+n)-A320647(n+1)`
-/

namespace A152176.P11648638439506643445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152175 (1 + n) - A320647 (n + 1)

end

end A152176.P11648638439506643445

/-! ## A152176.P8336835282184629170

`A284949(n+1)+A320647(n+1)-A320525(n+1)`
-/

namespace A152176.P8336835282184629170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284949 (n + 1) + (A320647 (n + 1) - A320525 (n + 1))

end

end A152176.P8336835282184629170

/-! ## A152176.P10821654026328436026

`A320647(n+1)+2*A284949(n+1)-A008277(n+1)`
-/

namespace A152176.P10821654026328436026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320647 (n + 1) + (2 * A284949 (n + 1) - A008277 (n + 1))

end

end A152176.P10821654026328436026

/-! ## A152176.P14503036962412677079

`A014682(A304972(n+1)+A152175(n+1))`
-/

namespace A152176.P14503036962412677079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A304972 (n + 1) + A152175 (n + 1)).toNat

end

end A152176.P14503036962412677079

/-! ## A152176.P3490200316657542955

`A004525(A304972(n+1)+A152175(n+1))`
-/

namespace A152176.P3490200316657542955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A304972 (n + 1) + A152175 (n + 1)).toNat

end

end A152176.P3490200316657542955

/-! ## A152176.P17462428804888380778

`A025480(A304972(n+1)+A152175(n+1))`
-/

namespace A152176.P17462428804888380778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A304972 (n + 1) + A152175 (n + 1)).toNat

end

end A152176.P17462428804888380778

/-! ## A152176.P8357184800260137710

`A026741(A304972(n+1)+A152175(n+1))`
-/

namespace A152176.P8357184800260137710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A304972 (n + 1) + A152175 (n + 1)).toNat

end

end A152176.P8357184800260137710

/-! ## A152176.P6555628252063076798

`A029578(A304972(n+1)+A152175(n+1))`
-/

namespace A152176.P6555628252063076798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A304972 (n + 1) + A152175 (n + 1)).toNat

end

end A152176.P6555628252063076798

/-!
# A152178: Smallest prime factor of G-n, where G is any sufficiently large power tower of 3, e.g., Graham's number.

The programs for A152178, there is no canonical definition to state claims against.
-/

/-! ## A152178.P5445438129081904153

`A001721(a(n-1))` with `a(0)=3, a(1)=2, a(2)=5, a(3)=2`
-/

namespace A152178.P5445438129081904153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 2, 5, 2] fun n a =>
  A001721 (a (n - 1)).toNat

end

end A152178.P5445438129081904153

/-!
# A152179: Period 9: repeat [8, 2, 7, 5, 5, 7, 2, 8, 7].

The programs for A152179, the canonical program `A152179.P6529025807571915881` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152179 has offset 0).

The definition of A152179 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A152179.anchor (n : ℕ) : A152179 n = (([8, 2, 7, 5, 5, 7, 2, 8, 7].getD (n % 9) 0 : ℕ) : ℤ)` in `Proof.A152.A152179`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152179.P6529025807571915881

`a(n-9)` with `a(0)=8, a(1)=2, a(2)=7, a(3)=5, a(4)=5, a(5)=7, a(6)=2, a(7)=8, a(8)=7`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152179

/-- `a(n-9)` -/
def P6529025807571915881.Spec : Prop :=
  ∀ n, (P6529025807571915881.a n : ℤ) = A152179 n

theorem P6529025807571915881.correct : P6529025807571915881.Spec := by
  intro n
  simp only [A152179]

end A152179

/-!
# A152181: Primes p such that q-p is a square, q=nextprime(p) and p and q are subsequent terms in A073609.

The programs for A152181, there is no canonical definition to state claims against.
-/

/-! ## A152181.P3281158105479013448

`A073609(A152180(n+1)-1)`
-/

namespace A152181.P3281158105479013448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073609 (A152180 (n + 1) - 1).toNat

end

end A152181.P3281158105479013448

/-!
# A152184: Primes in A119565.

The programs for A152184, there is no canonical definition to state claims against.
-/

/-! ## A152184.P16274476105753071481

`p?[A119565(n)]`
-/

namespace A152184.P16274476105753071481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152184.P16274476105753071481

/-! ## A152184.P4797570398005544730

`∩[A042986(n+1), A119565(n)]`
-/

namespace A152184.P4797570398005544730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119565 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152184.P4797570398005544730

/-! ## A152184.P18106477604575274299

`∩[A042994(n+1), A119565(n)]`
-/

namespace A152184.P18106477604575274299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119565 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152184.P18106477604575274299

/-! ## A152184.P31716189428137959

`filter[A119565(n), A010051(#)]`
-/

namespace A152184.P31716189428137959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A152184.P31716189428137959

/-! ## A152184.P11047620525401888601

`∩[A042988(n), A119565(n)]`
-/

namespace A152184.P11047620525401888601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119565 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152184.P11047620525401888601

/-!
# A152185: a(n) = -3*a(n-1) + 5*a(n-2), n > 1; a(0)=1, a(1)=-5.

The programs for A152185, the canonical program `A152185.P2893789542737182705` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152185 has offset 0).

The definition of A152185 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-3*a(n-1)+5*a(n-2)` (program `A152185.P2893789542737182705`, by `A152185.P2893789542737182705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152185.P8573577125809590238

`ogf((1-2x)/(1+3x-5x^2))`
-/

namespace A152185.P8573577125809590238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 3, -5] n

end

end A152185.P8573577125809590238

namespace A152185

/-- `ogf((1-2x)/(1+3x-5x^2))` -/
def P8573577125809590238.Spec : Prop :=
  ∀ n, P8573577125809590238.a n = A152185 n

/-- Found by the tactic `generating_function`. -/
theorem P8573577125809590238.correct : P8573577125809590238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152185, Nat.add_sub_cancel, A152185.P8573577125809590238.a, A152185.P2893789542737182705.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152185

/-! ## A152185.P2893789542737182705

`-3*a(n-1)+5*a(n-2)` with `a(0)=1, a(1)=-5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152185

/-- `-3*a(n-1)+5*a(n-2)` -/
def P2893789542737182705.Spec : Prop :=
  ∀ n, P2893789542737182705.a n = A152185 n

theorem P2893789542737182705.correct : P2893789542737182705.Spec := by
  intro n
  simp only [A152185]

end A152185

/-! ## A152185.P3463101042139142249

`(-1)^n*A152187(n)`
-/

namespace A152185.P3463101042139142249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A152187 n

end

end A152185.P3463101042139142249

namespace A152185

/-- `(-1)^n*A152187(n)` -/
def P3463101042139142249.Spec : Prop :=
  ∀ n, P3463101042139142249.a n = A152185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3463101042139142249.correct : P3463101042139142249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152185] [A152185.P3463101042139142249.a, A152185.P2893789542737182705.a] [A152187, A152187.P9479570024269000191.a]

end A152185

/-! ## A152185.P5936150849836411916

`∑{#}[n, A147703(C(n+1, 2)+#)*(-6)^#]`
-/

namespace A152185.P5936150849836411916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A147703 (Nat.choose (n + 1) 2 + k) * (-6) ^ k

end

end A152185.P5936150849836411916

namespace A152185

/-- `∑{#}[n, A147703(C(n+1, 2)+#)*(-6)^#]` -/
def P5936150849836411916.Spec : Prop :=
  ∀ n, P5936150849836411916.a n = A152185 n

end A152185

/-! ## A152185.P18086487605783859178

`A152187(n)/A033999(n)`
-/

namespace A152185.P18086487605783859178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152187 n : ℚ) / (A033999 n : ℚ)

end

end A152185.P18086487605783859178

namespace A152185

/-- `A152187(n)/A033999(n)` -/
def P18086487605783859178.Spec : Prop :=
  ∀ n, P18086487605783859178.a n = (A152185 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P18086487605783859178.correct : P18086487605783859178.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152185] [A152185.P18086487605783859178.a, A152185.P2893789542737182705.a] [A033999, A033999.P17703899380244199787.a, A152187, A152187.P9479570024269000191.a]

end A152185

/-! ## A152185.P16906024454509000515

`(A179606(n)+A015523(n))*A033999(n)`
-/

namespace A152185.P16906024454509000515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A179606 n + A015523 n) * A033999 n

end

end A152185.P16906024454509000515

namespace A152185

/-- `(A179606(n)+A015523(n))*A033999(n)` -/
def P16906024454509000515.Spec : Prop :=
  ∀ n, P16906024454509000515.a n = A152185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16906024454509000515.correct : P16906024454509000515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152185] [A152185.P16906024454509000515.a, A152185.P2893789542737182705.a] [A015523, A015523.P9911442192203746249.a, A033999, A033999.P17703899380244199787.a, A179606, A179606.P16010226033217278107.a]

end A152185

/-! ## A152185.P10235919877598338889

`(A072263(n+1)+A072263(n)-A179606(n+1))*A033999(n)`
-/

namespace A152185.P10235919877598338889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A072263 (n + 1) + (A072263 n - A179606 (n + 1))) * A033999 n

end

end A152185.P10235919877598338889

namespace A152185

/-- `(A072263(n+1)+A072263(n)-A179606(n+1))*A033999(n)` -/
def P10235919877598338889.Spec : Prop :=
  ∀ n, P10235919877598338889.a n = A152185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10235919877598338889.correct : P10235919877598338889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152185] [A152185.P10235919877598338889.a, A152185.P2893789542737182705.a] [A033999, A033999.P17703899380244199787.a, A072263, A072263.P10339553969602129257.a, A179606, A179606.P16010226033217278107.a]

end A152185

/-!
# A152186: a(1)=2; then: if n is even, a(n)=next_square_after a(n - 1), else a(n)=next_prime_after a(n - 1).

The programs for A152186, there is no canonical definition to state claims against.
-/

/-! ## A152186.P9448110733192498418

`∪[A007491(1+n), (n+2)²]`
-/

namespace A152186.P9448110733192498418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P9448110733192498418

/-! ## A152186.P17620503946889262258

`∪[A007918((n+1)²), (n+2)²]`
-/

namespace A152186.P17620503946889262258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 ((n + 1) ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P17620503946889262258

/-! ## A152186.P3530499201351155110

`∪[A151800((n+1)²), (n+2)²]`
-/

namespace A152186.P3530499201351155110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 ((n + 1) ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P3530499201351155110

/-! ## A152186.P11880225347664032649

`∪[A266620((n+1)²), (n+2)²]`
-/

namespace A152186.P11880225347664032649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266620 ((n + 1) ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P11880225347664032649

/-! ## A152186.P6576811359307376956

`∪[(n+2)², A053000(n+1)+(n+1)²]`
-/

namespace A152186.P6576811359307376956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053000 (n + 1) + ((n + 1) ^ 2 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A152186.P6576811359307376956

/-! ## A152186.P287480851925065991

`∪[(n+2)², (n+2)²-A144831(n+1)]`
-/

namespace A152186.P287480851925065991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - A144831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A152186.P287480851925065991

/-! ## A152186.P68866629624391934

`∪[A000040(A038107(n+1)+1), (n+2)²]`
-/

namespace A152186.P68866629624391934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A038107 (n + 1) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P68866629624391934

/-! ## A152186.P17736915599406117012

`∪[A089237(A161187(n+1)+2), (n+2)²]`
-/

namespace A152186.P17736915599406117012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089237 (A161187 (n + 1) + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P17736915599406117012

/-! ## A152186.P17045019848150740636

`∪[A000040(A161187(n+1)-n), (n+2)²]`
-/

namespace A152186.P17045019848150740636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A161187 (n + 1) - (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A152186.P17045019848150740636

/-!
# A152187: a(n) = 3*a(n-1) + 5*a(n-2), with a(0)=1, a(1)=5.

The programs for A152187, the canonical program `A152187.P9479570024269000191` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152187 has offset 0).

The definition of A152187 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+5*a(n-2)` (program `A152187.P9479570024269000191`, by `A152187.P9479570024269000191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152187.P15014117546080618227

`ogf((1+2x)/(1-3x-5x^2))`
-/

namespace A152187.P15014117546080618227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -3, -5] n

end

end A152187.P15014117546080618227

namespace A152187

/-- `ogf((1+2x)/(1-3x-5x^2))` -/
def P15014117546080618227.Spec : Prop :=
  ∀ n, P15014117546080618227.a n = A152187 n

/-- Found by the tactic `generating_function`. -/
theorem P15014117546080618227.correct : P15014117546080618227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152187, Nat.add_sub_cancel, A152187.P15014117546080618227.a, A152187.P9479570024269000191.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152187

/-! ## A152187.P9479570024269000191

`3*a(n-1)+5*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152187

/-- `3*a(n-1)+5*a(n-2)` -/
def P9479570024269000191.Spec : Prop :=
  ∀ n, (P9479570024269000191.a n : ℤ) = A152187 n

theorem P9479570024269000191.correct : P9479570024269000191.Spec := by
  intro n
  simp only [A152187]

end A152187

/-! ## A152187.P3203696766790359670

`4*a(n-1)-(a(n-1)-5*a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A152187.P3203696766790359670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  4 * a (n - 1) - (a (n - 1) - 5 * a (n - 2))

end

end A152187.P3203696766790359670

namespace A152187

/-- `4*a(n-1)-(a(n-1)-5*a(n-2))` -/
def P3203696766790359670.Spec : Prop :=
  ∀ n, P3203696766790359670.a n = A152187 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3203696766790359670.correct : P3203696766790359670.Spec := by
  sequence_tactic Tactics.keepers_merged [A152187] [A152187.P3203696766790359670.a, A152187.P9479570024269000191.a] []

end A152187

/-! ## A152187.P17264677980309994589

`abs(A152185(n))`
-/

namespace A152187.P17264677980309994589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152185 n|

end

end A152187.P17264677980309994589

namespace A152187

/-- `abs(A152185(n))` -/
def P17264677980309994589.Spec : Prop :=
  ∀ n, P17264677980309994589.a n = A152187 n

end A152187

/-! ## A152187.P7596179293659965813

`A179606(n)+A015523(n)`
-/

namespace A152187.P7596179293659965813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179606 n + A015523 n

end

end A152187.P7596179293659965813

namespace A152187

/-- `A179606(n)+A015523(n)` -/
def P7596179293659965813.Spec : Prop :=
  ∀ n, P7596179293659965813.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7596179293659965813.correct : P7596179293659965813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P7596179293659965813.a, A152187.P9479570024269000191.a] [A015523, A015523.P9911442192203746249.a, A179606, A179606.P16010226033217278107.a]

end A152187

/-! ## A152187.P11118056331764225236

`A033999(n)*A152185(n)`
-/

namespace A152187.P11118056331764225236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A152185 n

end

end A152187.P11118056331764225236

namespace A152187

/-- `A033999(n)*A152185(n)` -/
def P11118056331764225236.Spec : Prop :=
  ∀ n, P11118056331764225236.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11118056331764225236.correct : P11118056331764225236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P11118056331764225236.a, A152187.P9479570024269000191.a] [A033999, A033999.P17703899380244199787.a, A152185, A152185.P2893789542737182705.a]

end A152187

/-! ## A152187.P2207758761636729283

`gcd(A000038(n), A152185(n))`
-/

namespace A152187.P2207758761636729283
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A152185 n)

end

end A152187.P2207758761636729283

namespace A152187

/-- `gcd(A000038(n), A152185(n))` -/
def P2207758761636729283.Spec : Prop :=
  ∀ n, (P2207758761636729283.a n : ℤ) = A152187 n

end A152187

/-! ## A152187.P10629920183582016043

`lcm(A010686(n), A152185(n))`
-/

namespace A152187.P10629920183582016043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010686 n) (A152185 n)

end

end A152187.P10629920183582016043

namespace A152187

/-- `lcm(A010686(n), A152185(n))` -/
def P10629920183582016043.Spec : Prop :=
  ∀ n, (P10629920183582016043.a n : ℤ) = A152187 n

end A152187

/-! ## A152187.P11497109930162335706

`A197189(n)+3*A015523(n)`
-/

namespace A152187.P11497109930162335706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197189 n + 3 * A015523 n

end

end A152187.P11497109930162335706

namespace A152187

/-- `A197189(n)+3*A015523(n)` -/
def P11497109930162335706.Spec : Prop :=
  ∀ n, P11497109930162335706.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11497109930162335706.correct : P11497109930162335706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P11497109930162335706.a, A152187.P9479570024269000191.a] [A015523, A015523.P9911442192203746249.a, A197189, A197189.P14980981763412799243.a]

end A152187

/-! ## A152187.P4236524680106740887

`A072264(n)+4*A015523(n)`
-/

namespace A152187.P4236524680106740887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072264 n + 4 * A015523 n

end

end A152187.P4236524680106740887

namespace A152187

/-- `A072264(n)+4*A015523(n)` -/
def P4236524680106740887.Spec : Prop :=
  ∀ n, P4236524680106740887.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4236524680106740887.correct : P4236524680106740887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P4236524680106740887.a, A152187.P9479570024269000191.a] [A015523, A015523.P9911442192203746249.a, A072264, A072264.P3815657059335987824.a]

end A152187

/-! ## A152187.P13752333017286661093

`2*A179606(n)-∑[A197189(n)]`
-/

namespace A152187.P13752333017286661093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179606 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152187.P13752333017286661093

namespace A152187

/-- `2*A179606(n)-∑[A197189(n)]` -/
def P13752333017286661093.Spec : Prop :=
  ∀ n, P13752333017286661093.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13752333017286661093.correct : P13752333017286661093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P13752333017286661093.f1, A152187.P13752333017286661093.a, A152187.P9479570024269000191.a] [A179606, A179606.P16010226033217278107.a, A197189, A197189.P14980981763412799243.a]

end A152187

/-! ## A152187.P11612732574506809271

`A015523(n+1)+2*A015523(n)`
-/

namespace A152187.P11612732574506809271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015523 (n + 1) + 2 * A015523 n

end

end A152187.P11612732574506809271

namespace A152187

/-- `A015523(n+1)+2*A015523(n)` -/
def P11612732574506809271.Spec : Prop :=
  ∀ n, P11612732574506809271.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11612732574506809271.correct : P11612732574506809271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P11612732574506809271.a, A152187.P9479570024269000191.a] [A015523, A015523.P9911442192203746249.a]

end A152187

/-! ## A152187.P3249093794393165847

`(A197189(n+1)-A015523(n))/2`
-/

namespace A152187.P3249093794393165847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A197189 (n + 1) - A015523 n : ℚ) / 2

end

end A152187.P3249093794393165847

namespace A152187

/-- `(A197189(n+1)-A015523(n))/2` -/
def P3249093794393165847.Spec : Prop :=
  ∀ n, P3249093794393165847.a n = (A152187 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3249093794393165847.correct : P3249093794393165847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P3249093794393165847.a, A152187.P9479570024269000191.a] [A015523, A015523.P9911442192203746249.a, A197189, A197189.P14980981763412799243.a]

end A152187

/-! ## A152187.P6161933245717535322

`A179606(n)+A197189(n)-A072264(n)`
-/

namespace A152187.P6161933245717535322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179606 n + (A197189 n - A072264 n)

end

end A152187.P6161933245717535322

namespace A152187

/-- `A179606(n)+A197189(n)-A072264(n)` -/
def P6161933245717535322.Spec : Prop :=
  ∀ n, P6161933245717535322.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6161933245717535322.correct : P6161933245717535322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P6161933245717535322.a, A152187.P9479570024269000191.a] [A072264, A072264.P3815657059335987824.a, A179606, A179606.P16010226033217278107.a, A197189, A197189.P14980981763412799243.a]

end A152187

/-! ## A152187.P16773648914770895170

`A087206(n)/A152174(n)*A152185(n)`
-/

namespace A152187.P16773648914770895170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087206 n : ℚ) / (A152174 n : ℚ) * (A152185 n : ℚ)

end

end A152187.P16773648914770895170

namespace A152187

/-- `A087206(n)/A152174(n)*A152185(n)` -/
def P16773648914770895170.Spec : Prop :=
  ∀ n, P16773648914770895170.a n = (A152187 n : ℚ)

end A152187

/-! ## A152187.P16454545253676514330

`A072264(n+1)+A072264(n)-A179606(n)`
-/

namespace A152187.P16454545253676514330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072264 (n + 1) + (A072264 n - A179606 n)

end

end A152187.P16454545253676514330

namespace A152187

/-- `A072264(n+1)+A072264(n)-A179606(n)` -/
def P16454545253676514330.Spec : Prop :=
  ∀ n, P16454545253676514330.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16454545253676514330.correct : P16454545253676514330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P16454545253676514330.a, A152187.P9479570024269000191.a] [A072264, A072264.P3815657059335987824.a, A179606, A179606.P16010226033217278107.a]

end A152187

/-! ## A152187.P5435926061775025971

`A105476(n+1)/A152167(n)*A152185(n)`
-/

namespace A152187.P5435926061775025971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105476 (n + 1) : ℚ) / (A152167 n : ℚ) * (A152185 n : ℚ)

end

end A152187.P5435926061775025971

namespace A152187

/-- `A105476(n+1)/A152167(n)*A152185(n)` -/
def P5435926061775025971.Spec : Prop :=
  ∀ n, P5435926061775025971.a n = (A152187 n : ℚ)

end A152187

/-! ## A152187.P5319964434750217447

`A072263(n+1)+A072263(n)-A179606(n+1)`
-/

namespace A152187.P5319964434750217447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072263 (n + 1) + (A072263 n - A179606 (n + 1))

end

end A152187.P5319964434750217447

namespace A152187

/-- `A072263(n+1)+A072263(n)-A179606(n+1)` -/
def P5319964434750217447.Spec : Prop :=
  ∀ n, P5319964434750217447.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5319964434750217447.correct : P5319964434750217447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P5319964434750217447.a, A152187.P9479570024269000191.a] [A072263, A072263.P10339553969602129257.a, A179606, A179606.P16010226033217278107.a]

end A152187

/-! ## A152187.P11172744288668495157

`A180140(n+1)+A179606(n)-A179606(n+1)`
-/

namespace A152187.P11172744288668495157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180140 (n + 1) + (A179606 n - A179606 (n + 1))

end

end A152187.P11172744288668495157

namespace A152187

/-- `A180140(n+1)+A179606(n)-A179606(n+1)` -/
def P11172744288668495157.Spec : Prop :=
  ∀ n, P11172744288668495157.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11172744288668495157.correct : P11172744288668495157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P11172744288668495157.a, A152187.P9479570024269000191.a] [A179606, A179606.P16010226033217278107.a, A180140, A180140.P9269115575225649930.a]

end A152187

/-! ## A152187.P7564217701051443957

`A180140(n+1)-(A197189(n+1)+A197189(n))`
-/

namespace A152187.P7564217701051443957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180140 (n + 1) - (A197189 (n + 1) + A197189 n)

end

end A152187.P7564217701051443957

namespace A152187

/-- `A180140(n+1)-(A197189(n+1)+A197189(n))` -/
def P7564217701051443957.Spec : Prop :=
  ∀ n, P7564217701051443957.a n = A152187 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7564217701051443957.correct : P7564217701051443957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152187] [A152187.P7564217701051443957.a, A152187.P9479570024269000191.a] [A180140, A180140.P9269115575225649930.a, A197189, A197189.P14980981763412799243.a]

end A152187

/-!
# A152188: a(0) = 0, a(n) is the number of divisors of n that are greater than a(n-1).

The programs for A152188, there is no canonical definition to state claims against.
-/

/-! ## A152188.P13748608468759651829

`A001222(A126646(1-2*a(n-1)+n))` with `a(0)=0`
-/

namespace A152188.P13748608468759651829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001222 (A126646 (1 - 2 * a (n - 1) + (n : ℤ)).toNat).toNat

end

end A152188.P13748608468759651829

/-! ## A152188.P2277874872464216517

`A001221(A281421(n)+A062157(n))`
-/

namespace A152188.P2277874872464216517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A281421 n + A062157 n).toNat

end

end A152188.P2277874872464216517

/-! ## A152188.P11782627478652536113

`∑{d}[n, floor(atan(#))]^(val(n+1, 2)-1)^n`
-/

namespace A152188.P11782627478652536113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), ⌊Real.arctan (d : ℝ)⌋ : ℤ) : ℚ) ^ (((SequenceMachineLib.valuation (n + 1) 2 : ℤ) - 1) ^ n : ℤ)

end

end A152188.P11782627478652536113

/-! ## A152188.P8157449090601484326

`A130654(A287947(n))`
-/

namespace A152188.P8157449090601484326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130654 (A287947 n).toNat

end

end A152188.P8157449090601484326

/-! ## A152188.P5717852996177976155

`A277013(A290074(n+1))`
-/

namespace A152188.P5717852996177976155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277013 (A290074 (n + 1)).toNat

end

end A152188.P5717852996177976155

/-!
# A152189: Product_{k=1..floor((n-1)/2)} (1 + 4*cos(k*Pi/n)^2)*(1 + 4*sin(k*Pi/n)^2).

The programs for A152189, the canonical program `A152189.P11042151278829220442` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152189 has offset 0).

The definition of A152189 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152189.P13746156540047124062

`ogf((1+x-7x^2+9x^4-x^5-x^6)/(1-8x^2+8x^4-x^6))`
-/

namespace A152189.P13746156540047124062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -7, 0, 9, -1, -1] [1, 0, -8, 0, 8, 0, -1] n

end

end A152189.P13746156540047124062

namespace A152189

/-- `ogf((1+x-7x^2+9x^4-x^5-x^6)/(1-8x^2+8x^4-x^6))` -/
def P13746156540047124062.Spec : Prop :=
  ∀ n, P13746156540047124062.a n = A152189 n

end A152189

/-! ## A152189.P11042151278829220442

`A000045(lcm(2, n))^∑{d}[n, round(1/#)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152189

/-- `A000045(lcm(2, n))^∑{d}[n, round(1/#)]` -/
def P11042151278829220442.Spec : Prop :=
  ∀ n, P11042151278829220442.a n = (A152189 n : ℚ)

end A152189

/-! ## A152189.P15196562742098917036

`A001906(gcd(n, ∑[n]))^∑{d}[n, round(1/#)]`
-/

namespace A152189.P15196562742098917036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001906 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j)) : ℚ) ^ (∑ d ∈ Nat.divisors (f2 n), SequenceMachineLib.roundAway (1 / (d : ℚ)) : ℤ)

end

end A152189.P15196562742098917036

namespace A152189

/-- `A001906(gcd(n, ∑[n]))^∑{d}[n, round(1/#)]` -/
def P15196562742098917036.Spec : Prop :=
  ∀ n, P15196562742098917036.a n = (A152189 n : ℚ)

end A152189

/-! ## A152189.P229917839862834794

`A000045(lcm(2, n))^A134451(n)`
-/

namespace A152189.P229917839862834794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (Nat.lcm 2 n) : ℚ) ^ (A134451 n : ℤ)

end

end A152189.P229917839862834794

namespace A152189

/-- `A000045(lcm(2, n))^A134451(n)` -/
def P229917839862834794.Spec : Prop :=
  ∀ n, P229917839862834794.a n = (A152189 n : ℚ)

end A152189

/-! ## A152189.P18343529232296540996

`A001906(gcd(n, ∑[n]))^A134451(n)`
-/

namespace A152189.P18343529232296540996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001906 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j)) : ℚ) ^ (A134451 n : ℤ)

end

end A152189.P18343529232296540996

namespace A152189

/-- `A001906(gcd(n, ∑[n]))^A134451(n)` -/
def P18343529232296540996.Spec : Prop :=
  ∀ n, P18343529232296540996.a n = (A152189 n : ℚ)

end A152189

/-! ## A152189.P4678555617756304175

`A141678(A370980(n))`
-/

namespace A152189.P4678555617756304175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141678 (A370980 n).toNat

end

end A152189.P4678555617756304175

namespace A152189

/-- `A141678(A370980(n))` -/
def P4678555617756304175.Spec : Prop :=
  ∀ n, P4678555617756304175.a n = A152189 n

end A152189

/-!
# A152190: a(n)=2*Product[(1 + 4*Cos[k*Pi/n]^2)*(1 + 4*Sin[k*Pi/n]^2), {k, 1, Floor[(n - 1)/2]}] - Product[(1 + 4*Sin[k*Pi/n]^2), {k, 1, Floor[(n - 1)/2]}].

The programs for A152190, there is no canonical definition to state claims against.
-/

/-! ## A152190.P17960085200459111300

`A001497(n)*A091208(A335797(n))`
-/

namespace A152190.P17960085200459111300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001497 n * A091208 (A335797 n).toNat

end

end A152190.P17960085200459111300

/-!
# A152191: a(n)=Product_{k=1..floor((n-1)/2)} (1 + 4*cos(k*Pi/n)^2)*(1 - 4*sin(k*Pi/n)^2).

The programs for A152191, the canonical program `A152191.P4139196919324557538` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152191 has offset 0).

The definition of A152191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152191.P4139196919324557538

`ogf((1+x+4x^2-x^3+8x^4+x^5+2x^6-x^7+x^8)/(1+3x^2+8x^4+3x^6+x^8))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152191

/-- `ogf((1+x+4x^2-x^3+8x^4+x^5+2x^6-x^7+x^8)/(1+3x^2+8x^4+3x^6+x^8))` -/
def P4139196919324557538.Spec : Prop :=
  ∀ n, P4139196919324557538.a n = A152191 n

theorem P4139196919324557538.correct : P4139196919324557538.Spec := by
  intro n
  simp only [A152191]

end A152191

/-!
# A152192: a(n) = Product_{k=1..floor((n-1)/2)} (1 + 4*cos(2*Pi*k/n)^2).

The programs for A152192, the canonical program `A152192.P7856769201943990929` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152192 has offset 0).

The definition of A152192 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152192.P7856769201943990929

`ogf((1+x-x^2-3x^4-x^5+x^6)/(1-2x^2-2x^4+x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152192

/-- `ogf((1+x-x^2-3x^4-x^5+x^6)/(1-2x^2-2x^4+x^6))` -/
def P7856769201943990929.Spec : Prop :=
  ∀ n, P7856769201943990929.a n = A152192 n

theorem P7856769201943990929.correct : P7856769201943990929.Spec := by
  intro n
  simp only [A152192]

end A152192

/-! ## A152192.P5791401068940080573

`A000045(n-1)-(-1)^n*a(n-2)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A152192.P5791401068940080573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  A000045 (n - 1) - (-1) ^ n * a (n - 2)

end

end A152192.P5791401068940080573

namespace A152192

/-- `A000045(n-1)-(-1)^n*a(n-2)` -/
def P5791401068940080573.Spec : Prop :=
  ∀ n, P5791401068940080573.a n = A152192 n

end A152192

/-! ## A152192.P12291486857146043710

`A000045(A026741(n))^A134451(n)`
-/

namespace A152192.P12291486857146043710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (A026741 n).toNat : ℚ) ^ (A134451 n : ℤ)

end

end A152192.P12291486857146043710

namespace A152192

/-- `A000045(A026741(n))^A134451(n)` -/
def P12291486857146043710.Spec : Prop :=
  ∀ n, P12291486857146043710.a n = (A152192 n : ℚ)

end A152192

/-! ## A152192.P5163374794165031166

`A058071(n*round(n/2)-n)`
-/

namespace A152192.P5163374794165031166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 ((n : ℤ) * SequenceMachineLib.roundAway ((n : ℚ) / 2) - (n : ℤ)).toNat

end

end A152192.P5163374794165031166

namespace A152192

/-- `A058071(n*round(n/2)-n)` -/
def P5163374794165031166.Spec : Prop :=
  ∀ n, P5163374794165031166.a n = A152192 n

end A152192

/-!
# A152193: Triangle read by rows, A034839 * (A027826 * 0^(n-k)).

The programs for A152193, there is no canonical definition to state claims against.
-/

/-! ## A152193.P16697384054498436087

`A027826(n%floor(sqrt(n+1)))*A034839(n)`
-/

namespace A152193.P16697384054498436087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027826 (n % Nat.sqrt (n + 1)) * A034839 n

end

end A152193.P16697384054498436087

/-! ## A152193.P3289731561285745781

`A055151(n)-A353566(A293358(n+3))`
-/

namespace A152193.P3289731561285745781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055151 n - A353566 (A293358 (n + 3)).toNat

end

end A152193.P3289731561285745781

/-!
# A152194: Triangle read by rows, A034839 * A000012.

The programs for A152194, there is no canonical definition to state claims against.
-/

/-! ## A152194.P6593597545957891371

`A128175(2+2*n-ceil(sqrt(n)))`
-/

namespace A152194.P6593597545957891371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128175 (2 + ((2 * n : ℤ) - ⌈Real.sqrt (n : ℝ)⌉)).toNat

end

end A152194.P6593597545957891371

/-!
# A152195: Triangle read by rows, A000012 * A152194.

The programs for A152195, there is no canonical definition to state claims against.
-/

/-! ## A152195.P2482987872637349445

`A055248(2*n-floor(sqrt(n)))`
-/

namespace A152195.P2482987872637349445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 (2 * n - Nat.sqrt n)

end

end A152195.P2482987872637349445

/-! ## A152195.P10908824155885335396

`A128175(comp[n²]+n+1)`
-/

namespace A152195.P10908824155885335396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128175 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + (n + 1))

end

end A152195.P10908824155885335396

/-! ## A152195.P7425474883585203465

`A131250(A091018(n))`
-/

namespace A152195.P7425474883585203465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 (A091018 n).toNat

end

end A152195.P7425474883585203465

/-!
# A152196: A sequence based on the digits of Log(10) as a BBP: a(k)=Floor[Mod[(1/2)*((-4)^k)*(6/(4*k + 1) - 3/(4*k + 3) - 1/(4*k + 4)), 3]].

The programs for A152196, there is no canonical definition to state claims against.
-/

/-! ## A152196.P6393614217817245212

`A345494(A003312(n+1))%3`
-/

namespace A152196.P6393614217817245212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345494 (A003312 (n + 1)).toNat) 3

end

end A152196.P6393614217817245212

/-! ## A152196.P17449510732517082423

`and(A088496(A088509(3*n+1)), A088550(3*n+2))`
-/

namespace A152196.P17449510732517082423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088496 (A088509 (3 * n + 1)).toNat) (A088550 (3 * n + 2))

end

end A152196.P17449510732517082423

/-! ## A152196.P10511472178913628535

`(A340850(A340848(2*n+1)²)+1)%3`
-/

namespace A152196.P10511472178913628535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340850 (A340848 (2 * n + 1) ^ 2).toNat + 1) 3

end

end A152196.P10511472178913628535

/-! ## A152196.P920841158513922547

`A004539(n+1)+A003849(A000055(n))`
-/

namespace A152196.P920841158513922547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004539 (n + 1) + A003849 (A000055 n).toNat

end

end A152196.P920841158513922547

/-! ## A152196.P16579962693028149171

`A059835(A260119(n+1)+A206399(n))`
-/

namespace A152196.P16579962693028149171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059835 (A260119 (n + 1) + A206399 n).toNat

end

end A152196.P16579962693028149171

/-!
# A152198: Triangle read by rows, A007318 rows repeated.

The programs for A152198, the canonical program `A152198.P9677035182009018168` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152198 has offset 0).

The definition of A152198 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152198.P9677035182009018168

`A007318(n-C(ceil(sqrt(n)), 2))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152198

/-- `A007318(n-C(ceil(sqrt(n)), 2))` -/
def P9677035182009018168.Spec : Prop :=
  ∀ n, P9677035182009018168.a n = A152198 n

theorem P9677035182009018168.correct : P9677035182009018168.Spec := by
  intro n
  simp only [A152198]

end A152198

/-! ## A152198.P8165368403740343576

`A152905(A203553(n))`
-/

namespace A152198.P8165368403740343576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152905 (A203553 n).toNat

end

end A152198.P8165368403740343576

namespace A152198

/-- `A152905(A203553(n))` -/
def P8165368403740343576.Spec : Prop :=
  ∀ n, P8165368403740343576.a n = A152198 n

end A152198

/-! ## A152198.P13721703754621758082

`A152828(A255527(n+1))`
-/

namespace A152198.P13721703754621758082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152828 (A255527 (n + 1)).toNat

end

end A152198.P13721703754621758082

namespace A152198

/-- `A152828(A255527(n+1))` -/
def P13721703754621758082.Spec : Prop :=
  ∀ n, P13721703754621758082.a n = A152198 n

end A152198

/-! ## A152198.P16488543676448677091

`A152815(lt[0, A152815(n)])`
-/

namespace A152198.P16488543676448677091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152815 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152815 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A152198.P16488543676448677091

namespace A152198

/-- `A152815(lt[0, A152815(n)])` -/
def P16488543676448677091.Spec : Prop :=
  ∀ n, P16488543676448677091.a n = A152198 n

end A152198

/-! ## A152198.P3288878386548366851

`gcd(A008316(n), A188440(n))`
-/

namespace A152198.P3288878386548366851
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008316 n) (A188440 n)

end

end A152198.P3288878386548366851

namespace A152198

/-- `gcd(A008316(n), A188440(n))` -/
def P3288878386548366851.Spec : Prop :=
  ∀ n, (P3288878386548366851.a n : ℤ) = A152198 n

end A152198

/-! ## A152198.P2790989197470412989

`A046854(A091018(n))`
-/

namespace A152198.P2790989197470412989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 (A091018 n).toNat

end

end A152198.P2790989197470412989

namespace A152198

/-- `A046854(A091018(n))` -/
def P2790989197470412989.Spec : Prop :=
  ∀ n, P2790989197470412989.a n = A152198 n

end A152198

/-! ## A152198.P9963831242530335333

`A211226(ceil(2*n-sqrt(n)))`
-/

namespace A152198.P9963831242530335333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211226 ⌈(2 * n : ℝ) - Real.sqrt (n : ℝ)⌉.toNat

end

end A152198.P9963831242530335333

namespace A152198

/-- `A211226(ceil(2*n-sqrt(n)))` -/
def P9963831242530335333.Spec : Prop :=
  ∀ n, P9963831242530335333.a n = A152198 n

end A152198

/-! ## A152198.P6526139621485630721

`abs(A051160(n-floor(sqrt(n))+n))`
-/

namespace A152198.P6526139621485630721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A051160 ((n : ℤ) - (Nat.sqrt n : ℤ) + (n : ℤ)).toNat|

end

end A152198.P6526139621485630721

namespace A152198

/-- `abs(A051160(n-floor(sqrt(n))+n))` -/
def P6526139621485630721.Spec : Prop :=
  ∀ n, P6526139621485630721.a n = A152198 n

end A152198

/-! ## A152198.P11421407367630370987

`A051159(lt[1, 2*T(n-1,k)-T(n-1,k-1)])` with `a(0)=2`
-/

namespace A152198.P11421407367630370987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  2 * SequenceMachineLib.triUp f2 n - SequenceMachineLib.triUpLeft f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051159 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A152198.P11421407367630370987

namespace A152198

/-- `A051159(lt[1, 2*T(n-1,k)-T(n-1,k-1)])` -/
def P11421407367630370987.Spec : Prop :=
  ∀ n, P11421407367630370987.a n = A152198 n

end A152198

/-! ## A152198.P12170514905069448781

`A152830(A161983(n))`
-/

namespace A152198.P12170514905069448781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152830 (A161983 n).toNat

end

end A152198.P12170514905069448781

namespace A152198

/-- `A152830(A161983(n))` -/
def P12170514905069448781.Spec : Prop :=
  ∀ n, P12170514905069448781.a n = A152198 n

end A152198

/-! ## A152198.P4019259758455120829

`A103633(eq[1, A101688(n)])`
-/

namespace A152198.P4019259758455120829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103633 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A152198.P4019259758455120829

namespace A152198

/-- `A103633(eq[1, A101688(n)])` -/
def P4019259758455120829.Spec : Prop :=
  ∀ n, P4019259758455120829.a n = A152198 n

end A152198

/-! ## A152198.P2411012640851235934

`A119963(comp[n²]+n)`
-/

namespace A152198.P2411012640851235934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119963 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A152198.P2411012640851235934

namespace A152198

/-- `A119963(comp[n²]+n)` -/
def P2411012640851235934.Spec : Prop :=
  ∀ n, P2411012640851235934.a n = A152198 n

end A152198

/-!
# A152199: Trajectory of 7 under the map m -> A082010(m).

The programs for A152199, there is no canonical definition to state claims against.
-/

/-! ## A152199.P14003248023216799156

`A082010(a(n-1))` with `a(0)=7`
-/

namespace A152199.P14003248023216799156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A082010 (a (n - 1)).toNat

end

end A152199.P14003248023216799156

