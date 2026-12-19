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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A221400: T(n,k)=Number of nXk arrays of occupancy after each element moves to some horizontal, diagonal or antidiagonal neighbor, with no 2-loops and with no occupancy greater than 2.

The programs for A221400, there is no canonical definition to state claims against.
-/

/-! ## A221400.P6448494959942769034

`A238784(A336574(n+1))`
-/

namespace A221400.P6448494959942769034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238784 (A336574 (n + 1)).toNat

end

end A221400.P6448494959942769034

/-! ## A221400.P7414013203972656489

`A341999(n)+A166291(A141596(n))`
-/

namespace A221400.P7414013203972656489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341999 n + A166291 (A141596 n).toNat

end

end A221400.P7414013203972656489

/-! ## A221400.P7922666254314948272

`A123050(A157153(n))-A145515(n)`
-/

namespace A221400.P7922666254314948272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123050 (A157153 n).toNat - A145515 n

end

end A221400.P7922666254314948272

/-! ## A221400.P13244200340797438706

`A046523(A022182(n))-A359762(n)`
-/

namespace A221400.P13244200340797438706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A022182 n).toNat - A359762 n

end

end A221400.P13244200340797438706

/-! ## A221400.P13205580901014546785

`A122342(A156584(n))-A193592(n)`
-/

namespace A221400.P13205580901014546785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122342 (A156584 n).toNat - A193592 n

end

end A221400.P13205580901014546785

/-!
# A221401: Number of 2 X n arrays of occupancy after each element moves to some horizontal, diagonal or antidiagonal neighbor, with no 2-loops and with no occupancy greater than 2.

The programs for A221401, the canonical program `A221401.P1760239329967185734` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221401 has offset 1).

The definition of A221401 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221401.P1760239329967185734

`ogf((x-x^2+8x^3-30x^4+28x^5-24x^6+16x^7)/(1-7x-6x^2+74x^3-8x^4-132x^5+72x^6+24x^7-16x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221401

/-- `ogf((x-x^2+8x^3-30x^4+28x^5-24x^6+16x^7)/(1-7x-6x^2+74x^3-8x^4-132x^5+72x^6+24x^7-16x^8))` -/
def P1760239329967185734.Spec : Prop :=
  ∀ n, P1760239329967185734.a n = A221401 (n + 1)

theorem P1760239329967185734.correct : P1760239329967185734.Spec := by
  intro n
  simp only [A221401, Nat.add_sub_cancel]

end A221401

/-! ## A221401.P10528450223184858693

`A221400(∑[n+1]+2)`
-/

namespace A221401.P10528450223184858693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221400 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221401.P10528450223184858693

namespace A221401

/-- `A221400(∑[n+1]+2)` -/
def P10528450223184858693.Spec : Prop :=
  ∀ n, P10528450223184858693.a n = A221401 (n + 1)

end A221401

/-! ## A221401.P4896866778543054784

`record[A010054(n)*A221400(n+2)]`
-/

namespace A221401.P4896866778543054784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A221400 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221401.P4896866778543054784

namespace A221401

/-- `record[A010054(n)*A221400(n+2)]` -/
def P4896866778543054784.Spec : Prop :=
  ∀ n, P4896866778543054784.a n = A221401 (n + 1)

end A221401

/-! ## A221401.P1811828675442315251

`record[A221400(n+1)/A029847(n)]`
-/

namespace A221401.P1811828675442315251
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221400 (n + 1) : ℚ) / (A029847 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221401.P1811828675442315251

namespace A221401

/-- `record[A221400(n+1)/A029847(n)]` -/
def P1811828675442315251.Spec : Prop :=
  ∀ n, P1811828675442315251.a n = (A221401 (n + 1) : ℚ)

end A221401

/-! ## A221401.P14878059961781871186

`record[A221400(n+1)/A162975(n)]`
-/

namespace A221401.P14878059961781871186
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221400 (n + 1) : ℚ) / (A162975 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221401.P14878059961781871186

namespace A221401

/-- `record[A221400(n+1)/A162975(n)]` -/
def P14878059961781871186.Spec : Prop :=
  ∀ n, P14878059961781871186.a n = (A221401 (n + 1) : ℚ)

end A221401

/-!
# A221402: Number of 3Xn arrays of occupancy after each element moves to some horizontal, diagonal or antidiagonal neighbor, with no 2-loops and with no occupancy greater than 2.

The programs for A221402, there is no canonical definition to state claims against.
-/

/-! ## A221402.P5501727619141677476

`A221400(∑[n+2]+4)`
-/

namespace A221402.P5501727619141677476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221400 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221402.P5501727619141677476

/-! ## A221402.P8623879219454356229

`record[A010054(n)*A221400(n+3)]`
-/

namespace A221402.P8623879219454356229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A221400 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221402.P8623879219454356229

/-!
# A221403: Number of 4 X n arrays of occupancy after each element moves to some horizontal, diagonal or antidiagonal neighbor, with no 2-loops and with no occupancy greater than 2.

The programs for A221403, there is no canonical definition to state claims against.
-/

/-! ## A221403.P1101682320340482822

`A221400(A141214(n)+7)`
-/

namespace A221403.P1101682320340482822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221400 (A141214 n + 7).toNat

end

end A221403.P1101682320340482822

/-!
# A221404: Number of nX3 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor, with every occupancy equal to zero or two.

The programs for A221404, there is no canonical definition to state claims against.
-/

/-! ## A221404.P13215583056047297816

`A221408(∑[n+3]+1)`
-/

namespace A221404.P13215583056047297816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221408 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221404.P13215583056047297816

/-!
# A221405: Number of nX4 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor, with every occupancy equal to zero or two.

The programs for A221405, there is no canonical definition to state claims against.
-/

/-! ## A221405.P6832580057112419251

`A221408(A374004(n+1))`
-/

namespace A221405.P6832580057112419251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221408 (A374004 (n + 1)).toNat

end

end A221405.P6832580057112419251

/-! ## A221405.P5703707279870865101

`A221408(A141214(n+1))`
-/

namespace A221405.P5703707279870865101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221408 (A141214 (n + 1)).toNat

end

end A221405.P5703707279870865101

/-!
# A221406: Number of nX5 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor, with every occupancy equal to zero or two.

The programs for A221406, there is no canonical definition to state claims against.
-/

/-! ## A221406.P2244832083417045778

`A221408(∑[n+5]+6)`
-/

namespace A221406.P2244832083417045778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221408 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A221406.P2244832083417045778

/-!
# A221407: Number of nX6 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor, with every occupancy equal to zero or two.

The programs for A221407, there is no canonical definition to state claims against.
-/

/-! ## A221407.P1419097284844542949

`A221408(A374007(n+1))`
-/

namespace A221407.P1419097284844542949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221408 (A374007 (n + 1)).toNat

end

end A221407.P1419097284844542949

/-!
# A221408: T(n,k)=Number of nXk arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor, with every occupancy equal to zero or two.

The programs for A221408, there is no canonical definition to state claims against.
-/

/-! ## A221408.P14554917153311542572

`A295214(A000005(2^n))`
-/

namespace A221408.P14554917153311542572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295214 (A000005 (2 ^ n)).toNat

end

end A221408.P14554917153311542572

/-! ## A221408.P11165892344927785181

`A056926(A295214(n+1)²)`
-/

namespace A221408.P11165892344927785181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A295214 (n + 1) ^ 2).toNat

end

end A221408.P11165892344927785181

/-!
# A221409: O.g.f. satisfies: A(x) = Sum_{n>=0} (n-1)^n * x^n * A(n*x)^n/n! * exp(-(n-1)*A(n*x)).

The programs for A221409, there is no canonical definition to state claims against.
-/

/-! ## A221409.P686056042087534712

`A000272(n)-A182177(A143568(n))`
-/

namespace A221409.P686056042087534712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n - A182177 (A143568 n).toNat

end

end A221409.P686056042087534712

/-! ## A221409.P13420977144977723612

`A000272(n)-A182177(A354552(n))`
-/

namespace A221409.P13420977144977723612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n - A182177 (A354552 n).toNat

end

end A221409.P13420977144977723612

/-!
# A221410: O.g.f. satisfies: A(x) = Sum_{n>=0} (n+1)^n * x^n * A(n*x)^n/n! * exp(-(n+1)*x*A(n*x)).

The programs for A221410, there is no canonical definition to state claims against.
-/

/-! ## A221410.P1305761939775469481

`A060789(floor(sqrt(A304646(n))))`
-/

namespace A221410.P1305761939775469481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060789 (Int.sqrt (A304646 n)).toNat

end

end A221410.P1305761939775469481

/-! ## A221410.P9340718628312697885

`A209802(abs(A096596(n+2)))`
-/

namespace A221410.P9340718628312697885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209802 |A096596 (n + 2)|.toNat

end

end A221410.P9340718628312697885

/-!
# A221411: O.g.f. satisfies: A(x) = Sum_{n>=0} (n+2)^n * x^n * A(n*x)^n/n! * exp(-(n+2)*x*A(n*x)).

The programs for A221411, there is no canonical definition to state claims against.
-/

/-! ## A221411.P8216788041728626897

`A216864(∏[2*n+1])`
-/

namespace A221411.P8216788041728626897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216864 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A221411.P8216788041728626897

/-!
# A221412: O.g.f. satisfies: A(x) = Sum_{n>=0} (n+3)^n * x^n * A(n*x)^n/n! * exp(-(n+3)*x*A(n*x)).

The programs for A221412, there is no canonical definition to state claims against.
-/

/-! ## A221412.P7040566201048349444

`A065187(char[3]+n!²)`
-/

namespace A221412.P7040566201048349444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065187 ((if ∃ j, f1 j = n then 1 else 0) + Nat.factorial n ^ 2)

end

end A221412.P7040566201048349444

/-!
# A221413: O.g.f. satisfies: A(x) = Sum_{n>=0} (n+4)^n * x^n * A(n*x)^n/n! * exp(-(n+4)*x*A(n*x)).

The programs for A221413, there is no canonical definition to state claims against.
-/

/-! ## A221413.P17297154537517324124

`A347113(A040027(n)²)`
-/

namespace A221413.P17297154537517324124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347113 (A040027 n ^ 2).toNat

end

end A221413.P17297154537517324124

/-!
# A221414: Number of nX3 arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221414, the canonical program `A221414.P5665345205151812392` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221414 has offset 1).

The definition of A221414 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221414.P5665345205151812392

`15*a(n-2)` with `a(0)=0, a(1)=10`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221414

/-- `15*a(n-2)` -/
def P5665345205151812392.Spec : Prop :=
  ∀ n, (P5665345205151812392.a n : ℤ) = A221414 (n + 1)

theorem P5665345205151812392.correct : P5665345205151812392.Spec := by
  intro n
  simp only [A221414, Nat.add_sub_cancel]

end A221414

/-! ## A221414.P6847194545540137169

`ogf(10x/(1-15x^2))`
-/

namespace A221414.P6847194545540137169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10] [1, 0, -15] n

end

end A221414.P6847194545540137169

namespace A221414

/-- `ogf(10x/(1-15x^2))` -/
def P6847194545540137169.Spec : Prop :=
  ∀ n, P6847194545540137169.a n = A221414 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6847194545540137169.correct : P6847194545540137169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221414, Nat.add_sub_cancel, A221414.P6847194545540137169.a, A221414.P5665345205151812392.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221414

/-! ## A221414.P6275133873320189214

`A010673(n)*A101553(n)`
-/

namespace A221414.P6275133873320189214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n * A101553 n

end

end A221414.P6275133873320189214

namespace A221414

/-- `A010673(n)*A101553(n)` -/
def P6275133873320189214.Spec : Prop :=
  ∀ n, P6275133873320189214.a n = A221414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6275133873320189214.correct : P6275133873320189214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221414] [A221414.P6275133873320189214.a, A221414.P5665345205151812392.a] [A010673, A010673.P315411129155871031.a, A101553, A101553.P14044765988716539512.a]

end A221414

/-! ## A221414.P9501384038039322454

`Δ[A108411(n)]*A056451(n)`
-/

namespace A221414.P9501384038039322454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A056451 n

end

end A221414.P9501384038039322454

namespace A221414

/-- `Δ[A108411(n)]*A056451(n)` -/
def P9501384038039322454.Spec : Prop :=
  ∀ n, P9501384038039322454.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P17824736338444708161

`lcm(Δ[A108411(n)], A101553(n))`
-/

namespace A221414.P17824736338444708161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A101553 n)

end

end A221414.P17824736338444708161

namespace A221414

/-- `lcm(Δ[A108411(n)], A101553(n))` -/
def P17824736338444708161.Spec : Prop :=
  ∀ n, (P17824736338444708161.a n : ℤ) = A221414 (n + 1)

end A221414

/-! ## A221414.P17587099335667246641

`2*A000035(n)*A101553(n)`
-/

namespace A221414.P17587099335667246641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000035 n * A101553 n)

end

end A221414.P17587099335667246641

namespace A221414

/-- `2*A000035(n)*A101553(n)` -/
def P17587099335667246641.Spec : Prop :=
  ∀ n, P17587099335667246641.a n = A221414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17587099335667246641.correct : P17587099335667246641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221414] [A221414.P17587099335667246641.a, A221414.P5665345205151812392.a] [A000035, A000035.P2023072528413494694.a, A101553, A101553.P14044765988716539512.a]

end A221414

/-! ## A221414.P3060115427711773786

`Δ[A108411(n)]*A074872(n+2)`
-/

namespace A221414.P3060115427711773786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A074872 (n + 2)

end

end A221414.P3060115427711773786

namespace A221414

/-- `Δ[A108411(n)]*A074872(n+2)` -/
def P3060115427711773786.Spec : Prop :=
  ∀ n, P3060115427711773786.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P16690370787551641216

`A101553(A000035(n)+n)-A101553(n)`
-/

namespace A221414.P16690370787551641216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101553 (A000035 n + (n : ℤ)).toNat - A101553 n

end

end A221414.P16690370787551641216

namespace A221414

/-- `A101553(A000035(n)+n)-A101553(n)` -/
def P16690370787551641216.Spec : Prop :=
  ∀ n, P16690370787551641216.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P4975665877047717532

`(A108411(n+1)-A108411(n))*A056451(n)`
-/

namespace A221414.P4975665877047717532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108411 (n + 1) - A108411 n) * A056451 n

end

end A221414.P4975665877047717532

namespace A221414

/-- `(A108411(n+1)-A108411(n))*A056451(n)` -/
def P4975665877047717532.Spec : Prop :=
  ∀ n, P4975665877047717532.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P5770370564932754298

`(A056449(n)-A108411(n))*A074872(n+2)`
-/

namespace A221414.P5770370564932754298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056449 n - A108411 n) * A074872 (n + 2)

end

end A221414.P5770370564932754298

namespace A221414

/-- `(A056449(n)-A108411(n))*A074872(n+2)` -/
def P5770370564932754298.Spec : Prop :=
  ∀ n, P5770370564932754298.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P15269626390350869816

`(A108411(n+1)-A108411(n))*A396584(n+1)`
-/

namespace A221414.P15269626390350869816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108411 (n + 1) - A108411 n) * A396584 (n + 1)

end

end A221414.P15269626390350869816

namespace A221414

/-- `(A108411(n+1)-A108411(n))*A396584(n+1)` -/
def P15269626390350869816.Spec : Prop :=
  ∀ n, P15269626390350869816.a n = A221414 (n + 1)

end A221414

/-! ## A221414.P13488639681446014385

`(A108411(n+1)-A108411(n))*A074872(n+2)`
-/

namespace A221414.P13488639681446014385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108411 (n + 1) - A108411 n) * A074872 (n + 2)

end

end A221414.P13488639681446014385

namespace A221414

/-- `(A108411(n+1)-A108411(n))*A074872(n+2)` -/
def P13488639681446014385.Spec : Prop :=
  ∀ n, P13488639681446014385.a n = A221414 (n + 1)

end A221414

/-!
# A221415: Number of n X 4 arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221415, the canonical program `A221415.P3173499017002339912` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221415 has offset 1).

The definition of A221415 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221415.P3173499017002339912

`ogf((4-11x-4x^2+17x^3+7x^4-2x^5+x^6)/(1-10x+15x^2+19x^3-17x^4-12x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221415

/-- `ogf((4-11x-4x^2+17x^3+7x^4-2x^5+x^6)/(1-10x+15x^2+19x^3-17x^4-12x^5+x^6-x^7))` -/
def P3173499017002339912.Spec : Prop :=
  ∀ n, P3173499017002339912.a n = A221415 (n + 1)

theorem P3173499017002339912.correct : P3173499017002339912.Spec := by
  intro n
  simp only [A221415, Nat.add_sub_cancel]

end A221415

/-! ## A221415.P1629199457427675428

`A221419(3+∑[n+4])`
-/

namespace A221415.P1629199457427675428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (3 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A221415.P1629199457427675428

namespace A221415

/-- `A221419(3+∑[n+4])` -/
def P1629199457427675428.Spec : Prop :=
  ∀ n, P1629199457427675428.a n = A221415 (n + 1)

end A221415

/-!
# A221416: Number of n X 5 arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221416, there is no canonical definition to state claims against.
-/

/-! ## A221416.P10604348701731829938

`A221419(eq[4, A278987(n+1)])`
-/

namespace A221416.P10604348701731829938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278987 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A221416.P10604348701731829938

/-!
# A221417: Number of nX6 arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221417, there is no canonical definition to state claims against.
-/

/-! ## A221417.P11232018727197742465

`A221419(C(n+6, 2)+n+1)`
-/

namespace A221417.P11232018727197742465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (Nat.choose (n + 6) 2 + (n + 1))

end

end A221417.P11232018727197742465

/-!
# A221420: Number of 2 X n arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221420, the canonical program `A221420.P11672521466827454036` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221420 has offset 1).

The definition of A221420 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221420.P17230217038466603646

`ogf((4x-6x^2+x^3-2x^4+x^5)/(1-4x+3x^2+2x^4))`
-/

namespace A221420.P17230217038466603646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -6, 1, -2, 1] [1, -4, 3, 0, 2] n

end

end A221420.P17230217038466603646

namespace A221420

/-- `ogf((4x-6x^2+x^3-2x^4+x^5)/(1-4x+3x^2+2x^4))` -/
def P17230217038466603646.Spec : Prop :=
  ∀ n, P17230217038466603646.a n = A221420 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17230217038466603646.correct : P17230217038466603646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221420, Nat.add_sub_cancel, A221420.P17230217038466603646.a, A221420.P11672521466827454036.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A221420

/-! ## A221420.P11672521466827454036

`4*a(n-1)-3*a(n-2)-2*a(n-4)` with `a(0)=0, a(1)=4, a(2)=10, a(3)=29, a(4)=84, a(5)=242`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221420

/-- `4*a(n-1)-3*a(n-2)-2*a(n-4)` -/
def P11672521466827454036.Spec : Prop :=
  ∀ n, P11672521466827454036.a n = A221420 (n + 1)

theorem P11672521466827454036.correct : P11672521466827454036.Spec := by
  intro n
  simp only [A221420, Nat.add_sub_cancel]

end A221420

/-! ## A221420.P16223099525374853212

`A221419(∑[n+1]+2)`
-/

namespace A221420.P16223099525374853212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221420.P16223099525374853212

namespace A221420

/-- `A221419(∑[n+1]+2)` -/
def P16223099525374853212.Spec : Prop :=
  ∀ n, P16223099525374853212.a n = A221420 (n + 1)

end A221420

/-! ## A221420.P11185874592394489930

`record[A221419(A256910(n+1)+2)]`
-/

namespace A221420.P11185874592394489930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (A256910 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221420.P11185874592394489930

namespace A221420

/-- `record[A221419(A256910(n+1)+2)]` -/
def P11185874592394489930.Spec : Prop :=
  ∀ n, P11185874592394489930.a n = A221420 (n + 1)

end A221420

/-! ## A221420.P2083244450062382215

`record[A129184(n+1)*A221419(n+4)]`
-/

namespace A221420.P2083244450062382215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129184 (n + 1) * A221419 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221420.P2083244450062382215

namespace A221420

/-- `record[A129184(n+1)*A221419(n+4)]` -/
def P2083244450062382215.Spec : Prop :=
  ∀ n, P2083244450062382215.a n = A221420 (n + 1)

end A221420

/-!
# A221421: Number of 3Xn arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221421, there is no canonical definition to state claims against.
-/

/-! ## A221421.P4001904435279022473

`A221419((∑[n+2]+4)^(n%2))`
-/

namespace A221421.P4001904435279022473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 ((∑ j ∈ Finset.range (n + 1), f1 j + 4) ^ (n % 2))

end

end A221421.P4001904435279022473

/-! ## A221421.P1448176077087258881

`A221419(∑[n+2]+4)`
-/

namespace A221421.P1448176077087258881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221421.P1448176077087258881

/-!
# A221422: Number of 4Xn arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221422, there is no canonical definition to state claims against.
-/

/-! ## A221422.P3041374955377314794

`A221419(A141214(n)+7)`
-/

namespace A221422.P3041374955377314794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (A141214 n + 7).toNat

end

end A221422.P3041374955377314794

/-!
# A221423: Number of 5 X n arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221423, there is no canonical definition to state claims against.
-/

/-! ## A221423.P8680860426960429140

`A221419(A167499(n+3))`
-/

namespace A221423.P8680860426960429140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (A167499 (n + 3)).toNat

end

end A221423.P8680860426960429140

/-!
# A221424: Number of 6Xn arrays of occupancy after each element stays put or moves to some horizontal or antidiagonal neighbor, with every occupancy equal to zero or two.

The programs for A221424, there is no canonical definition to state claims against.
-/

/-! ## A221424.P15374243329528525756

`A221419(A056115(n)+21)`
-/

namespace A221424.P15374243329528525756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (A056115 n + 21).toNat

end

end A221424.P15374243329528525756

/-! ## A221424.P14446227962998749126

`record[A221419(lt[3, A256910(n)])]`
-/

namespace A221424.P14446227962998749126
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221419 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221424.P14446227962998749126

/-!
# A221425: Number of n X 2 arrays of occupancy after each element moves to some horizontal or vertical neighbor, without consecutive moves in the same direction.

The programs for A221425, the canonical program `A221425.P2851329177856921453` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221425 has offset 1).

The definition of A221425 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221425.P2851329177856921453

`ogf((1+5x-5x^3+x^4)/(1-4x-6x^2+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221425

/-- `ogf((1+5x-5x^3+x^4)/(1-4x-6x^2+5x^4-x^5))` -/
def P2851329177856921453.Spec : Prop :=
  ∀ n, P2851329177856921453.a n = A221425 (n + 1)

theorem P2851329177856921453.correct : P2851329177856921453.Spec := by
  intro n
  simp only [A221425, Nat.add_sub_cancel]

end A221425

/-! ## A221425.P5440437940324308286

`A221429(∑[n+1]+2)`
-/

namespace A221425.P5440437940324308286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221425.P5440437940324308286

namespace A221425

/-- `A221429(∑[n+1]+2)` -/
def P5440437940324308286.Spec : Prop :=
  ∀ n, P5440437940324308286.a n = A221425 (n + 1)

end A221425

/-! ## A221425.P3583085127459452063

`record[A221429(eq[2, A178522(n)])]`
-/

namespace A221425.P3583085127459452063
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178522 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221425.P3583085127459452063

namespace A221425

/-- `record[A221429(eq[2, A178522(n)])]` -/
def P3583085127459452063.Spec : Prop :=
  ∀ n, P3583085127459452063.a n = A221425 (n + 1)

end A221425

/-! ## A221425.P14218311680240196370

`record[A221429(A292588(n+1)+1)]`
-/

namespace A221425.P14218311680240196370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A292588 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221425.P14218311680240196370

namespace A221425

/-- `record[A221429(A292588(n+1)+1)]` -/
def P14218311680240196370.Spec : Prop :=
  ∀ n, P14218311680240196370.a n = A221425 (n + 1)

end A221425

/-! ## A221425.P3670143758411837349

`record[A221429(A117142(n+1)+2)]`
-/

namespace A221425.P3670143758411837349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A117142 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221425.P3670143758411837349

namespace A221425

/-- `record[A221429(A117142(n+1)+2)]` -/
def P3670143758411837349.Spec : Prop :=
  ∀ n, P3670143758411837349.a n = A221425 (n + 1)

end A221425

/-!
# A221426: Number of n X 3 arrays of occupancy after each element moves to some horizontal or vertical neighbor, without consecutive moves in the same direction.

The programs for A221426, there is no canonical definition to state claims against.
-/

/-! ## A221426.P9442203466430220458

`A221429(∑[n+2]+4)`
-/

namespace A221426.P9442203466430220458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221426.P9442203466430220458

/-! ## A221426.P18047461680158916890

`record[A221429(A259604(n+1)+3)]`
-/

namespace A221426.P18047461680158916890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A259604 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221426.P18047461680158916890

/-!
# A221427: Number of nX4 arrays of occupancy after each element moves to some horizontal or vertical neighbor, without consecutive moves in the same direction.

The programs for A221427, there is no canonical definition to state claims against.
-/

/-! ## A221427.P15648941685878599811

`A221429(A374004(n+1))`
-/

namespace A221427.P15648941685878599811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A374004 (n + 1)).toNat

end

end A221427.P15648941685878599811

/-! ## A221427.P17440346041960709036

`A221429(A141214(n+1))`
-/

namespace A221427.P17440346041960709036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A141214 (n + 1)).toNat

end

end A221427.P17440346041960709036

/-!
# A221428: Number of nX5 arrays of occupancy after each element moves to some horizontal or vertical neighbor, without consecutive moves in the same direction.

The programs for A221428, there is no canonical definition to state claims against.
-/

/-! ## A221428.P8641496414400325916

`A221429(A374005(n+1))`
-/

namespace A221428.P8641496414400325916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221429 (A374005 (n + 1)).toNat

end

end A221428.P8641496414400325916

/-!
# A221429: T(n,k)=Number of nXk arrays of occupancy after each element moves to some horizontal or vertical neighbor, without consecutive moves in the same direction.

The programs for A221429, there is no canonical definition to state claims against.
-/

/-! ## A221429.P15854960736431728326

`A017765(A000032(n))%A218372(n+1)`
-/

namespace A221429.P15854960736431728326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017765 (A000032 n).toNat) (A218372 (n + 1))

end

end A221429.P15854960736431728326

/-! ## A221429.P9103452823570185283

`A084899(A201646(n+1)%A002024(n+1))`
-/

namespace A221429.P9103452823570185283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084899 (Int.tmod (A201646 (n + 1)) (A002024 (n + 1))).toNat

end

end A221429.P9103452823570185283

/-!
# A221430: Number of nX2 arrays of occupancy after each element moves to some king-move neighbor, without consecutive moves in the same direction.

The programs for A221430, there is no canonical definition to state claims against.
-/

/-! ## A221430.P16752161206867075917

`A221432(∑[n+1]+2)`
-/

namespace A221430.P16752161206867075917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221432 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221430.P16752161206867075917

/-! ## A221430.P12128479776616111615

`record[A221432(A292588(n+1)+1)]`
-/

namespace A221430.P12128479776616111615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221432 (A292588 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221430.P12128479776616111615

/-! ## A221430.P12894888475920086832

`record[A010054(n)*A221432(n+2)]`
-/

namespace A221430.P12894888475920086832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A221432 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221430.P12894888475920086832

/-! ## A221430.P48527235004934395

`record[A221432(n+2)/A176642(n)]`
-/

namespace A221430.P48527235004934395
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221432 (n + 2) : ℚ) / (A176642 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221430.P48527235004934395

/-!
# A221431: Number of nX3 arrays of occupancy after each element moves to some king-move neighbor, without consecutive moves in the same direction.

The programs for A221431, there is no canonical definition to state claims against.
-/

/-! ## A221431.P2232706517798819051

`A221432(∑[n+2]+4)`
-/

namespace A221431.P2232706517798819051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221432 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221431.P2232706517798819051

/-!
# A221433: Number of nX3 1..(max n,3) arrays with each row and column having unrepeated values.

The programs for A221433, there is no canonical definition to state claims against.
-/

/-! ## A221433.P12659516838125330777

`A221438(A167614(n+1))`
-/

namespace A221433.P12659516838125330777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (A167614 (n + 1)).toNat

end

end A221433.P12659516838125330777

/-!
# A221434: Number of n X 4 1..(max n,4) arrays with each row and column having unrepeated values.

The programs for A221434, there is no canonical definition to state claims against.
-/

/-! ## A221434.P14254934982801658584

`A221438(A374004(n+1))`
-/

namespace A221434.P14254934982801658584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (A374004 (n + 1)).toNat

end

end A221434.P14254934982801658584

/-! ## A221434.P16943927989354111418

`A221438(A141214(n+1))`
-/

namespace A221434.P16943927989354111418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (A141214 (n + 1)).toNat

end

end A221434.P16943927989354111418

/-!
# A221435: Number of nX5 1..(max n,5) arrays with each row and column having unrepeated values.

The programs for A221435, there is no canonical definition to state claims against.
-/

/-! ## A221435.P1314544247707507279

`A221438(A374005(n+1))`
-/

namespace A221435.P1314544247707507279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (A374005 (n + 1)).toNat

end

end A221435.P1314544247707507279

/-!
# A221436: Number of nX6 1..(max n,6) arrays with each row and column having unrepeated values.

The programs for A221436, there is no canonical definition to state claims against.
-/

/-! ## A221436.P262657443132251354

`A221438(∑[n+5]+16)`
-/

namespace A221436.P262657443132251354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A221436.P262657443132251354

/-!
# A221437: Number of nX7 1..(max n,7) arrays with each row and column having unrepeated values.

The programs for A221437, there is no canonical definition to state claims against.
-/

/-! ## A221437.P4002406543736859898

`A221438(A374008(n+1))`
-/

namespace A221437.P4002406543736859898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221438 (A374008 (n + 1)).toNat

end

end A221437.P4002406543736859898

/-!
# A221438: T(n,k) is the number of n X k 1..(max n,k) arrays with each row and column having unrepeated values.

The programs for A221438, there is no canonical definition to state claims against.
-/

/-! ## A221438.P14975763584268197687

`gcd(record[A151878(n)], A334518(n+1))`
-/

namespace A221438.P14975763584268197687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A334518 (n + 1))

end

end A221438.P14975763584268197687

/-! ## A221438.P3997232838636562684

`A331886(n)!*A130478(A129455(n))`
-/

namespace A221438.P3997232838636562684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A331886 n).toNat : ℤ) * A130478 (A129455 n).toNat

end

end A221438.P3997232838636562684

/-! ## A221438.P13008264902056950573

`A249027(A351870(n)+A141294(n+1))`
-/

namespace A221438.P13008264902056950573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249027 (A351870 n + A141294 (n + 1)).toNat

end

end A221438.P13008264902056950573

/-! ## A221438.P56601340952269482

`A264954(A351870(n)+A141294(n+1))`
-/

namespace A221438.P56601340952269482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264954 (A351870 n + A141294 (n + 1)).toNat

end

end A221438.P56601340952269482

/-! ## A221438.P8351266671646820942

`gcd(A054479(A129455(n)), A091441(n+1))`
-/

namespace A221438.P8351266671646820942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A054479 (A129455 n).toNat) (A091441 (n + 1))

end

end A221438.P8351266671646820942

/-!
# A221439: Number of n X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221439, there is no canonical definition to state claims against.
-/

/-! ## A221439.P3898450724004905216

`A221446(∑[4*n]+1)`
-/

namespace A221439.P3898450724004905216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221439.P3898450724004905216

/-! ## A221439.P9361259298971814081

`record[A003982(n)*A221446(n+1)]`
-/

namespace A221439.P9361259298971814081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A221446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221439.P9361259298971814081

/-! ## A221439.P13480290410938662791

`record[gcd(A003987(n), A221446(n+1))]`
-/

namespace A221439.P13480290410938662791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A221446 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221439.P13480290410938662791

/-!
# A221440: Number of n X 2 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221440, the canonical program `A221440.P11931177665011639077` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221440 has offset 1).

The definition of A221440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 189 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221440.P16460325039541305151

`ogf((3+x^2)/(1-3x-x^2-x^3))`
-/

namespace A221440.P16460325039541305151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 1] [1, -3, -1, -1] n

end

end A221440.P16460325039541305151

namespace A221440

/-- `ogf((3+x^2)/(1-3x-x^2-x^3))` -/
def P16460325039541305151.Spec : Prop :=
  ∀ n, P16460325039541305151.a n = A221440 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16460325039541305151.correct : P16460325039541305151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221440, Nat.add_sub_cancel, A221440.P16460325039541305151.a, A221440.P11931177665011639077.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221440

/-! ## A221440.P14706929896982894124

`3*a(n-1)+a(n-2)+a(n-3)` with `a(0)=3, a(1)=9, a(2)=31`
-/

namespace A221440.P14706929896982894124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 9, 31] fun n a =>
  3 * a (n - 1) + a (n - 2) + a (n - 3)

end

end A221440.P14706929896982894124

namespace A221440

/-- `3*a(n-1)+a(n-2)+a(n-3)` -/
def P14706929896982894124.Spec : Prop :=
  ∀ n, (P14706929896982894124.a n : ℤ) = A221440 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14706929896982894124.correct : P14706929896982894124.Spec := by
  intro n
  simp only [A221440, Nat.add_sub_cancel, A221440.P14706929896982894124.a, A221440.P11931177665011639077.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A221440

/-! ## A221440.P11931177665011639077

`3*a(n-1)+a(n-2)+a(n-3)` with `a(0)=3, a(1)=9, a(2)=31`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221440

/-- `3*a(n-1)+a(n-2)+a(n-3)` -/
def P11931177665011639077.Spec : Prop :=
  ∀ n, (P11931177665011639077.a n : ℤ) = A221440 (n + 1)

theorem P11931177665011639077.correct : P11931177665011639077.Spec := by
  intro n
  simp only [A221440, Nat.add_sub_cancel]

end A221440

/-! ## A221440.P10416968890145475761

`A000213(2*n+3)`
-/

namespace A221440.P10416968890145475761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (2 * n + 3)

end

end A221440.P10416968890145475761

namespace A221440

/-- `A000213(2*n+3)` -/
def P10416968890145475761.Spec : Prop :=
  ∀ n, P10416968890145475761.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P11926326963031810290

`A045794(3*n+4)`
-/

namespace A221440.P11926326963031810290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045794 (3 * n + 4)

end

end A221440.P11926326963031810290

namespace A221440

/-- `A045794(3*n+4)` -/
def P11926326963031810290.Spec : Prop :=
  ∀ n, P11926326963031810290.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11926326963031810290.correct : P11926326963031810290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P11926326963031810290.a, A221440.P11931177665011639077.a] [A045794, A045794.P10600491498430848618.a]

end A221440

/-! ## A221440.P6423825045119331331

`A065678(3*n+5)`
-/

namespace A221440.P6423825045119331331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065678 (3 * n + 5)

end

end A221440.P6423825045119331331

namespace A221440

/-- `A065678(3*n+5)` -/
def P6423825045119331331.Spec : Prop :=
  ∀ n, P6423825045119331331.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P14378386028223707930

`A288465(Δ[n²])-1`
-/

namespace A221440.P14378386028223707930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288465 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A221440.P14378386028223707930

namespace A221440

/-- `A288465(Δ[n²])-1` -/
def P14378386028223707930.Spec : Prop :=
  ∀ n, P14378386028223707930.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14378386028223707930.correct : P14378386028223707930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P14378386028223707930.f1, A221440.P14378386028223707930.a, A221440.P11931177665011639077.a] [A288465, A288465.P10766072589659846593.a]

end A221440

/-! ## A221440.P14821481207292434692

`A054668(2*(n+1))+1`
-/

namespace A221440.P14821481207292434692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054668 (2 * (n + 1)) + 1

end

end A221440.P14821481207292434692

namespace A221440

/-- `A054668(2*(n+1))+1` -/
def P14821481207292434692.Spec : Prop :=
  ∀ n, P14821481207292434692.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14821481207292434692.correct : P14821481207292434692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P14821481207292434692.a, A221440.P11931177665011639077.a] [A054668, A054668.P2809592471669321277.a]

end A221440

/-! ## A221440.P12683936394003699942

`∑[A196700(2*(n+1))]+1`
-/

namespace A221440.P12683936394003699942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196700 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A221440.P12683936394003699942

namespace A221440

/-- `∑[A196700(2*(n+1))]+1` -/
def P12683936394003699942.Spec : Prop :=
  ∀ n, P12683936394003699942.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12683936394003699942.correct : P12683936394003699942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P12683936394003699942.f1, A221440.P12683936394003699942.a, A221440.P11931177665011639077.a] [A196700, A196700.P11630074786642753787.a]

end A221440

/-! ## A221440.P2212867936947764768

`2*A008937(2*n+1)+1`
-/

namespace A221440.P2212867936947764768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008937 (2 * n + 1) + 1

end

end A221440.P2212867936947764768

namespace A221440

/-- `2*A008937(2*n+1)+1` -/
def P2212867936947764768.Spec : Prop :=
  ∀ n, P2212867936947764768.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2212867936947764768.correct : P2212867936947764768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P2212867936947764768.a, A221440.P11931177665011639077.a] [A008937, A008937.P15076862289702076287.a]

end A221440

/-! ## A221440.P402596135292486560

`A113300(n+2)-A113300(n)`
-/

namespace A221440.P402596135292486560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113300 (n + 2) - A113300 n

end

end A221440.P402596135292486560

namespace A221440

/-- `A113300(n+2)-A113300(n)` -/
def P402596135292486560.Spec : Prop :=
  ∀ n, P402596135292486560.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P402596135292486560.correct : P402596135292486560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P402596135292486560.a, A221440.P11931177665011639077.a] [A113300, A113300.P5991573924320681842.a]

end A221440

/-! ## A221440.P11303856240361445964

`record[A078042(n)-A078042(n+1)]`
-/

namespace A221440.P11303856240361445964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078042 n - A078042 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221440.P11303856240361445964

namespace A221440

/-- `record[A078042(n)-A078042(n+1)]` -/
def P11303856240361445964.Spec : Prop :=
  ∀ n, P11303856240361445964.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P9506656215858669523

`A099463(n+1)+A099463(n+2)`
-/

namespace A221440.P9506656215858669523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099463 (n + 1) + A099463 (n + 2)

end

end A221440.P9506656215858669523

namespace A221440

/-- `A099463(n+1)+A099463(n+2)` -/
def P9506656215858669523.Spec : Prop :=
  ∀ n, P9506656215858669523.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9506656215858669523.correct : P9506656215858669523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P9506656215858669523.a, A221440.P11931177665011639077.a] [A099463, A099463.P14277499439505614140.a]

end A221440

/-! ## A221440.P11591476921322527477

`A047081(2*n+1)+A047081(2*n)`
-/

namespace A221440.P11591476921322527477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047081 (2 * n + 1) + A047081 (2 * n)

end

end A221440.P11591476921322527477

namespace A221440

/-- `A047081(2*n+1)+A047081(2*n)` -/
def P11591476921322527477.Spec : Prop :=
  ∀ n, P11591476921322527477.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P2801590188908435198

`A145027(2*(n+1))+A001590(2*n)`
-/

namespace A221440.P2801590188908435198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145027 (2 * (n + 1)) + A001590 (2 * n)

end

end A221440.P2801590188908435198

namespace A221440

/-- `A145027(2*(n+1))+A001590(2*n)` -/
def P2801590188908435198.Spec : Prop :=
  ∀ n, P2801590188908435198.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P18388607713285183154

`A214727(2*n)+A100683(2*(n+1))`
-/

namespace A221440.P18388607713285183154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 (2 * n) + A100683 (2 * (n + 1))

end

end A221440.P18388607713285183154

namespace A221440

/-- `A214727(2*n)+A100683(2*(n+1))` -/
def P18388607713285183154.Spec : Prop :=
  ∀ n, P18388607713285183154.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P14449604010656296526

`A078042(2*n)-A078042(2*n+1)`
-/

namespace A221440.P14449604010656296526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078042 (2 * n) - A078042 (2 * n + 1)

end

end A221440.P14449604010656296526

namespace A221440

/-- `A078042(2*n)-A078042(2*n+1)` -/
def P14449604010656296526.Spec : Prop :=
  ∀ n, P14449604010656296526.a n = A221440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14449604010656296526.correct : P14449604010656296526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221440] [A221440.P14449604010656296526.a, A221440.P11931177665011639077.a] [A078042, A078042.P10218968583799044815.a]

end A221440

/-! ## A221440.P13699297978593996369

`A276658(2*n+3)+A000073(2*n)`
-/

namespace A221440.P13699297978593996369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276658 (2 * n + 3) + A000073 (2 * n)

end

end A221440.P13699297978593996369

namespace A221440

/-- `A276658(2*n+3)+A000073(2*n)` -/
def P13699297978593996369.Spec : Prop :=
  ∀ n, P13699297978593996369.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P17770597458276349200

`A007486(2*(n+1))+A000073(2*n+1)`
-/

namespace A221440.P17770597458276349200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007486 (2 * (n + 1)) + A000073 (2 * n + 1)

end

end A221440.P17770597458276349200

namespace A221440

/-- `A007486(2*(n+1))+A000073(2*n+1)` -/
def P17770597458276349200.Spec : Prop :=
  ∀ n, P17770597458276349200.a n = A221440 (n + 1)

end A221440

/-! ## A221440.P4364634100770713845

`A100683(2*n+1)+A020992(2*(n+1))`
-/

namespace A221440.P4364634100770713845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100683 (2 * n + 1) + A020992 (2 * (n + 1))

end

end A221440.P4364634100770713845

namespace A221440

/-- `A100683(2*n+1)+A020992(2*(n+1))` -/
def P4364634100770713845.Spec : Prop :=
  ∀ n, P4364634100770713845.a n = A221440 (n + 1)

end A221440

/-!
# A221441: Number of n X 3 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221441, the canonical program `A221441.P912384353392743955` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221441 has offset 1).

The definition of A221441 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221441.P18275553077937016820

`ogf((5+8x+x^2)/(1-5x-11x^2-x^3))`
-/

namespace A221441.P18275553077937016820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 8, 1] [1, -5, -11, -1] n

end

end A221441.P18275553077937016820

namespace A221441

/-- `ogf((5+8x+x^2)/(1-5x-11x^2-x^3))` -/
def P18275553077937016820.Spec : Prop :=
  ∀ n, P18275553077937016820.a n = A221441 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18275553077937016820.correct : P18275553077937016820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221441, Nat.add_sub_cancel, A221441.P18275553077937016820.a, A221441.P912384353392743955.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221441

/-! ## A221441.P912384353392743955

`5*a(n-1)+11*a(n-2)+a(n-3)` with `a(0)=5, a(1)=33, a(2)=221`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221441

/-- `5*a(n-1)+11*a(n-2)+a(n-3)` -/
def P912384353392743955.Spec : Prop :=
  ∀ n, (P912384353392743955.a n : ℤ) = A221441 (n + 1)

theorem P912384353392743955.correct : P912384353392743955.Spec := by
  intro n
  simp only [A221441, Nat.add_sub_cancel]

end A221441

/-! ## A221441.P3625443392258159080

`A221446(∑[n+3]+1)`
-/

namespace A221441.P3625443392258159080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221441.P3625443392258159080

namespace A221441

/-- `A221446(∑[n+3]+1)` -/
def P3625443392258159080.Spec : Prop :=
  ∀ n, P3625443392258159080.a n = A221441 (n + 1)

end A221441

/-!
# A221442: Number of n X 4 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221442, there is no canonical definition to state claims against.
-/

/-! ## A221442.P3524748999213110890

`ogf((9+36x+34x^2-12x^3-11x^4-8x^5)/(1-9x-42x^2-34x^3+21x^4+11x^5+4x^6))`
-/

namespace A221442.P3524748999213110890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 36, 34, -12, -11, -8] [1, -9, -42, -34, 21, 11, 4] n

end

end A221442.P3524748999213110890

/-! ## A221442.P1367814696319277485

`A221446(A141214(n+1))`
-/

namespace A221442.P1367814696319277485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A141214 (n + 1)).toNat

end

end A221442.P1367814696319277485

/-!
# A221443: Number of n X 5 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221443, there is no canonical definition to state claims against.
-/

/-! ## A221443.P9885441387229771302

`A221446(A056115(n)+11)`
-/

namespace A221443.P9885441387229771302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A056115 n + 11).toNat

end

end A221443.P9885441387229771302

/-!
# A221444: Number of n X 6 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221444, there is no canonical definition to state claims against.
-/

/-! ## A221444.P9347803951896542227

`A221446(A052905(n+3))`
-/

namespace A221444.P9347803951896542227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A052905 (n + 3)).toNat

end

end A221444.P9347803951896542227

/-!
# A221445: Number of n X 7 binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221445, there is no canonical definition to state claims against.
-/

/-! ## A221445.P12708704324920354006

`A221446(A055999(n+4))`
-/

namespace A221445.P12708704324920354006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A055999 (n + 4)).toNat

end

end A221445.P12708704324920354006

/-!
# A221447: Number of 2 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221447, the canonical program `A221447.P7985254149814438783` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221447 has offset 1).

The definition of A221447 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 177 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221447.P7985254149814438783

`ogf((1+6x+5x^2+4x^3-x^4-2x^5-x^6)/(1-3x-x^2-5x^3-x^4-x^5+x^6+x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221447

/-- `ogf((1+6x+5x^2+4x^3-x^4-2x^5-x^6)/(1-3x-x^2-5x^3-x^4-x^5+x^6+x^7))` -/
def P7985254149814438783.Spec : Prop :=
  ∀ n, P7985254149814438783.a n = A221447 (n + 1)

theorem P7985254149814438783.correct : P7985254149814438783.Spec := by
  intro n
  simp only [A221447, Nat.add_sub_cancel]

end A221447

/-! ## A221447.P502119989766047997

`A221446(∑[n+1]+2)`
-/

namespace A221447.P502119989766047997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221447.P502119989766047997

namespace A221447

/-- `A221446(∑[n+1]+2)` -/
def P502119989766047997.Spec : Prop :=
  ∀ n, P502119989766047997.a n = A221447 (n + 1)

end A221447

/-! ## A221447.P9831895439094081780

`record[ratio[A221446(A080036(n))]]`
-/

namespace A221447.P9831895439094081780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221447.P9831895439094081780

namespace A221447

/-- `record[ratio[A221446(A080036(n))]]` -/
def P9831895439094081780.Spec : Prop :=
  ∀ n, P9831895439094081780.a n = (A221447 (n + 1) : ℚ)

end A221447

/-! ## A221447.P8472331034872970901

`record[A221446(A249725(2*(n+1)))]`
-/

namespace A221447.P8472331034872970901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A249725 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221447.P8472331034872970901

namespace A221447

/-- `record[A221446(A249725(2*(n+1)))]` -/
def P8472331034872970901.Spec : Prop :=
  ∀ n, P8472331034872970901.a n = A221447 (n + 1)

end A221447

/-! ## A221447.P8242649045664455060

`record[gcd(A098825(n), A221446(n+1))]`
-/

namespace A221447.P8242649045664455060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A098825 n) (A221446 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221447.P8242649045664455060

namespace A221447

/-- `record[gcd(A098825(n), A221446(n+1))]` -/
def P8242649045664455060.Spec : Prop :=
  ∀ n, (P8242649045664455060.a n : ℤ) = A221447 (n + 1)

end A221447

/-!
# A221448: Number of 3 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221448, there is no canonical definition to state claims against.
-/

/-! ## A221448.P1212038290831131779

`A221446(∑[n+2]+4)`
-/

namespace A221448.P1212038290831131779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221448.P1212038290831131779

/-!
# A221449: Number of 4 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221449, there is no canonical definition to state claims against.
-/

/-! ## A221449.P5809992553208980355

`A221446(A141214(n)+7)`
-/

namespace A221449.P5809992553208980355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A141214 n + 7).toNat

end

end A221449.P5809992553208980355

/-!
# A221450: Number of 5 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221450, there is no canonical definition to state claims against.
-/

/-! ## A221450.P10659026243671091143

`A221446(A167499(n+3))`
-/

namespace A221450.P10659026243671091143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A167499 (n + 3)).toNat

end

end A221450.P10659026243671091143

/-!
# A221451: Number of 6 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221451, there is no canonical definition to state claims against.
-/

/-! ## A221451.P10646118904578094006

`A221446(A166136(n+4))`
-/

namespace A221451.P10646118904578094006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (A166136 (n + 4)).toNat

end

end A221451.P10646118904578094006

/-!
# A221452: Number of 7 X n binary arrays with every 0 a horizontal or antidiagonal neighbor to some 1.

The programs for A221452, there is no canonical definition to state claims against.
-/

/-! ## A221452.P9415713291963348251

`A221446(eq[11, A066657(n)])`
-/

namespace A221452.P9415713291963348251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221446 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A221452.P9415713291963348251

/-!
# A221453: Number of 0..n arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..n order.

The programs for A221453, there is no canonical definition to state claims against.
-/

/-! ## A221453.P7070901941009706254

`A221459(2*n²+1)`
-/

namespace A221453.P7070901941009706254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (2 * n ^ 2 + 1)

end

end A221453.P7070901941009706254

/-! ## A221453.P11497489993547234568

`A176745(A052829(n))`
-/

namespace A221453.P11497489993547234568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176745 (A052829 n).toNat

end

end A221453.P11497489993547234568

/-!
# A221454: Number of 0..3 arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..3 order.

The programs for A221454, the canonical program `A221454.P815868609281134209` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221454 has offset 1).

The definition of A221454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221454.P15320493074051878770

`ogf((x-2x^2-2x^3)/(1-4x-x^2+6x^3+3x^4))`
-/

namespace A221454.P15320493074051878770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, -2] [1, -4, -1, 6, 3] n

end

end A221454.P15320493074051878770

namespace A221454

/-- `ogf((x-2x^2-2x^3)/(1-4x-x^2+6x^3+3x^4))` -/
def P15320493074051878770.Spec : Prop :=
  ∀ n, P15320493074051878770.a n = A221454 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15320493074051878770.correct : P15320493074051878770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221454, Nat.add_sub_cancel, A221454.P15320493074051878770.a, A221454.P815868609281134209.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221454

/-! ## A221454.P15172025569165480185

`4*a(n-1)+a(n-2)-6*a(n-3)-3*a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7`
-/

namespace A221454.P15172025569165480185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 7] fun n a =>
  4 * a (n - 1) + a (n - 2) - 6 * a (n - 3) - 3 * a (n - 4)

end

end A221454.P15172025569165480185

namespace A221454

/-- `4*a(n-1)+a(n-2)-6*a(n-3)-3*a(n-4)` -/
def P15172025569165480185.Spec : Prop :=
  ∀ n, P15172025569165480185.a n = A221454 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15172025569165480185.correct : P15172025569165480185.Spec := by
  intro n
  simp only [A221454, Nat.add_sub_cancel, A221454.P15172025569165480185.a, A221454.P815868609281134209.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A221454

/-! ## A221454.P815868609281134209

`4*a(n-1)+a(n-2)-6*a(n-3)-3*a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221454

/-- `4*a(n-1)+a(n-2)-6*a(n-3)-3*a(n-4)` -/
def P815868609281134209.Spec : Prop :=
  ∀ n, P815868609281134209.a n = A221454 (n + 1)

theorem P815868609281134209.correct : P815868609281134209.Spec := by
  intro n
  simp only [A221454, Nat.add_sub_cancel]

end A221454

/-! ## A221454.P4808220858153368631

`3*(a(n-1)+a(n-2))-A000045(n)` with `a(0)=0, a(1)=1`
-/

namespace A221454.P4808220858153368631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * (a (n - 1) + a (n - 2)) - A000045 n

end

end A221454.P4808220858153368631

namespace A221454

/-- `3*(a(n-1)+a(n-2))-A000045(n)` -/
def P4808220858153368631.Spec : Prop :=
  ∀ n, P4808220858153368631.a n = A221454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4808220858153368631.correct : P4808220858153368631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221454] [A221454.P4808220858153368631.a, A221454.P815868609281134209.a] [A000045, A000045.P11838749114346432762.a]

end A221454

/-! ## A221454.P15756739962659305268

`(A030195(n)+A000045(n))/2`
-/

namespace A221454.P15756739962659305268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030195 n + A000045 n : ℚ) / 2

end

end A221454.P15756739962659305268

namespace A221454

/-- `(A030195(n)+A000045(n))/2` -/
def P15756739962659305268.Spec : Prop :=
  ∀ n, P15756739962659305268.a n = (A221454 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15756739962659305268.correct : P15756739962659305268.Spec := by
  sequence_tactic Tactics.window7_closers_references [A221454] [A221454.P15756739962659305268.a, A221454.P815868609281134209.a] [A000045, A000045.P11838749114346432762.a, A030195, A030195.P14060356971139714760.a]

end A221454

/-! ## A221454.P11628142336114984069

`A221459(∑[n+3]+1)`
-/

namespace A221454.P11628142336114984069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221454.P11628142336114984069

namespace A221454

/-- `A221459(∑[n+3]+1)` -/
def P11628142336114984069.Spec : Prop :=
  ∀ n, P11628142336114984069.a n = A221454 (n + 1)

end A221454

/-! ## A221454.P6590987320095984875

`record[A221459(A347633(n+1))]`
-/

namespace A221454.P6590987320095984875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A347633 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221454.P6590987320095984875

namespace A221454

/-- `record[A221459(A347633(n+1))]` -/
def P6590987320095984875.Spec : Prop :=
  ∀ n, P6590987320095984875.a n = A221454 (n + 1)

end A221454

/-! ## A221454.P18244431728046147423

`record[A010054(n+3)*A221459(n+1)]`
-/

namespace A221454.P18244431728046147423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 3) * A221459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221454.P18244431728046147423

namespace A221454

/-- `record[A010054(n+3)*A221459(n+1)]` -/
def P18244431728046147423.Spec : Prop :=
  ∀ n, P18244431728046147423.a n = A221454 (n + 1)

end A221454

/-! ## A221454.P15254387529498179162

`record[A221459(A034856(A286558(n)))]`
-/

namespace A221454.P15254387529498179162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A034856 (A286558 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221454.P15254387529498179162

namespace A221454

/-- `record[A221459(A034856(A286558(n)))]` -/
def P15254387529498179162.Spec : Prop :=
  ∀ n, P15254387529498179162.a n = A221454 (n + 1)

end A221454

/-!
# A221455: Number of 0..4 arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..4 order.

The programs for A221455, the canonical program `A221455.P17295645353722886016` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221455 has offset 1).

The definition of A221455 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221455.P17295645353722886016

`ogf((x-5x^2+10x^4+5x^5)/(1-7x+7x^2+20x^3-10x^4-24x^5-8x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221455

/-- `ogf((x-5x^2+10x^4+5x^5)/(1-7x+7x^2+20x^3-10x^4-24x^5-8x^6))` -/
def P17295645353722886016.Spec : Prop :=
  ∀ n, P17295645353722886016.a n = A221455 (n + 1)

theorem P17295645353722886016.correct : P17295645353722886016.Spec := by
  intro n
  simp only [A221455, Nat.add_sub_cancel]

end A221455

/-! ## A221455.P9648345496213643961

`A221459(∑[n+4]+3)`
-/

namespace A221455.P9648345496213643961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A221455.P9648345496213643961

namespace A221455

/-- `A221459(∑[n+4]+3)` -/
def P9648345496213643961.Spec : Prop :=
  ∀ n, P9648345496213643961.a n = A221455 (n + 1)

end A221455

/-! ## A221455.P5543162847096409859

`record[A221459(A027379(n))]`
-/

namespace A221455.P5543162847096409859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A027379 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221455.P5543162847096409859

namespace A221455

/-- `record[A221459(A027379(n))]` -/
def P5543162847096409859.Spec : Prop :=
  ∀ n, P5543162847096409859.a n = A221455 (n + 1)

end A221455

/-! ## A221455.P4263802951381796929

`record[A221459(abs(A046691(n))+1)]`
-/

namespace A221455.P4263802951381796929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (|A046691 n| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221455.P4263802951381796929

namespace A221455

/-- `record[A221459(abs(A046691(n))+1)]` -/
def P4263802951381796929.Spec : Prop :=
  ∀ n, P4263802951381796929.a n = A221455 (n + 1)

end A221455

/-! ## A221455.P16259065755193807405

`record[A221459(A028310(C(n+3, 2)-3))]`
-/

namespace A221455.P16259065755193807405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A028310 (Nat.choose (n + 3) 2 - 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221455.P16259065755193807405

namespace A221455

/-- `record[A221459(A028310(C(n+3, 2)-3))]` -/
def P16259065755193807405.Spec : Prop :=
  ∀ n, P16259065755193807405.a n = A221455 (n + 1)

end A221455

/-! ## A221455.P2905913671641649442

`record[A221459(n+1)/A208761(n+5)]`
-/

namespace A221455.P2905913671641649442
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221459 (n + 1) : ℚ) / (A208761 (n + 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221455.P2905913671641649442

namespace A221455

/-- `record[A221459(n+1)/A208761(n+5)]` -/
def P2905913671641649442.Spec : Prop :=
  ∀ n, P2905913671641649442.a n = (A221455 (n + 1) : ℚ)

end A221455

/-!
# A221456: Number of 0..5 arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..5 order.

The programs for A221456, the canonical program `A221456.P2750603920449324166` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221456 has offset 1).

The definition of A221456 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221456.P2750603920449324166

`ogf((x-9x^2+15x^3+29x^4-33x^5-57x^6-19x^7)/(1-11x+30x^2+21x^3-112x^4-63x^5+119x^6+120x^7+30x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221456

/-- `ogf((x-9x^2+15x^3+29x^4-33x^5-57x^6-19x^7)/(1-11x+30x^2+21x^3-112x^4-63x^5+119x^6+120x^7+30x^8))` -/
def P2750603920449324166.Spec : Prop :=
  ∀ n, P2750603920449324166.a n = A221456 (n + 1)

theorem P2750603920449324166.correct : P2750603920449324166.Spec := by
  intro n
  simp only [A221456, Nat.add_sub_cancel]

end A221456

/-! ## A221456.P1473354137060612530

`A221459(6+∑[5+n])`
-/

namespace A221456.P1473354137060612530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (6 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A221456.P1473354137060612530

namespace A221456

/-- `A221459(6+∑[5+n])` -/
def P1473354137060612530.Spec : Prop :=
  ∀ n, P1473354137060612530.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P12538488520656423234

`record[A221459(abs(A046691(n)))]`
-/

namespace A221456.P12538488520656423234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P12538488520656423234

namespace A221456

/-- `record[A221459(abs(A046691(n)))]` -/
def P12538488520656423234.Spec : Prop :=
  ∀ n, P12538488520656423234.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P4290267479856541469

`record[A221459(A052905(n)+1)]`
-/

namespace A221456.P4290267479856541469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A052905 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P4290267479856541469

namespace A221456

/-- `record[A221459(A052905(n)+1)]` -/
def P4290267479856541469.Spec : Prop :=
  ∀ n, P4290267479856541469.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P3952213039005274639

`record[A221459(A055999(n)+2)]`
-/

namespace A221456.P3952213039005274639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A055999 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P3952213039005274639

namespace A221456

/-- `record[A221459(A055999(n)+2)]` -/
def P3952213039005274639.Spec : Prop :=
  ∀ n, P3952213039005274639.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P2524935000104309085

`record[A221459(A027379(n+1)-1)]`
-/

namespace A221456.P2524935000104309085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A027379 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P2524935000104309085

namespace A221456

/-- `record[A221459(A027379(n+1)-1)]` -/
def P2524935000104309085.Spec : Prop :=
  ∀ n, P2524935000104309085.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P14246027242034699244

`record[A221459(A034856(n+2)-2)]`
-/

namespace A221456.P14246027242034699244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A034856 (n + 2) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P14246027242034699244

namespace A221456

/-- `record[A221459(A034856(n+2)-2)]` -/
def P14246027242034699244.Spec : Prop :=
  ∀ n, P14246027242034699244.a n = A221456 (n + 1)

end A221456

/-! ## A221456.P10426819700233989595

`record[A221459(record[A347633(n+1)]+n)]`
-/

namespace A221456.P10426819700233989595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347633 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221456.P10426819700233989595

namespace A221456

/-- `record[A221459(record[A347633(n+1)]+n)]` -/
def P10426819700233989595.Spec : Prop :=
  ∀ n, P10426819700233989595.a n = A221456 (n + 1)

end A221456

/-!
# A221457: Number of 0..6 arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..6 order.

The programs for A221457, there is no canonical definition to state claims against.
-/

/-! ## A221457.P16755974774624024295

`record[A221459(A052905(n))]`
-/

namespace A221457.P16755974774624024295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A052905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221457.P16755974774624024295

/-! ## A221457.P16701274398626239693

`A221459(A052905(3+n))`
-/

namespace A221457.P16701274398626239693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A052905 (3 + n)).toNat

end

end A221457.P16701274398626239693

/-! ## A221457.P8623443398095798716

`record[A221459(A055999(n)+1)]`
-/

namespace A221457.P8623443398095798716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A055999 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221457.P8623443398095798716

/-! ## A221457.P526574876827650365

`record[A221459(abs(1-A046691(n)))]`
-/

namespace A221457.P526574876827650365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 |1 - A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221457.P526574876827650365

/-! ## A221457.P243220416884191572

`record[A221459(A046691(n+1)-1)]`
-/

namespace A221457.P243220416884191572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A046691 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221457.P243220416884191572

/-! ## A221457.P604462913675974360

`record[A221459(A027379(n+1)-2)]`
-/

namespace A221457.P604462913675974360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A027379 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221457.P604462913675974360

/-!
# A221458: Number of 0..7 arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..7 order.

The programs for A221458, there is no canonical definition to state claims against.
-/

/-! ## A221458.P4416208776631824834

`A221459(A055999(n+4))`
-/

namespace A221458.P4416208776631824834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221459 (A055999 (n + 4)).toNat

end

end A221458.P4416208776631824834

/-!
# A221459: T(n,k)=Number of 0..k arrays of length n with each element unequal to at least one neighbor, with new values introduced in 0..k order.

The programs for A221459, there is no canonical definition to state claims against.
-/

/-! ## A221459.P740351217862393394

`A191228(A145111(n)²)`
-/

namespace A221459.P740351217862393394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191228 (A145111 n ^ 2).toNat

end

end A221459.P740351217862393394

/-! ## A221459.P13070798159210793349

`A331744(A290239(n))%A126885(n)`
-/

namespace A221459.P13070798159210793349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331744 (A290239 n).toNat) (A126885 n)

end

end A221459.P13070798159210793349

/-! ## A221459.P8079766068362787370

`A371165(A210964(3*n+2))%A059268(n)`
-/

namespace A221459.P8079766068362787370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A371165 (A210964 (3 * n + 2)).toNat) (A059268 n)

end

end A221459.P8079766068362787370

/-! ## A221459.P13419491674552217049

`A089614(A355721(n))`
-/

namespace A221459.P13419491674552217049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089614 (A355721 n).toNat

end

end A221459.P13419491674552217049

/-! ## A221459.P16843063886116527222

`A097866(A355257(n))`
-/

namespace A221459.P16843063886116527222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097866 (A355257 n).toNat

end

end A221459.P16843063886116527222

/-!
# A221460: Number of 0..n arrays of length n with each element unequal to at least one neighbor, starting with 0.

The programs for A221460, there is no canonical definition to state claims against.
-/

/-! ## A221460.P16117470072179446323

`A221463(∑[4*n]+1)`
-/

namespace A221460.P16117470072179446323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221463 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221460.P16117470072179446323

/-!
# A221461: Number of 0..6 arrays of length n with each element unequal to at least one neighbor, starting with 0.

The programs for A221461, the canonical program `A221461.P13067174962663004202` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221461 has offset 1).

The definition of A221461 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221461.P1014977364472860605

`6*a(n-1)+6*a(n-2)` with `a(0)=0, a(1)=6`
-/

namespace A221461.P1014977364472860605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n a =>
  6 * a (n - 1) + 6 * a (n - 2)

end

end A221461.P1014977364472860605

namespace A221461

/-- `6*a(n-1)+6*a(n-2)` -/
def P1014977364472860605.Spec : Prop :=
  ∀ n, (P1014977364472860605.a n : ℤ) = A221461 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1014977364472860605.correct : P1014977364472860605.Spec := by
  intro n
  simp only [A221461, Nat.add_sub_cancel, A221461.P1014977364472860605.a, A221461.P13067174962663004202.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A221461

/-! ## A221461.P17351320237216606215

`ogf(6x/(1-6x-6x^2))`
-/

namespace A221461.P17351320237216606215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -6, -6] n

end

end A221461.P17351320237216606215

namespace A221461

/-- `ogf(6x/(1-6x-6x^2))` -/
def P17351320237216606215.Spec : Prop :=
  ∀ n, P17351320237216606215.a n = A221461 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17351320237216606215.correct : P17351320237216606215.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221461, Nat.add_sub_cancel, A221461.P17351320237216606215.a, A221461.P13067174962663004202.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221461

/-! ## A221461.P13067174962663004202

`6*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221461

/-- `6*(a(n-1)+a(n-2))` -/
def P13067174962663004202.Spec : Prop :=
  ∀ n, (P13067174962663004202.a n : ℤ) = A221461 (n + 1)

theorem P13067174962663004202.correct : P13067174962663004202.Spec := by
  intro n
  simp only [A221461, Nat.add_sub_cancel]

end A221461

/-! ## A221461.P3902529549143390334

`Δ[lcm(6, a(n-2)+a(n-1)+1)]` with `a(0)=0, a(1)=0`
-/

namespace A221461.P3902529549143390334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Nat.lcm 6 (f1 (n - 2) + f1 (n - 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A221461.P3902529549143390334

namespace A221461

/-- `Δ[lcm(6, a(n-2)+a(n-1)+1)]` -/
def P3902529549143390334.Spec : Prop :=
  ∀ n, P3902529549143390334.a n = A221461 (n + 1)

end A221461

/-! ## A221461.P11029634517805223133

`A057089(n)-a(n-1)` with `a(0)=0`
-/

namespace A221461.P11029634517805223133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A057089 n - a (n - 1)

end

end A221461.P11029634517805223133

namespace A221461

/-- `A057089(n)-a(n-1)` -/
def P11029634517805223133.Spec : Prop :=
  ∀ n, P11029634517805223133.a n = A221461 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11029634517805223133.correct : P11029634517805223133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221461] [A221461.P11029634517805223133.a, A221461.P13067174962663004202.a] [A057089, A057089.P10280607693125032727.a]

end A221461

/-! ## A221461.P11951875352410736691

`A221463(A000217(n+6)-5)`
-/

namespace A221461.P11951875352410736691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221463 (A000217 (n + 6) - 5).toNat

end

end A221461.P11951875352410736691

namespace A221461

/-- `A221463(A000217(n+6)-5)` -/
def P11951875352410736691.Spec : Prop :=
  ∀ n, P11951875352410736691.a n = A221461 (n + 1)

end A221461

/-!
# A221462: Number of 0..7 arrays of length n with each element unequal to at least one neighbor, starting with 0.

The programs for A221462, the canonical program `A221462.P3964794495761059177` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221462 has offset 1).

The definition of A221462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221462.P4745437139064501954

`7*a(n-1)+7*a(n-2)` with `a(0)=0, a(1)=7`
-/

namespace A221462.P4745437139064501954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n a =>
  7 * a (n - 1) + 7 * a (n - 2)

end

end A221462.P4745437139064501954

namespace A221462

/-- `7*a(n-1)+7*a(n-2)` -/
def P4745437139064501954.Spec : Prop :=
  ∀ n, (P4745437139064501954.a n : ℤ) = A221462 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4745437139064501954.correct : P4745437139064501954.Spec := by
  intro n
  simp only [A221462, Nat.add_sub_cancel, A221462.P4745437139064501954.a, A221462.P3964794495761059177.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A221462

/-! ## A221462.P6709939829893204533

`ogf(7x/(1-7x-7x^2))`
-/

namespace A221462.P6709939829893204533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7] [1, -7, -7] n

end

end A221462.P6709939829893204533

namespace A221462

/-- `ogf(7x/(1-7x-7x^2))` -/
def P6709939829893204533.Spec : Prop :=
  ∀ n, P6709939829893204533.a n = A221462 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6709939829893204533.correct : P6709939829893204533.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221462, Nat.add_sub_cancel, A221462.P6709939829893204533.a, A221462.P3964794495761059177.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221462

/-! ## A221462.P3964794495761059177

`7*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=7`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221462

/-- `7*(a(n-1)+a(n-2))` -/
def P3964794495761059177.Spec : Prop :=
  ∀ n, (P3964794495761059177.a n : ℤ) = A221462 (n + 1)

theorem P3964794495761059177.correct : P3964794495761059177.Spec := by
  intro n
  simp only [A221462, Nat.add_sub_cancel]

end A221462

/-! ## A221462.P9719114603712408954

`Δ[lcm(7, a(n-2)+a(n-1)+1)]` with `a(0)=0, a(1)=0`
-/

namespace A221462.P9719114603712408954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Nat.lcm 7 (f1 (n - 2) + f1 (n - 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A221462.P9719114603712408954

namespace A221462

/-- `Δ[lcm(7, a(n-2)+a(n-1)+1)]` -/
def P9719114603712408954.Spec : Prop :=
  ∀ n, P9719114603712408954.a n = A221462 (n + 1)

end A221462

/-! ## A221462.P2155772885373533161

`7*(2-(4/2-a(n-1)-a(n-2)))` with `a(0)=0, a(1)=7`
-/

namespace A221462.P2155772885373533161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 7] fun n a =>
  7 * (2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2)))

end

end A221462.P2155772885373533161

namespace A221462

/-- `7*(2-(4/2-a(n-1)-a(n-2)))` -/
def P2155772885373533161.Spec : Prop :=
  ∀ n, P2155772885373533161.a n = (A221462 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P2155772885373533161.correct : P2155772885373533161.Spec := by
  sequence_tactic Tactics.keepers_merged [A221462] [A221462.P2155772885373533161.a, A221462.P3964794495761059177.a] []

end A221462

/-! ## A221462.P12209479754755939676

`A057090(n)-a(n-1)` with `a(0)=0`
-/

namespace A221462.P12209479754755939676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A057090 n - a (n - 1)

end

end A221462.P12209479754755939676

namespace A221462

/-- `A057090(n)-a(n-1)` -/
def P12209479754755939676.Spec : Prop :=
  ∀ n, P12209479754755939676.a n = A221462 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12209479754755939676.correct : P12209479754755939676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A221462] [A221462.P12209479754755939676.a, A221462.P3964794495761059177.a] [A057090, A057090.P18075705426232057456.a]

end A221462

/-! ## A221462.P4358021581045421602

`A221463(A055999(n+4))`
-/

namespace A221462.P4358021581045421602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221463 (A055999 (n + 4)).toNat

end

end A221462.P4358021581045421602

namespace A221462

/-- `A221463(A055999(n+4))` -/
def P4358021581045421602.Spec : Prop :=
  ∀ n, P4358021581045421602.a n = A221462 (n + 1)

end A221462

/-!
# A221463: T(n,k)=Number of 0..k arrays of length n with each element unequal to at least one neighbor, starting with 0.

The programs for A221463, there is no canonical definition to state claims against.
-/

/-! ## A221463.P11322593833909789131

`A000045(A002262(n))*A261348(3*A035607(n))`
-/

namespace A221463.P11322593833909789131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002262 n).toNat * A261348 (3 * A035607 n).toNat

end

end A221463.P11322593833909789131

/-! ## A221463.P7717954081482344307

`A020753(A106179(n+2))-A115207(A002260(n+1))`
-/

namespace A221463.P7717954081482344307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020753 (A106179 (n + 2)).toNat - A115207 (A002260 (n + 1)).toNat

end

end A221463.P7717954081482344307

/-! ## A221463.P14090858093842850383

`A107750(A221542(n+1)%A184326(n))`
-/

namespace A221463.P14090858093842850383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 (Int.tmod (A221542 (n + 1)) (A184326 n)).toNat

end

end A221463.P14090858093842850383

/-! ## A221463.P5625586059260875946

`A086350(n)+A049347(A003599(n+1))`
-/

namespace A221463.P5625586059260875946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086350 n + A049347 (A003599 (n + 1)).toNat

end

end A221463.P5625586059260875946

/-!
# A221464: Number of 0..n arrays of length 5 with each element unequal to at least one neighbor, starting with 0.

The programs for A221464, the canonical program `A221464.P4635057512012741297` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221464 has offset 1).

The definition of A221464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221464.P4635057512012741297

`ogf((3+17x+5x^2-x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221464

/-- `ogf((3+17x+5x^2-x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4635057512012741297.Spec : Prop :=
  ∀ n, P4635057512012741297.a n = A221464 (n + 1)

theorem P4635057512012741297.correct : P4635057512012741297.Spec := by
  intro n
  simp only [A221464, Nat.add_sub_cancel]

end A221464

/-! ## A221464.P6672538663846842243

`(n+1)^4+2*(n+1)^3`
-/

namespace A221464.P6672538663846842243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 4 + 2 * (n + 1) ^ 3

end

end A221464.P6672538663846842243

namespace A221464

/-- `(n+1)^4+2*(n+1)^3` -/
def P6672538663846842243.Spec : Prop :=
  ∀ n, (P6672538663846842243.a n : ℤ) = A221464 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6672538663846842243.correct : P6672538663846842243.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221464, Nat.add_sub_cancel, A221464.P6672538663846842243.a, A221464.P4635057512012741297.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221464

/-! ## A221464.P1677186692541316182

`∑[or(1, ∑[∑[24*n]+2])]`
-/

namespace A221464.P1677186692541316182
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A221464.P1677186692541316182

namespace A221464

/-- `∑[or(1, ∑[∑[24*n]+2])]` -/
def P1677186692541316182.Spec : Prop :=
  ∀ n, (P1677186692541316182.a n : ℤ) = A221464 (n + 1)

end A221464

/-! ## A221464.P11973150030475814569

`∑[xor(1, ∑[∑[24*n]+2])]`
-/

namespace A221464.P11973150030475814569
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A221464.P11973150030475814569

namespace A221464

/-- `∑[xor(1, ∑[∑[24*n]+2])]` -/
def P11973150030475814569.Spec : Prop :=
  ∀ n, (P11973150030475814569.a n : ℤ) = A221464 (n + 1)

end A221464

/-! ## A221464.P4150906056268481350

`floor((n+3)/acot((n+1)^3))`
-/

namespace A221464.P4150906056268481350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℝ) / SequenceMachineLib.acot ((n + 1) ^ 3 : ℝ)⌋

end

end A221464.P4150906056268481350

namespace A221464

/-- `floor((n+3)/acot((n+1)^3))` -/
def P4150906056268481350.Spec : Prop :=
  ∀ n, P4150906056268481350.a n = A221464 (n + 1)

end A221464

/-! ## A221464.P6080505090474353193

`(n+1)^3/tan(acot(n+3))`
-/

namespace A221464.P6080505090474353193
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℝ) / Real.tan (SequenceMachineLib.acot (n + 3 : ℝ))

end

end A221464.P6080505090474353193

namespace A221464

/-- `(n+1)^3/tan(acot(n+3))` -/
def P6080505090474353193.Spec : Prop :=
  ∀ n, P6080505090474353193.a n = (A221464 (n + 1) : ℝ)

end A221464

/-! ## A221464.P16446130068251038568

`(n+1)^3/cot(atan(n+3))`
-/

namespace A221464.P16446130068251038568
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℝ) / Real.cot (Real.arctan (n + 3 : ℝ))

end

end A221464.P16446130068251038568

namespace A221464

/-- `(n+1)^3/cot(atan(n+3))` -/
def P16446130068251038568.Spec : Prop :=
  ∀ n, P16446130068251038568.a n = (A221464 (n + 1) : ℝ)

end A221464

/-! ## A221464.P15233587112673177106

`(n+3)/C(n+1, n)^-3`
-/

namespace A221464.P15233587112673177106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / (Nat.choose (n + 1) n : ℚ) ^ (-3 : ℤ)

end

end A221464.P15233587112673177106

namespace A221464

/-- `(n+3)/C(n+1, n)^-3` -/
def P15233587112673177106.Spec : Prop :=
  ∀ n, P15233587112673177106.a n = (A221464 (n + 1) : ℚ)

end A221464

/-! ## A221464.P13244986905825032343

`-((n+3)/xor(n, -1)^-3)`
-/

namespace A221464.P13244986905825032343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n + 3 : ℚ) / (Int.xor (n : ℤ) (-1) : ℚ) ^ (-3 : ℤ))

end

end A221464.P13244986905825032343

namespace A221464

/-- `-((n+3)/xor(n, -1)^-3)` -/
def P13244986905825032343.Spec : Prop :=
  ∀ n, P13244986905825032343.a n = (A221464 (n + 1) : ℚ)

end A221464

/-! ## A221464.P8706914790573662638

`(n+1)²*∑[a(n-1)+2]` with `a(0)=3`
-/

namespace A221464.P8706914790573662638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A221464.P8706914790573662638

namespace A221464

/-- `(n+1)²*∑[a(n-1)+2]` -/
def P8706914790573662638.Spec : Prop :=
  ∀ n, (P8706914790573662638.a n : ℤ) = A221464 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8706914790573662638.correct : P8706914790573662638.Spec := by
  sequence_tactic Tactics.keepers_merged [A221464] [A221464.P8706914790573662638.f1, A221464.P8706914790573662638.a, A221464.P4635057512012741297.a] []

end A221464

/-! ## A221464.P13850004461451791177

`∑[a(n-1)+2]²-(n+1)²` with `a(0)=2`
-/

namespace A221464.P13850004461451791177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ((n + 1) ^ 2 : ℤ)

end

end A221464.P13850004461451791177

namespace A221464

/-- `∑[a(n-1)+2]²-(n+1)²` -/
def P13850004461451791177.Spec : Prop :=
  ∀ n, P13850004461451791177.a n = A221464 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13850004461451791177.correct : P13850004461451791177.Spec := by
  sequence_tactic Tactics.keepers_merged [A221464] [A221464.P13850004461451791177.f1, A221464.P13850004461451791177.a, A221464.P4635057512012741297.a] []

end A221464

/-! ## A221464.P10764251119436623025

`∑[a(n-1)+2]/(n+1)^(-2)` with `a(0)=3`
-/

namespace A221464.P10764251119436623025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 1 : ℚ) ^ (-2 : ℤ)

end

end A221464.P10764251119436623025

namespace A221464

/-- `∑[a(n-1)+2]/(n+1)^(-2)` -/
def P10764251119436623025.Spec : Prop :=
  ∀ n, P10764251119436623025.a n = (A221464 (n + 1) : ℚ)

end A221464

/-! ## A221464.P2173289161212092396

`floor((n+1)*(n+1)*∑[a(n-1)+2])` with `a(0)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A221464.P2173289161212092396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * ((n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A221464.P2173289161212092396

namespace A221464

/-- `floor((n+1)*(n+1)*∑[a(n-1)+2])` -/
def P2173289161212092396.Spec : Prop :=
  ∀ n, (P2173289161212092396.a n : ℤ) = A221464 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2173289161212092396.correct : P2173289161212092396.Spec := by
  sequence_tactic Tactics.keepers_merged [A221464] [A221464.P2173289161212092396.f1, A221464.P2173289161212092396.a, A221464.P4635057512012741297.a] []

end A221464

/-! ## A221464.P7631481916892471785

`lcm(n+3, (n+3)*(n+1)²²)/(n+1)`
-/

namespace A221464.P7631481916892471785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 3) ((n + 3) * ((n + 1) ^ 2) ^ 2) : ℚ) / (n + 1 : ℚ)

end

end A221464.P7631481916892471785

namespace A221464

/-- `lcm(n+3, (n+3)*(n+1)²²)/(n+1)` -/
def P7631481916892471785.Spec : Prop :=
  ∀ n, P7631481916892471785.a n = (A221464 (n + 1) : ℚ)

end A221464

/-!
# A221465: Number of 0..n arrays of length 6 with each element unequal to at least one neighbor, starting with 0.

The programs for A221465, the canonical program `A221465.P2955645496346849863` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221465 has offset 1).

The definition of A221465 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221465.P8049104624847559137

`ogf((5+58x+60x^2-2x^3-x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A221465.P8049104624847559137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 58, 60, -2, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A221465.P8049104624847559137

namespace A221465

/-- `ogf((5+58x+60x^2-2x^3-x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8049104624847559137.Spec : Prop :=
  ∀ n, P8049104624847559137.a n = A221465 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8049104624847559137.correct : P8049104624847559137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221465, Nat.add_sub_cancel, A221465.P8049104624847559137.a, A221465.P2955645496346849863.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A221465

/-! ## A221465.P2955645496346849863

`(5+(n+5)*n)*(n+1)^3`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221465

/-- `(5+(n+5)*n)*(n+1)^3` -/
def P2955645496346849863.Spec : Prop :=
  ∀ n, (P2955645496346849863.a n : ℤ) = A221465 (n + 1)

theorem P2955645496346849863.correct : P2955645496346849863.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel]

end A221465

/-! ## A221465.P11475446172893209802

`lcm((n+2)²+n+1, Δ[∑[n]²])`
-/

namespace A221465.P11475446172893209802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 2) ^ 2 + (n + 1) : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A221465.P11475446172893209802

namespace A221465

/-- `lcm((n+2)²+n+1, Δ[∑[n]²])` -/
def P11475446172893209802.Spec : Prop :=
  ∀ n, (P11475446172893209802.a n : ℤ) = A221465 (n + 1)

end A221465

/-! ## A221465.P534638262702993764

`A369423(n+1)/(n+2)`
-/

namespace A221465.P534638262702993764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369423 (n + 1) : ℚ) / (n + 2 : ℚ)

end

end A221465.P534638262702993764

namespace A221465

/-- `A369423(n+1)/(n+2)` -/
def P534638262702993764.Spec : Prop :=
  ∀ n, P534638262702993764.a n = (A221465 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P534638262702993764.correct : P534638262702993764.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel, A221465.P534638262702993764.a, A221465.P2955645496346849863.a, A369423, A369423.P4055947182361716811.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A221465

/-! ## A221465.P4228218363467205130

`A221466(n+1)/(n+1)-A221464(n+1)`
-/

namespace A221465.P4228218363467205130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221466 (n + 1) : ℚ) / (n + 1 : ℚ) - (A221464 (n + 1) : ℚ)

end

end A221465.P4228218363467205130

namespace A221465

/-- `A221466(n+1)/(n+1)-A221464(n+1)` -/
def P4228218363467205130.Spec : Prop :=
  ∀ n, P4228218363467205130.a n = (A221465 (n + 1) : ℚ)

end A221465

/-! ## A221465.P11919359948655151494

`A090288(n+1)*(n+1)^3/2`
-/

namespace A221465.P11919359948655151494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090288 (n + 1) * ((n + 1) ^ 3 : ℤ) : ℚ) / 2

end

end A221465.P11919359948655151494

namespace A221465

/-- `A090288(n+1)*(n+1)^3/2` -/
def P11919359948655151494.Spec : Prop :=
  ∀ n, P11919359948655151494.a n = (A221465 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11919359948655151494.correct : P11919359948655151494.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel, A221465.P11919359948655151494.a, A221465.P2955645496346849863.a, A090288, A090288.P18129157653264208824.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A221465

/-! ## A221465.P15079218843995594422

`A269792(n+1)+n²*A000578(n+1)`
-/

namespace A221465.P15079218843995594422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269792 (n + 1) + (n ^ 2 : ℤ) * A000578 (n + 1)

end

end A221465.P15079218843995594422

namespace A221465

/-- `A269792(n+1)+n²*A000578(n+1)` -/
def P15079218843995594422.Spec : Prop :=
  ∀ n, P15079218843995594422.a n = A221465 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15079218843995594422.correct : P15079218843995594422.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel, A221465.P15079218843995594422.a, A221465.P2955645496346849863.a, A000578, A000578.P12162961755414704816.a, A269792, A269792.P3870612193346425875.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A221465

/-! ## A221465.P5221532939014680581

`(n+1)²+A008865(n+2)*A011379(n+1)`
-/

namespace A221465.P5221532939014680581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + A008865 (n + 2) * A011379 (n + 1)

end

end A221465.P5221532939014680581

namespace A221465

/-- `(n+1)²+A008865(n+2)*A011379(n+1)` -/
def P5221532939014680581.Spec : Prop :=
  ∀ n, P5221532939014680581.a n = A221465 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5221532939014680581.correct : P5221532939014680581.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel, A221465.P5221532939014680581.a, A221465.P2955645496346849863.a, A008865, A008865.P16699731729816255732.a, A011379, A011379.P13170028565952122956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A221465

/-! ## A221465.P2859374341222515279

`A000583(n+1)+A099903(n+1)+A099903(n+1)`
-/

namespace A221465.P2859374341222515279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (n + 1) + (A099903 (n + 1) + A099903 (n + 1))

end

end A221465.P2859374341222515279

namespace A221465

/-- `A000583(n+1)+A099903(n+1)+A099903(n+1)` -/
def P2859374341222515279.Spec : Prop :=
  ∀ n, P2859374341222515279.a n = A221465 (n + 1)

end A221465

/-! ## A221465.P8520156685192083327

`A008865(n+2)*A027444(n+1)-A085490(n+1)`
-/

namespace A221465.P8520156685192083327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 2) * A027444 (n + 1) - A085490 (n + 1)

end

end A221465.P8520156685192083327

namespace A221465

/-- `A008865(n+2)*A027444(n+1)-A085490(n+1)` -/
def P8520156685192083327.Spec : Prop :=
  ∀ n, P8520156685192083327.a n = A221465 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8520156685192083327.correct : P8520156685192083327.Spec := by
  intro n
  simp only [A221465, Nat.add_sub_cancel, A221465.P8520156685192083327.a, A221465.P2955645496346849863.a, A008865, A008865.P16699731729816255732.a, A027444, A027444.P13486811862535796769.a, A085490, A085490.P10919642999791457831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A221465

/-!
# A221466: Number of 0..n arrays of length 7 with each element unequal to at least one neighbor, starting with 0.

The programs for A221466, the canonical program `A221466.P1047233474442283662` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221466 has offset 1).

The definition of A221466 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221466.P1047233474442283662

`ogf((8+184x+432x^2+112x^3-16x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221466

/-- `ogf((8+184x+432x^2+112x^3-16x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P1047233474442283662.Spec : Prop :=
  ∀ n, P1047233474442283662.a n = A221466 (n + 1)

theorem P1047233474442283662.correct : P1047233474442283662.Spec := by
  intro n
  simp only [A221466, Nat.add_sub_cancel]

end A221466

/-! ## A221466.P6019445129392370478

`(n+1)^6+4*(n+1)^5+3*(n+1)^4`
-/

namespace A221466.P6019445129392370478
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 6 + 4 * (n + 1) ^ 5 + 3 * (n + 1) ^ 4

end

end A221466.P6019445129392370478

namespace A221466

/-- `(n+1)^6+4*(n+1)^5+3*(n+1)^4` -/
def P6019445129392370478.Spec : Prop :=
  ∀ n, (P6019445129392370478.a n : ℤ) = A221466 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6019445129392370478.correct : P6019445129392370478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A221466, Nat.add_sub_cancel, A221466.P6019445129392370478.a, A221466.P1047233474442283662.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A221466

/-! ## A221466.P5130928423611916075

`A132411(n+3)/(1/(n+1))²²`
-/

namespace A221466.P5130928423611916075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132411 (n + 3) : ℚ) / ((1 / (n + 1 : ℚ)) ^ 2) ^ 2

end

end A221466.P5130928423611916075

namespace A221466

/-- `A132411(n+3)/(1/(n+1))²²` -/
def P5130928423611916075.Spec : Prop :=
  ∀ n, P5130928423611916075.a n = (A221466 (n + 1) : ℚ)

end A221466

/-! ## A221466.P14601133085419406560

`A221463(A133263(n+6)+5)`
-/

namespace A221466.P14601133085419406560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221463 (A133263 (n + 6) + 5).toNat

end

end A221466.P14601133085419406560

namespace A221466

/-- `A221463(A133263(n+6)+5)` -/
def P14601133085419406560.Spec : Prop :=
  ∀ n, P14601133085419406560.a n = A221466 (n + 1)

end A221466

/-!
# A221467: The Collatz (3x+1) iteration in A220145 sorted and converted to decimal.

The programs for A221467, there is no canonical definition to state claims against.
-/

/-! ## A221467.P5570696759072651490

`∩[A187041(n+1), A048718(n)]`
-/

namespace A221467.P5570696759072651490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048718 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221467.P5570696759072651490

/-! ## A221467.P3469154200966464220

`∩[A384500(n+1), A114400(n)]`
-/

namespace A221467.P3469154200966464220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384500 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114400 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221467.P3469154200966464220

/-! ## A221467.P1906328219208089981

`∩[A115423(n+1), A187041(n+1)]`
-/

namespace A221467.P1906328219208089981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221467.P1906328219208089981

/-! ## A221467.P17849295886155361837

`∩[A115423(n+1), A358521(n+1)]`
-/

namespace A221467.P17849295886155361837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358521 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221467.P17849295886155361837

/-! ## A221467.P8339231472649970399

`eq[A032741(A005940(n+1)), A109012(n)]`
-/

namespace A221467.P8339231472649970399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A005940 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109012 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A221467.P8339231472649970399

/-!
# A221468: The Collatz (3x+1) iteration in A220145 converted to decimal.

The programs for A221468, there is no canonical definition to state claims against.
-/

/-! ## A221468.P6288622396259920109

`A059894(A125711(n+1))`
-/

namespace A221468.P6288622396259920109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059894 (A125711 (n + 1)).toNat

end

end A221468.P6288622396259920109

/-! ## A221468.P12842074704497392844

`A221467(A322521(n+1)+1)`
-/

namespace A221468.P12842074704497392844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221467 (A322521 (n + 1) + 1).toNat

end

end A221468.P12842074704497392844

/-!
# A221469: Number of increasing peak values in the Collatz (3x+1) iteration of n.

The programs for A221469, there is no canonical definition to state claims against.
-/

/-! ## A221469.P5007940101733336648

`A350369(n+1)/A115362(A182522(n))`
-/

namespace A221469.P5007940101733336648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350369 (n + 1) : ℚ) / (A115362 (A182522 n).toNat : ℚ)

end

end A221469.P5007940101733336648

/-! ## A221469.P5104170963055732808

`A350369(n+1)/A115362(A232801(n))`
-/

namespace A221469.P5104170963055732808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350369 (n + 1) : ℚ) / (A115362 (A232801 n).toNat : ℚ)

end

end A221469.P5104170963055732808

/-! ## A221469.P16399197191994323557

`A350369(n+1)/A046951(A325545(n))`
-/

namespace A221469.P16399197191994323557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350369 (n + 1) : ℚ) / (A046951 (A325545 n).toNat : ℚ)

end

end A221469.P16399197191994323557

/-! ## A221469.P15776793407856920289

`gcd(A350369(n+1), A350413(A350447(n)))`
-/

namespace A221469.P15776793407856920289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A350369 (n + 1)) (A350413 (A350447 n).toNat)

end

end A221469.P15776793407856920289

/-! ## A221469.P9690124106973905244

`A276084(A091173(n+2)*A163938(n+1))`
-/

namespace A221469.P9690124106973905244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276084 (A091173 (n + 2) * A163938 (n + 1)).toNat

end

end A221469.P9690124106973905244

/-!
# A221470: Least m such that the Collatz (3x+1) iteration of m has exactly n increasing peak values.

The programs for A221470, there is no canonical definition to state claims against.
-/

/-! ## A221470.P2452049709818952706

`fo[A221469(n+1)]+1`
-/

namespace A221470.P2452049709818952706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221469 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A221470.P2452049709818952706

/-! ## A221470.P10275432321883214978

`A096876(A001318(n))+A022087(n)`
-/

namespace A221470.P10275432321883214978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096876 (A001318 n).toNat + A022087 n

end

end A221470.P10275432321883214978

/-!
# A221471: Integers n such that n^2 is the difference of two Lucas numbers (A000032).

The programs for A221471, the canonical program `A221471.P5912739590670904282` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221471 has offset 1).

The definition of A221471 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221471.P5912739590670904282

`ogf((x-x^2-2x^3-3x^4-4x^5-5x^6-2x^7-13x^8-2x^9-16x^10-66x^11+28x^12)/(1-3x+x^2))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221471

/-- `ogf((x-x^2-2x^3-3x^4-4x^5-5x^6-2x^7-13x^8-2x^9-16x^10-66x^11+28x^12)/(1-3x+x^2))` -/
def P5912739590670904282.Spec : Prop :=
  ∀ n, P5912739590670904282.a n = A221471 (n + 1)

theorem P5912739590670904282.correct : P5912739590670904282.Spec := by
  intro n
  simp only [A221471, Nat.add_sub_cancel]

end A221471

/-! ## A221471.P16182261553202871273

`sqrt(∩[A113191(n+1), n²])`
-/

namespace A221471.P16182261553202871273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113191 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n : ℝ)

end

end A221471.P16182261553202871273

namespace A221471

/-- `sqrt(∩[A113191(n+1), n²])` -/
def P16182261553202871273.Spec : Prop :=
  ∀ n, P16182261553202871273.a n = (A221471 (n + 1) : ℝ)

end A221471

/-! ## A221471.P9647354781895864552

`record[A056926(A113191(n+1))]`
-/

namespace A221471.P9647354781895864552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A113191 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221471.P9647354781895864552

namespace A221471

/-- `record[A056926(A113191(n+1))]` -/
def P9647354781895864552.Spec : Prop :=
  ∀ n, P9647354781895864552.a n = A221471 (n + 1)

end A221471

/-! ## A221471.P11792095005618170912

`A249812(A210671(n))-floor(acot(n))`
-/

namespace A221471.P11792095005618170912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249812 (A210671 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A221471.P11792095005618170912

namespace A221471

/-- `A249812(A210671(n))-floor(acot(n))` -/
def P11792095005618170912.Spec : Prop :=
  ∀ n, P11792095005618170912.a n = A221471 (n + 1)

end A221471

/-!
# A221473: Irregular table of odd numbers whose n-th row has numbers taking n iterations of the Collatz (3x+1) function to reach 1.

The programs for A221473, there is no canonical definition to state claims against.
-/

/-! ## A221473.P3329984172035979322

`A127824(eq[1, A127824(n)%2])`
-/

namespace A221473.P3329984172035979322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127824 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127824 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A221473.P3329984172035979322

/-! ## A221473.P14342360724938562680

`filter[A127824(n), A322313(#)]`
-/

namespace A221473.P14342360724938562680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127824 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322313 (f1 j).toNat = 1) n)

end

end A221473.P14342360724938562680

/-! ## A221473.P12854368993223092259

`filter[A088975(n), A000035(#)]`
-/

namespace A221473.P12854368993223092259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A221473.P12854368993223092259

/-! ## A221473.P18379051522790831946

`filter[A127824(n), A000035(#)]`
-/

namespace A221473.P18379051522790831946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127824 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A221473.P18379051522790831946

/-!
# A221474: Number of families of numbers requiring n iterations of the Collatz (3x+1) function to reach 1.

The programs for A221474, there is no canonical definition to state claims against.
-/

/-! ## A221474.P10303880824487052404

`A173419(2^A176866(n))`
-/

namespace A221474.P10303880824487052404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173419 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A176866 n : ℤ))).toNat

end

end A221474.P10303880824487052404

/-! ## A221474.P4649381641882104232

`A007895(A000217(A176866(n))²)`
-/

namespace A221474.P4649381641882104232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A000217 (A176866 n).toNat ^ 2).toNat

end

end A221474.P4649381641882104232

/-!
# A221475: Odd numbers having no odd primes in their Collatz (3x+1) trajectory.

The programs for A221475, there is no canonical definition to state claims against.
-/

/-! ## A221475.P12407525204173128114

`filter[A196871(n+1), gcd(2, #)]`
-/

namespace A221475.P12407525204173128114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196871 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 2 (f1 j) = 1) n)

end

end A221475.P12407525204173128114

/-! ## A221475.P5783508844554321062

`A196871(eq[1, A196871(n+1)%2]+1)`
-/

namespace A221475.P5783508844554321062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196871 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196871 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A221475.P5783508844554321062

/-! ## A221475.P7153840441505441877

`∩[A196871(n+1), A350160(n+1)]`
-/

namespace A221475.P7153840441505441877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221475.P7153840441505441877

/-! ## A221475.P9064593241448820258

`record[A000265(A196871(n+1))]`
-/

namespace A221475.P9064593241448820258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A196871 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221475.P9064593241448820258

/-! ## A221475.P1372491214132740829

`∩[A016813(n), A196871(n+1)]`
-/

namespace A221475.P1372491214132740829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A221475.P1372491214132740829

/-!
# A221476: Prime numbers having no additional odd primes in their Collatz (3x+1) trajectory.

The programs for A221476, there is no canonical definition to state claims against.
-/

/-! ## A221476.P3570607422557572592

`p?[A004523(A196871(n+1))]`
-/

namespace A221476.P3570607422557572592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A196871 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A221476.P3570607422557572592

/-!
# A221477: Number of n X n arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221477, there is no canonical definition to state claims against.
-/

/-! ## A221477.P8291686775764160537

`A221483((n+1)²+n²)`
-/

namespace A221477.P8291686775764160537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 ((n + 1) ^ 2 + n ^ 2)

end

end A221477.P8291686775764160537

/-!
# A221478: Number of n X 3 arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221478, the canonical program `A221478.P12126957503330232332` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221478 has offset 1).

The definition of A221478 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221478.P12126957503330232332

`ogf((8x-14x^2-31x^3+18x^4-3x^5)/(1-8x+7x^2+24x^3-6x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221478

/-- `ogf((8x-14x^2-31x^3+18x^4-3x^5)/(1-8x+7x^2+24x^3-6x^4))` -/
def P12126957503330232332.Spec : Prop :=
  ∀ n, P12126957503330232332.a n = A221478 (n + 1)

theorem P12126957503330232332.correct : P12126957503330232332.Spec := by
  intro n
  simp only [A221478, Nat.add_sub_cancel]

end A221478

/-! ## A221478.P16325321572762913793

`A221483(∑[n+3]+1)`
-/

namespace A221478.P16325321572762913793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221478.P16325321572762913793

namespace A221478

/-- `A221483(∑[n+3]+1)` -/
def P16325321572762913793.Spec : Prop :=
  ∀ n, P16325321572762913793.a n = A221478 (n + 1)

end A221478

/-! ## A221478.P9411905018510976405

`record[A221483(A130297(n+1))]`
-/

namespace A221478.P9411905018510976405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A130297 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221478.P9411905018510976405

namespace A221478

/-- `record[A221483(A130297(n+1))]` -/
def P9411905018510976405.Spec : Prop :=
  ∀ n, P9411905018510976405.a n = A221478 (n + 1)

end A221478

/-! ## A221478.P361725988339200460

`record[A221483(Δ[A054974(n+2)])]`
-/

namespace A221478.P361725988339200460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054974 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221478.P361725988339200460

namespace A221478

/-- `record[A221483(Δ[A054974(n+2)])]` -/
def P361725988339200460.Spec : Prop :=
  ∀ n, P361725988339200460.a n = A221478 (n + 1)

end A221478

/-! ## A221478.P307725593883054701

`record[A185018(n)*A221483(n+1)]`
-/

namespace A221478.P307725593883054701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185018 n * A221483 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221478.P307725593883054701

namespace A221478

/-- `record[A185018(n)*A221483(n+1)]` -/
def P307725593883054701.Spec : Prop :=
  ∀ n, P307725593883054701.a n = A221478 (n + 1)

end A221478

/-!
# A221479: Number of nX4 arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221479, there is no canonical definition to state claims against.
-/

/-! ## A221479.P12668773294830904024

`A221483(∑[n+4]+3)`
-/

namespace A221479.P12668773294830904024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A221479.P12668773294830904024

/-!
# A221480: Number of nX5 arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221480, there is no canonical definition to state claims against.
-/

/-! ## A221480.P12951095771824019682

`A221483(∑[n+5]+6)`
-/

namespace A221480.P12951095771824019682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A221480.P12951095771824019682

/-!
# A221481: Number of nX6 arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221481, there is no canonical definition to state claims against.
-/

/-! ## A221481.P3339556555931170751

`A221483(A052905(n+3))`
-/

namespace A221481.P3339556555931170751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A052905 (n + 3)).toNat

end

end A221481.P3339556555931170751

/-!
# A221482: Number of nX7 arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221482, there is no canonical definition to state claims against.
-/

/-! ## A221482.P1330331703267769350

`A221483(A055999(n+4))`
-/

namespace A221482.P1330331703267769350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A055999 (n + 4)).toNat

end

end A221482.P1330331703267769350

/-!
# A221484: Number of 2 X n arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221484, the canonical program `A221484.P14772198530789477199` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221484 has offset 1).

The definition of A221484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 142 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A221484.P14772198530789477199

`ogf((4x+4x^2-3x^3-5x^4)/(1-x-17x^2-22x^3-x^4+14x^5+2x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A221484

/-- `ogf((4x+4x^2-3x^3-5x^4)/(1-x-17x^2-22x^3-x^4+14x^5+2x^6-x^7))` -/
def P14772198530789477199.Spec : Prop :=
  ∀ n, P14772198530789477199.a n = A221484 (n + 1)

theorem P14772198530789477199.correct : P14772198530789477199.Spec := by
  intro n
  simp only [A221484, Nat.add_sub_cancel]

end A221484

/-! ## A221484.P2386640719205298044

`A221483(∑[n+1]+2)`
-/

namespace A221484.P2386640719205298044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A221484.P2386640719205298044

namespace A221484

/-- `A221483(∑[n+1]+2)` -/
def P2386640719205298044.Spec : Prop :=
  ∀ n, P2386640719205298044.a n = A221484 (n + 1)

end A221484

/-! ## A221484.P9156843403304357774

`record[A221483(A133263(∑{digits}[n, #]))]`
-/

namespace A221484.P9156843403304357774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A133263 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221484.P9156843403304357774

namespace A221484

/-- `record[A221483(A133263(∑{digits}[n, #]))]` -/
def P9156843403304357774.Spec : Prop :=
  ∀ n, P9156843403304357774.a n = A221484 (n + 1)

end A221484

/-! ## A221484.P7393973628605809751

`record[A221483(A276956(n+1)+2)]`
-/

namespace A221484.P7393973628605809751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A276956 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221484.P7393973628605809751

namespace A221484

/-- `record[A221483(A276956(n+1)+2)]` -/
def P7393973628605809751.Spec : Prop :=
  ∀ n, P7393973628605809751.a n = A221484 (n + 1)

end A221484

/-! ## A221484.P12939079404734834724

`record[A221483(n+3)/A219078(n+1)]`
-/

namespace A221484.P12939079404734834724
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221483 (n + 3) : ℚ) / (A219078 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221484.P12939079404734834724

namespace A221484

/-- `record[A221483(n+3)/A219078(n+1)]` -/
def P12939079404734834724.Spec : Prop :=
  ∀ n, P12939079404734834724.a n = (A221484 (n + 1) : ℚ)

end A221484

/-!
# A221485: Number of 3Xn arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221485, there is no canonical definition to state claims against.
-/

/-! ## A221485.P1219499349900742665

`A221483(∑[n+2]+4)`
-/

namespace A221485.P1219499349900742665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A221485.P1219499349900742665

/-!
# A221486: Number of 4Xn arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221486, there is no canonical definition to state claims against.
-/

/-! ## A221486.P4621983079494486471

`A221483(A141214(n)+7)`
-/

namespace A221486.P4621983079494486471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A141214 n + 7).toNat

end

end A221486.P4621983079494486471

/-!
# A221487: Number of 5Xn arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221487, there is no canonical definition to state claims against.
-/

/-! ## A221487.P9471146005358713346

`A221483(A167499(n+3))`
-/

namespace A221487.P9471146005358713346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A167499 (n + 3)).toNat

end

end A221487.P9471146005358713346

/-!
# A221488: Number of 6Xn arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221488, there is no canonical definition to state claims against.
-/

/-! ## A221488.P16757975261083835600

`A221483(A166136(n+4))`
-/

namespace A221488.P16757975261083835600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A166136 (n + 4)).toNat

end

end A221488.P16757975261083835600

/-!
# A221489: Number of 7Xn arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without consecutive moves in the same direction.

The programs for A221489, there is no canonical definition to state claims against.
-/

/-! ## A221489.P15115247909565915146

`A221483(A168105(n)+7)`
-/

namespace A221489.P15115247909565915146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221483 (A168105 n + 7).toNat

end

end A221489.P15115247909565915146

/-! ## A221489.P16904855652533622472

`record[A011883(A002262(n))*A221483(n+1)]`
-/

namespace A221489.P16904855652533622472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011883 (A002262 n).toNat * A221483 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221489.P16904855652533622472

/-!
# A221490: Number of primes of the form k*n + k - n, 1 <= k <= n.

The programs for A221490, the canonical program `A221490.P1381089052472049288` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A221490 has offset 1).

The definition of A221490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A221490.P1381089052472049288

`∑{#}[n, A010051(A209297(C(n+1, 2)+#+1))]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A221490

/-- `∑{#}[n, A010051(A209297(C(n+1, 2)+#+1))]` -/
def P1381089052472049288.Spec : Prop :=
  ∀ n, P1381089052472049288.a n = A221490 (n + 1)

theorem P1381089052472049288.correct : P1381089052472049288.Spec := by
  intro n
  simp only [A221490, Nat.add_sub_cancel]

end A221490

/-! ## A221490.P10567256437416188459

`xor(n-lcm(2, n)/2, A102669(A036624(n)))`
-/

namespace A221490.P10567256437416188459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway ((n : ℚ) - (Nat.lcm 2 n : ℚ) / 2)) (A102669 (A036624 n).toNat)

end

end A221490.P10567256437416188459

namespace A221490

/-- `xor(n-lcm(2, n)/2, A102669(A036624(n)))` -/
def P10567256437416188459.Spec : Prop :=
  ∀ n, P10567256437416188459.a n = A221490 (n + 1)

end A221490

/-! ## A221490.P2424828183865833031

`xor(A102669(A036624(n)), A142150(n))`
-/

namespace A221490.P2424828183865833031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A102669 (A036624 n).toNat) (A142150 n)

end

end A221490.P2424828183865833031

namespace A221490

/-- `xor(A102669(A036624(n)), A142150(n))` -/
def P2424828183865833031.Spec : Prop :=
  ∀ n, P2424828183865833031.a n = A221490 (n + 1)

end A221490

/-! ## A221490.P1669146968105554319

`A002264(A000413(n+1))%A000010(n+1)`
-/

namespace A221490.P1669146968105554319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002264 (A000413 (n + 1)).toNat) (A000010 (n + 1))

end

end A221490.P1669146968105554319

namespace A221490

/-- `A002264(A000413(n+1))%A000010(n+1)` -/
def P1669146968105554319.Spec : Prop :=
  ∀ n, P1669146968105554319.a n = A221490 (n + 1)

end A221490

/-!
# A221491: Number of primes of the form k*n - k + n, 1 <= k <= n.

The programs for A221491, there is no canonical definition to state claims against.
-/

/-! ## A221491.P9396209327348441871

`A344349(1+n)-A010051(n+1)`
-/

namespace A221491.P9396209327348441871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (1 + n) - A010051 (n + 1)

end

end A221491.P9396209327348441871

/-! ## A221491.P13369053050821949919

`A344349(n+1)-abs(A129950(n+1))`
-/

namespace A221491.P13369053050821949919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - |A129950 (n + 1)|

end

end A221491.P13369053050821949919

/-! ## A221491.P12858652957072387124

`A344349(n+1)-char[A006093(n+1)]`
-/

namespace A221491.P12858652957072387124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A221491.P12858652957072387124

/-! ## A221491.P5948561749056235765

`A344349(n+1)-char[record[A000010(n+1)]]`
-/

namespace A221491.P5948561749056235765
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A221491.P5948561749056235765

/-! ## A221491.P14036663651323546394

`A344349(n+1)-char[A000040(n+1)-1]`
-/

namespace A221491.P14036663651323546394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A221491.P14036663651323546394

/-! ## A221491.P17483769929854165365

`A344349(n+1)-char[A006530(n+2)-1]`
-/

namespace A221491.P17483769929854165365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A221491.P17483769929854165365

/-! ## A221491.P6351873183799561383

`A344349(n+1)-char[A020639(n+2)-1]`
-/

namespace A221491.P6351873183799561383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A221491.P6351873183799561383

/-! ## A221491.P9817774893528183059

`A344349(n+1)-char[eq[1, A001222(n+1)]]`
-/

namespace A221491.P9817774893528183059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A221491.P9817774893528183059

/-! ## A221491.P4140760439362327953

`A344349(n+1)-Δ[A230980(n)]`
-/

namespace A221491.P4140760439362327953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1) - (f1 (n + 1) - f1 n)

end

end A221491.P4140760439362327953

/-!
# A221492: Number of tangled bicolored graphs on n unlabeled vertices.

The programs for A221492, there is no canonical definition to state claims against.
-/

/-! ## A221492.P16543736622037171551

`A008651(A029071(n)*A148167(n))`
-/

namespace A221492.P16543736622037171551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A029071 n * A148167 n).toNat

end

end A221492.P16543736622037171551

/-! ## A221492.P14511095181082334269

`A033182(A029071(n)*A148167(n))`
-/

namespace A221492.P14511095181082334269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (A029071 n * A148167 n).toNat

end

end A221492.P14511095181082334269

/-!
# A221493: Number of tangled bicolored graphs on n labeled vertices.

The programs for A221493, there is no canonical definition to state claims against.
-/

/-! ## A221493.P8349578617568615925

`lcm(4, A123895(A052724(n)))`
-/

namespace A221493.P8349578617568615925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A123895 (A052724 n).toNat)

end

end A221493.P8349578617568615925

/-! ## A221493.P16549870616062034375

`∑[∑[A165032(A062498(n))]]`
-/

namespace A221493.P16549870616062034375
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165032 (A062498 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A221493.P16549870616062034375

/-! ## A221493.P11934395339488985887

`6*A339172(A305497(n+1))`
-/

namespace A221493.P11934395339488985887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A339172 (A305497 (n + 1)).toNat

end

end A221493.P11934395339488985887

/-!
# A221495: Majority value maps: number of n X n binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal and antidiagonal neighbors in a random 0..3 n X n array.

The programs for A221495, there is no canonical definition to state claims against.
-/

/-! ## A221495.P6673766314653486552

`A221499(∑[4*n]+1)`
-/

namespace A221495.P6673766314653486552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221499 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A221495.P6673766314653486552

/-! ## A221495.P16988539865761194256

`record[A221499(A152271(n²))]`
-/

namespace A221495.P16988539865761194256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221499 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A221495.P16988539865761194256

/-!
# A221496: Majority value maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal and antidiagonal neighbors in a random 0..3 nX5 array.

The programs for A221496, there is no canonical definition to state claims against.
-/

/-! ## A221496.P106739133520528024

`A221499(∑[n+5]+6)`
-/

namespace A221496.P106739133520528024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221499 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A221496.P106739133520528024

/-!
# A221497: Majority value maps: number of nX6 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal and antidiagonal neighbors in a random 0..3 nX6 array.

The programs for A221497, there is no canonical definition to state claims against.
-/

/-! ## A221497.P2946185710846844473

`A221499(A052905(n+3))`
-/

namespace A221497.P2946185710846844473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221499 (A052905 (n + 3)).toNat

end

end A221497.P2946185710846844473

/-!
# A221498: Majority value maps: number of n X 7 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal and antidiagonal neighbors in a random 0..3 n X 7 array.

The programs for A221498, there is no canonical definition to state claims against.
-/

/-! ## A221498.P13055723837287994059

`A221499(A055999(n+4))`
-/

namespace A221498.P13055723837287994059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221499 (A055999 (n + 4)).toNat

end

end A221498.P13055723837287994059

