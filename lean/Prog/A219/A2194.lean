import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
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
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C001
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
import SequenceMachineLib.Triangle
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A219400: Unchanging value maps: number of n X 5 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 n X 5 array.

The programs for A219400, there is no canonical definition to state claims against.
-/

/-! ## A219400.P6273857057263740979

`A219403(∑[n+4]+11)`
-/

namespace A219400.P6273857057263740979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A219400.P6273857057263740979

/-!
# A219401: Unchanging value maps: number of nX6 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 nX6 array.

The programs for A219401, there is no canonical definition to state claims against.
-/

/-! ## A219401.P12786556092994980113

`A219403(A166136(n+4))`
-/

namespace A219401.P12786556092994980113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (A166136 (n + 4)).toNat

end

end A219401.P12786556092994980113

/-! ## A219401.P17678065702990757364

`A219403(A374007(n+1))`
-/

namespace A219401.P17678065702990757364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (A374007 (n + 1)).toNat

end

end A219401.P17678065702990757364

/-!
# A219402: Unchanging value maps: number of n X 7 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 n X 7 array.

The programs for A219402, there is no canonical definition to state claims against.
-/

/-! ## A219402.P7264588062826848426

`A219403(A056119(n)+28)`
-/

namespace A219402.P7264588062826848426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (A056119 n + 28).toNat

end

end A219402.P7264588062826848426

/-! ## A219402.P12282462688823893435

`A219403(A374008(n+1))`
-/

namespace A219402.P12282462688823893435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (A374008 (n + 1)).toNat

end

end A219402.P12282462688823893435

/-!
# A219403: T(n,k)=Unchanging value maps: number of nXk binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 nXk array.

The programs for A219403, there is no canonical definition to state claims against.
-/

/-! ## A219403.P12271688319097850859

`A100755(n+1)%2*A222248(A219451(n+1))`
-/

namespace A219403.P12271688319097850859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100755 (n + 1)) 2 * A222248 (A219451 (n + 1)).toNat

end

end A219403.P12271688319097850859

/-! ## A219403.P18057787105330262608

`A222248(A219451(n+1))+A000007(A016116(n))`
-/

namespace A219403.P18057787105330262608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 (A219451 (n + 1)).toNat + A000007 (A016116 n).toNat

end

end A219403.P18057787105330262608

/-! ## A219403.P14534568615952968954

`A222248(A219451(n+1))^A022166(A018843(n))`
-/

namespace A219403.P14534568615952968954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222248 (A219451 (n + 1)).toNat : ℚ) ^ (A022166 (A018843 n).toNat : ℤ)

end

end A219403.P14534568615952968954

/-! ## A219403.P11937195121432561185

`A018851(A219451(n+1)²)`
-/

namespace A219403.P11937195121432561185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A219451 (n + 1) ^ 2).toNat

end

end A219403.P11937195121432561185

/-! ## A219403.P15523215950502034505

`A003987(C(A219451(n+1)+1, 2))`
-/

namespace A219403.P15523215950502034505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (Nat.choose (A219451 (n + 1) + 1).toNat 2)

end

end A219403.P15523215950502034505

/-!
# A219404: Unmatched value maps: number of n X n binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 n X n array.

The programs for A219404, there is no canonical definition to state claims against.
-/

/-! ## A219404.P11054089842376036285

`A219410(∑[4*n]+1)`
-/

namespace A219404.P11054089842376036285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219404.P11054089842376036285

/-! ## A219404.P18180833167513888522

`record[A219410(Δ[A235355(n)])]`
-/

namespace A219404.P18180833167513888522
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219404.P18180833167513888522

/-!
# A219405: Unmatched value maps: number of n X 3 binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 n X 3 array.

The programs for A219405, the canonical program `A219405.P1675199836131273958` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219405 has offset 1).

The definition of A219405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219405.P12893079727935931801

`ogf((4+12x+9x^2)/(1-4x-15x^2-9x^3))`
-/

namespace A219405.P12893079727935931801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 12, 9] [1, -4, -15, -9] n

end

end A219405.P12893079727935931801

namespace A219405

/-- `ogf((4+12x+9x^2)/(1-4x-15x^2-9x^3))` -/
def P12893079727935931801.Spec : Prop :=
  ∀ n, P12893079727935931801.a n = A219405 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12893079727935931801.correct : P12893079727935931801.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219405, Nat.add_sub_cancel, A219405.P12893079727935931801.a, A219405.P1675199836131273958.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219405

/-! ## A219405.P1675199836131273958

`4*a(n-1)+15*a(n-2)+9*a(n-3)` with `a(0)=4, a(1)=28, a(2)=181`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219405

/-- `4*a(n-1)+15*a(n-2)+9*a(n-3)` -/
def P1675199836131273958.Spec : Prop :=
  ∀ n, (P1675199836131273958.a n : ℤ) = A219405 (n + 1)

theorem P1675199836131273958.correct : P1675199836131273958.Spec := by
  intro n
  simp only [A219405, Nat.add_sub_cancel]

end A219405

/-! ## A219405.P17987574200700813636

`A219410(∑[n+3]+1)`
-/

namespace A219405.P17987574200700813636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219405.P17987574200700813636

namespace A219405

/-- `A219410(∑[n+3]+1)` -/
def P17987574200700813636.Spec : Prop :=
  ∀ n, P17987574200700813636.a n = A219405 (n + 1)

end A219405

/-!
# A219406: Unmatched value maps: number of n X 4 binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 n X 4 array.

The programs for A219406, there is no canonical definition to state claims against.
-/

/-! ## A219406.P1528136239211428946

`ogf((7+49x+114x^2+86x^3-10x^4-12x^5)/(1-7x-57x^2-96x^3-27x^4+11x^5+4x^6))`
-/

namespace A219406.P1528136239211428946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 49, 114, 86, -10, -12] [1, -7, -57, -96, -27, 11, 4] n

end

end A219406.P1528136239211428946

/-! ## A219406.P12526419306930202863

`A219410(∑[n+5]-(n-2))`
-/

namespace A219406.P12526419306930202863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 2)).toNat

end

end A219406.P12526419306930202863

/-!
# A219407: Unmatched value maps: number of nX5 binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 nX5 array.

The programs for A219407, there is no canonical definition to state claims against.
-/

/-! ## A219407.P9863932719758512957

`A219410(∑[n+5]+6)`
-/

namespace A219407.P9863932719758512957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A219407.P9863932719758512957

/-!
# A219408: Unmatched value maps: number of n X 6 binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 n X 6 array.

The programs for A219408, there is no canonical definition to state claims against.
-/

/-! ## A219408.P1837186310884300908

`A219410(A052905(n+3))`
-/

namespace A219408.P1837186310884300908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A052905 (n + 3)).toNat

end

end A219408.P1837186310884300908

/-!
# A219409: Unmatched value maps: number of nX7 binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 nX7 array.

The programs for A219409, there is no canonical definition to state claims against.
-/

/-! ## A219409.P2892003907912904121

`A219410(C(n+7, 2)+n+1)`
-/

namespace A219409.P2892003907912904121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (Nat.choose (n + 7) 2 + n + 1)

end

end A219409.P2892003907912904121

/-!
# A219411: Unmatched value maps: number of 2 X n binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 2 X n array.

The programs for A219411, the canonical program `A219411.P16014292429980516791` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219411 has offset 1).

The definition of A219411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 180 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219411.P16014292429980516791

`ogf((1+3x+3x^2+x^3+4x^4)/(1-4x+3x^2-6x^3+3x^4-4x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219411

/-- `ogf((1+3x+3x^2+x^3+4x^4)/(1-4x+3x^2-6x^3+3x^4-4x^5))` -/
def P16014292429980516791.Spec : Prop :=
  ∀ n, P16014292429980516791.a n = A219411 (n + 1)

theorem P16014292429980516791.correct : P16014292429980516791.Spec := by
  intro n
  simp only [A219411, Nat.add_sub_cancel]

end A219411

/-! ## A219411.P332893988775851751

`A219410(∑[n+1]+2)`
-/

namespace A219411.P332893988775851751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219411.P332893988775851751

namespace A219411

/-- `A219410(∑[n+1]+2)` -/
def P332893988775851751.Spec : Prop :=
  ∀ n, P332893988775851751.a n = A219411 (n + 1)

end A219411

/-! ## A219411.P6988161638947759327

`record[ratio[A219410(A080036(n))]]`
-/

namespace A219411.P6988161638947759327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219411.P6988161638947759327

namespace A219411

/-- `record[ratio[A219410(A080036(n))]]` -/
def P6988161638947759327.Spec : Prop :=
  ∀ n, P6988161638947759327.a n = (A219411 (n + 1) : ℚ)

end A219411

/-! ## A219411.P3051963306211867795

`record[A219410(A135223(n+1)+2)]`
-/

namespace A219411.P3051963306211867795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A135223 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219411.P3051963306211867795

namespace A219411

/-- `record[A219410(A135223(n+1)+2)]` -/
def P3051963306211867795.Spec : Prop :=
  ∀ n, P3051963306211867795.a n = A219411 (n + 1)

end A219411

/-! ## A219411.P632350468919081025

`record[gcd(A097230(n), A219410(n+1))]`
-/

namespace A219411.P632350468919081025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097230 n) (A219410 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219411.P632350468919081025

namespace A219411

/-- `record[gcd(A097230(n), A219410(n+1))]` -/
def P632350468919081025.Spec : Prop :=
  ∀ n, (P632350468919081025.a n : ℤ) = A219411 (n + 1)

end A219411

/-!
# A219412: Unmatched value maps: number of 3 X n binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 3 X n array.

The programs for A219412, there is no canonical definition to state claims against.
-/

/-! ## A219412.P12367101430170692502

`A219410(∑[n+2]+4)`
-/

namespace A219412.P12367101430170692502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219412.P12367101430170692502

/-! ## A219412.P9539685740454632547

`record[gcd(A219410(n+1), A303913(n))]`
-/

namespace A219412.P9539685740454632547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A219410 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219412.P9539685740454632547

/-!
# A219413: Unmatched value maps: number of 4Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 4Xn array.

The programs for A219413, there is no canonical definition to state claims against.
-/

/-! ## A219413.P4844206559932700751

`A219410(∑[n+3]+7)`
-/

namespace A219413.P4844206559932700751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219413.P4844206559932700751

/-!
# A219414: Unmatched value maps: number of 5Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 5Xn array.

The programs for A219414, there is no canonical definition to state claims against.
-/

/-! ## A219414.P61333408678653819

`A219410(A167499(n+3))`
-/

namespace A219414.P61333408678653819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A167499 (n + 3)).toNat

end

end A219414.P61333408678653819

/-!
# A219415: Unmatched value maps: number of 6Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 6Xn array.

The programs for A219415, there is no canonical definition to state claims against.
-/

/-! ## A219415.P11070334429529298727

`A219410(A056115(n)+21)`
-/

namespace A219415.P11070334429529298727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A056115 n + 21).toNat

end

end A219415.P11070334429529298727

/-!
# A219416: Unmatched value maps: number of 7Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal or antidiagonal neighbor in a random 0..2 7Xn array.

The programs for A219416, there is no canonical definition to state claims against.
-/

/-! ## A219416.P18195644638841941301

`A219410(A167487(n+5))`
-/

namespace A219416.P18195644638841941301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219410 (A167487 (n + 5)).toNat

end

end A219416.P18195644638841941301

/-!
# A219417: Unchanging value maps: number of n X n binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 n X n array.

The programs for A219417, there is no canonical definition to state claims against.
-/

/-! ## A219417.P7947461636669386716

`A219421(∑[4*n]+1)`
-/

namespace A219417.P7947461636669386716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219417.P7947461636669386716

/-! ## A219417.P11914582407075815567

`record[gcd(A008482(n), A219421(n+1))]`
-/

namespace A219417.P11914582407075815567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A219421 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219417.P11914582407075815567

/-! ## A219417.P13543326067532129829

`record[A077606(n+1)*A219421(n+1)]`
-/

namespace A219417.P13543326067532129829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A219421 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219417.P13543326067532129829

/-!
# A219418: Unchanging value maps: number of n X 5 binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 n X 5 array.

The programs for A219418, there is no canonical definition to state claims against.
-/

/-! ## A219418.P15460360268078476509

`A219421(Δ[A264443(n)])`
-/

namespace A219418.P15460360268078476509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (f1 (n + 1) - f1 n).toNat

end

end A219418.P15460360268078476509

/-!
# A219419: Unchanging value maps: number of nX6 binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 nX6 array.

The programs for A219419, there is no canonical definition to state claims against.
-/

/-! ## A219419.P10879584578763764262

`A219421(A056119(n)+16)`
-/

namespace A219419.P10879584578763764262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A056119 n + 16).toNat

end

end A219419.P10879584578763764262

/-!
# A219420: Unchanging value maps: number of nX7 binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 nX7 array.

The programs for A219420, there is no canonical definition to state claims against.
-/

/-! ## A219420.P887328656961330525

`A219421(eq[4, A219347(n)])`
-/

namespace A219420.P887328656961330525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219420.P887328656961330525

/-!
# A219421: T(n,k)=Unchanging value maps: number of nXk binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 nXk array.

The programs for A219421, there is no canonical definition to state claims against.
-/

/-! ## A219421.P9353016449183426812

`A218842(n+1)+A184946(∑{d}[n, #%#²])`
-/

namespace A219421.P9353016449183426812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218842 (n + 1) + A184946 (∑ d ∈ Nat.divisors (f1 n), d % d ^ 2)

end

end A219421.P9353016449183426812

/-! ## A219421.P2063502669735872591

`A218842(n+1)+A184946(A039653(n))`
-/

namespace A219421.P2063502669735872591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218842 (n + 1) + A184946 (A039653 n).toNat

end

end A219421.P2063502669735872591

/-! ## A219421.P12994949471947292550

`A130446(A218842(n+1))`
-/

namespace A219421.P12994949471947292550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130446 (A218842 (n + 1)).toNat

end

end A219421.P12994949471947292550

/-! ## A219421.P11615773831203730346

`A218842(n+1)+A200508(A184955(n))`
-/

namespace A219421.P11615773831203730346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218842 (n + 1) + A200508 (A184955 n).toNat

end

end A219421.P11615773831203730346

/-! ## A219421.P5457078417648437988

`A324096(A008302(n+1))+A218842(n+1)`
-/

namespace A219421.P5457078417648437988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324096 (A008302 (n + 1)).toNat + A218842 (n + 1)

end

end A219421.P5457078417648437988

/-!
# A219422: Unchanging value maps: number of 2 X n binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 2 X n array.

The programs for A219422, the canonical program `A219422.P18202583090593486116` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219422 has offset 1).

The definition of A219422 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219422.P18202583090593486116

`ogf((1+5x+5x^2+7x^3+x^4-9x^5-9x^6-2x^7)/(1-2x-x^2-3x^3-4x^4+2x^5+4x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219422

/-- `ogf((1+5x+5x^2+7x^3+x^4-9x^5-9x^6-2x^7)/(1-2x-x^2-3x^3-4x^4+2x^5+4x^6))` -/
def P18202583090593486116.Spec : Prop :=
  ∀ n, P18202583090593486116.a n = A219422 (n + 1)

theorem P18202583090593486116.correct : P18202583090593486116.Spec := by
  intro n
  simp only [A219422, Nat.add_sub_cancel]

end A219422

/-! ## A219422.P14728164343250342143

`A219421(∑[n+1]+2)`
-/

namespace A219422.P14728164343250342143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219422.P14728164343250342143

namespace A219422

/-- `A219421(∑[n+1]+2)` -/
def P14728164343250342143.Spec : Prop :=
  ∀ n, P14728164343250342143.a n = A219422 (n + 1)

end A219422

/-! ## A219422.P14444030549273895978

`record[ratio[A219421(A080036(n))]]`
-/

namespace A219422.P14444030549273895978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219422.P14444030549273895978

namespace A219422

/-- `record[ratio[A219421(A080036(n))]]` -/
def P14444030549273895978.Spec : Prop :=
  ∀ n, P14444030549273895978.a n = (A219422 (n + 1) : ℚ)

end A219422

/-! ## A219422.P10310049208396032151

`record[A219421(n+1)*A326822(n)]`
-/

namespace A219422.P10310049208396032151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (n + 1) * A326822 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219422.P10310049208396032151

namespace A219422

/-- `record[A219421(n+1)*A326822(n)]` -/
def P10310049208396032151.Spec : Prop :=
  ∀ n, P10310049208396032151.a n = A219422 (n + 1)

end A219422

/-! ## A219422.P5175741944814745414

`record[gcd(A098825(n), A219421(n+1))]`
-/

namespace A219422.P5175741944814745414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A098825 n) (A219421 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219422.P5175741944814745414

namespace A219422

/-- `record[gcd(A098825(n), A219421(n+1))]` -/
def P5175741944814745414.Spec : Prop :=
  ∀ n, (P5175741944814745414.a n : ℤ) = A219422 (n + 1)

end A219422

/-!
# A219423: Unchanging value maps: number of 3 X n binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 3 X n array.

The programs for A219423, there is no canonical definition to state claims against.
-/

/-! ## A219423.P7214096292846818348

`A219421(∑[n+2]+4)`
-/

namespace A219423.P7214096292846818348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219423.P7214096292846818348

/-!
# A219424: Unchanging value maps: number of 4Xn binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 4Xn array.

The programs for A219424, there is no canonical definition to state claims against.
-/

/-! ## A219424.P5902086548725612606

`A219421(A141214(n)+7)`
-/

namespace A219424.P5902086548725612606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A141214 n + 7).toNat

end

end A219424.P5902086548725612606

/-!
# A219425: Unchanging value maps: number of 5 X n binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 5 X n array.

The programs for A219425, there is no canonical definition to state claims against.
-/

/-! ## A219425.P16259052521400569279

`A219421(A056000(n)+15)`
-/

namespace A219425.P16259052521400569279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A056000 n + 15).toNat

end

end A219425.P16259052521400569279

/-!
# A219426: Unchanging value maps: number of 6Xn binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 6Xn array.

The programs for A219426, there is no canonical definition to state claims against.
-/

/-! ## A219426.P10309236942633305218

`A219421(A000096(n+4)+7)`
-/

namespace A219426.P10309236942633305218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A000096 (n + 4) + 7).toNat

end

end A219426.P10309236942633305218

/-!
# A219427: Unchanging value maps: number of 7Xn binary arrays indicating the locations of corresponding elements unequal to no horizontal or antidiagonal neighbor in a random 0..2 7Xn array.

The programs for A219427, there is no canonical definition to state claims against.
-/

/-! ## A219427.P17646959188253331335

`A219421(A056119(n)+28)`
-/

namespace A219427.P17646959188253331335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219421 (A056119 n + 28).toNat

end

end A219427.P17646959188253331335

/-!
# A219428: a(n) = n - 1 - phi(n).

The programs for A219428, the canonical program `A219428.P9184341513320465947` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219428 has offset 1).

The definition of A219428 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-A000010(n+1)` (program `A219428.P9184341513320465947`, by `A219428.P9184341513320465947.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219428.P10048868048684072397

`A051953(n+1)-1`
-/

namespace A219428.P10048868048684072397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) - 1

end

end A219428.P10048868048684072397

namespace A219428

/-- `A051953(n+1)-1` -/
def P10048868048684072397.Spec : Prop :=
  ∀ n, P10048868048684072397.a n = A219428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10048868048684072397.correct : P10048868048684072397.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P10048868048684072397.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A051953, A051953.P11179276897610979764.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P9184341513320465947

`n-A000010(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A219428

/-- `n-A000010(n+1)` -/
def P9184341513320465947.Spec : Prop :=
  ∀ n, P9184341513320465947.a n = A219428 (n + 1)

theorem P9184341513320465947.correct : P9184341513320465947.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel]

end A219428

/-! ## A219428.P17640356619326805535

`n-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A219428.P17640356619326805535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A219428.P17640356619326805535

namespace A219428

/-- `n-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P17640356619326805535.Spec : Prop :=
  ∀ n, P17640356619326805535.a n = (A219428 (n + 1) : ℚ)

end A219428

/-! ## A219428.P3872484394667347957

`n-Δ[A002088(n)]`
-/

namespace A219428.P3872484394667347957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A219428.P3872484394667347957

namespace A219428

/-- `n-Δ[A002088(n)]` -/
def P3872484394667347957.Spec : Prop :=
  ∀ n, P3872484394667347957.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P3609801899933334116

`n-Δ[A005728(n)]`
-/

namespace A219428.P3609801899933334116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A219428.P3609801899933334116

namespace A219428

/-- `n-Δ[A005728(n)]` -/
def P3609801899933334116.Spec : Prop :=
  ∀ n, P3609801899933334116.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P17519709341559103795

`n-A349137(Δ[n²])`
-/

namespace A219428.P17519709341559103795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A349137 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A219428.P17519709341559103795

namespace A219428

/-- `n-A349137(Δ[n²])` -/
def P17519709341559103795.Spec : Prop :=
  ∀ n, P17519709341559103795.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P8236517016939202852

`n-sqrt(A127473(n+1))`
-/

namespace A219428.P8236517016939202852
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.sqrt (A127473 (n + 1) : ℝ)

end

end A219428.P8236517016939202852

namespace A219428

/-- `n-sqrt(A127473(n+1))` -/
def P8236517016939202852.Spec : Prop :=
  ∀ n, P8236517016939202852.a n = (A219428 (n + 1) : ℝ)

end A219428

/-! ## A219428.P13425063757783274368

`n-Δ[A100449(n)/4]`
-/

namespace A219428.P13425063757783274368
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (f1 (n + 1) - f1 n)

end

end A219428.P13425063757783274368

namespace A219428

/-- `n-Δ[A100449(n)/4]` -/
def P13425063757783274368.Spec : Prop :=
  ∀ n, P13425063757783274368.a n = (A219428 (n + 1) : ℚ)

end A219428

/-! ## A219428.P12347331240975785085

`1-A039649(n+1)+n`
-/

namespace A219428.P12347331240975785085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A039649 (n + 1) + (n : ℤ)

end

end A219428.P12347331240975785085

namespace A219428

/-- `1-A039649(n+1)+n` -/
def P12347331240975785085.Spec : Prop :=
  ∀ n, P12347331240975785085.a n = A219428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12347331240975785085.correct : P12347331240975785085.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P12347331240975785085.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P13662632493871386016

`n-(A109606(n+1)+1)`
-/

namespace A219428.P13662632493871386016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A109606 (n + 1) + 1)

end

end A219428.P13662632493871386016

namespace A219428

/-- `n-(A109606(n+1)+1)` -/
def P13662632493871386016.Spec : Prop :=
  ∀ n, P13662632493871386016.a n = A219428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13662632493871386016.correct : P13662632493871386016.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P13662632493871386016.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P1658763286822535362

`A053158(n+1)-(n+2)`
-/

namespace A219428.P1658763286822535362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053158 (n + 1) - (n + 2 : ℤ)

end

end A219428.P1658763286822535362

namespace A219428

/-- `A053158(n+1)-(n+2)` -/
def P1658763286822535362.Spec : Prop :=
  ∀ n, P1658763286822535362.a n = A219428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1658763286822535362.correct : P1658763286822535362.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P1658763286822535362.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A053158, A053158.P11533641159092355549.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P8165823610446406789

`n-A200905(n+1)/3`
-/

namespace A219428.P8165823610446406789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (A200905 (n + 1) : ℚ) / 3

end

end A219428.P8165823610446406789

namespace A219428

/-- `n-A200905(n+1)/3` -/
def P8165823610446406789.Spec : Prop :=
  ∀ n, P8165823610446406789.a n = (A219428 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8165823610446406789.correct : P8165823610446406789.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P8165823610446406789.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A200905, A200905.P16128160975711994279.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P2941904946372143118

`n-sqrt(sqrt(A361148(n+1)))`
-/

namespace A219428.P2941904946372143118
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.sqrt (Real.sqrt (A361148 (n + 1) : ℝ))

end

end A219428.P2941904946372143118

namespace A219428

/-- `n-sqrt(sqrt(A361148(n+1)))` -/
def P2941904946372143118.Spec : Prop :=
  ∀ n, P2941904946372143118.a n = (A219428 (n + 1) : ℝ)

end A219428

/-! ## A219428.P13246188581028678379

`Δ[n²]-A121048(n+1)`
-/

namespace A219428.P13246188581028678379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A121048 (n + 1)

end

end A219428.P13246188581028678379

namespace A219428

/-- `Δ[n²]-A121048(n+1)` -/
def P13246188581028678379.Spec : Prop :=
  ∀ n, P13246188581028678379.a n = A219428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13246188581028678379.correct : P13246188581028678379.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P13246188581028678379.f1, A219428.P13246188581028678379.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A121048, A121048.P10222907602682812102.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P8340015613532897069

`A053650(n+1)/(n+1)-1`
-/

namespace A219428.P8340015613532897069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053650 (n + 1) : ℚ) / (n + 1 : ℚ) - 1

end

end A219428.P8340015613532897069

namespace A219428

/-- `A053650(n+1)/(n+1)-1` -/
def P8340015613532897069.Spec : Prop :=
  ∀ n, P8340015613532897069.a n = (A219428 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8340015613532897069.correct : P8340015613532897069.Spec := by
  intro n
  simp only [A219428, Nat.add_sub_cancel, A219428.P8340015613532897069.a, A219428.P9184341513320465947.a, A000010, A000010.P4673923239450215316.a, A053650, A053650.P6469571087341810863.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219428

/-! ## A219428.P1195101268098015181

`n-A002618(n+1)/(n+1)`
-/

namespace A219428.P1195101268098015181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (A002618 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A219428.P1195101268098015181

namespace A219428

/-- `n-A002618(n+1)/(n+1)` -/
def P1195101268098015181.Spec : Prop :=
  ∀ n, P1195101268098015181.a n = (A219428 (n + 1) : ℚ)

end A219428

/-! ## A219428.P14768162640714604812

`Δ[n-1-(A000010(n)-a(n-1))]` with `a(0)=0`
-/

namespace A219428.P14768162640714604812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - 1 - (A000010 n - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219428.P14768162640714604812

namespace A219428

/-- `Δ[n-1-(A000010(n)-a(n-1))]` -/
def P14768162640714604812.Spec : Prop :=
  ∀ n, P14768162640714604812.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P5161116806399267631

`2*n-A000010(2*n-(n-1))-n`
-/

namespace A219428.P5161116806399267631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A000010 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat - (n : ℤ)

end

end A219428.P5161116806399267631

namespace A219428

/-- `2*n-A000010(2*n-(n-1))-n` -/
def P5161116806399267631.Spec : Prop :=
  ∀ n, P5161116806399267631.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P9503796508798400997

`A023443(A051953(n+1))`
-/

namespace A219428.P9503796508798400997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A051953 (n + 1)).toNat

end

end A219428.P9503796508798400997

namespace A219428

/-- `A023443(A051953(n+1))` -/
def P9503796508798400997.Spec : Prop :=
  ∀ n, P9503796508798400997.a n = A219428 (n + 1)

end A219428

/-! ## A219428.P13362944257682276637

`A079532(n+1)+A000196(n)`
-/

namespace A219428.P13362944257682276637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079532 (n + 1) + A000196 n

end

end A219428.P13362944257682276637

namespace A219428

/-- `A079532(n+1)+A000196(n)` -/
def P13362944257682276637.Spec : Prop :=
  ∀ n, P13362944257682276637.a n = A219428 (n + 1)

end A219428

/-!
# A219429: Highest prime primitive root (less than p) for the n-th prime p. (or 0 if none exists).

The programs for A219429, there is no canonical definition to state claims against.
-/

/-! ## A219429.P14673845292827305559

`A103310(p?[comp[n²]])`
-/

namespace A219429.P14673845292827305559
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103310 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A219429.P14673845292827305559

/-!
# A219430: Number of overpartitions of n^2; a(n) = A015128(n^2).

The programs for A219430, there is no canonical definition to state claims against.
-/

/-! ## A219430.P860495728763354799

`A015128(n²)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A219430.P860495728763354799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015128 (n ^ 2)

end

end A219430.P860495728763354799

/-! ## A219430.P17467573950565812701

`abs(A004402(n²))`
-/

namespace A219430.P17467573950565812701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A004402 (n ^ 2)|

end

end A219430.P17467573950565812701

/-! ## A219430.P16106154478281505285

`A004402(n*n)*(-1)^n`
-/

namespace A219430.P16106154478281505285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004402 (n * n) * (-1) ^ n

end

end A219430.P16106154478281505285

/-! ## A219430.P10126581324985818456

`record[A015128(A091435(n))]`
-/

namespace A219430.P10126581324985818456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015128 (A091435 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219430.P10126581324985818456

/-! ## A219430.P16555978514295604184

`record[A015128(A000290(col(n)))]`
-/

namespace A219430.P16555978514295604184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015128 (A000290 (SequenceMachineLib.triCol n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219430.P16555978514295604184

/-! ## A219430.P1280673597840425166

`gcd(A000038(n), A004402(n²))`
-/

namespace A219430.P1280673597840425166
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A004402 (n ^ 2))

end

end A219430.P1280673597840425166

/-! ## A219430.P13202758369648149826

`lcm(A000034(n), A004402(n²))`
-/

namespace A219430.P13202758369648149826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A004402 (n ^ 2))

end

end A219430.P13202758369648149826

/-! ## A219430.P13432778159760549524

`record[lcm(A000122(n), A004402(n))]`
-/

namespace A219430.P13432778159760549524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000122 n) (A004402 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219430.P13432778159760549524

/-! ## A219430.P3984860289920101392

`record[A015128(A048760(A014681(n)))]`
-/

namespace A219430.P3984860289920101392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015128 (A048760 (A014681 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219430.P3984860289920101392

/-!
# A219433: a(n) is the smallest 3-smooth number such that prime(n)*a(n) + 1 is prime.

The programs for A219433, there is no canonical definition to state claims against.
-/

/-! ## A219433.P6367487727371561766

`A352550(A188670(2*n+3))+A035096(n+1)`
-/

namespace A219433.P6367487727371561766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352550 (A188670 (2 * n + 3)).toNat + A035096 (n + 1)

end

end A219433.P6367487727371561766

/-! ## A219433.P16454756470316237389

`A051037(A035096(n+1)%A348927(n+1))`
-/

namespace A219433.P16454756470316237389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (Int.tmod (A035096 (n + 1)) (A348927 (n + 1))).toNat

end

end A219433.P16454756470316237389

/-!
# A219435: Unmatched value maps: number of n X n binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 n X n array.

The programs for A219435, there is no canonical definition to state claims against.
-/

/-! ## A219435.P6758783382655712338

`A219441(∑[4*n]+1)`
-/

namespace A219435.P6758783382655712338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219435.P6758783382655712338

/-! ## A219435.P3062542061876412938

`record[A219441(Δ[A235355(n)])]`
-/

namespace A219435.P3062542061876412938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219435.P3062542061876412938

/-! ## A219435.P14083321472500068932

`record[A219441(A330613(n+1))]`
-/

namespace A219435.P14083321472500068932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219435.P14083321472500068932

/-!
# A219436: Unmatched value maps: number of nX3 binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nX3 array.

The programs for A219436, there is no canonical definition to state claims against.
-/

/-! ## A219436.P6653879303719211197

`A219441(∑[n+3]+1)`
-/

namespace A219436.P6653879303719211197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219436.P6653879303719211197

/-! ## A219436.P17227889334740651111

`record[A219441(A198464(n+1))]`
-/

namespace A219436.P17227889334740651111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219436.P17227889334740651111

/-!
# A219437: Unmatched value maps: number of nX4 binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nX4 array.

The programs for A219437, there is no canonical definition to state claims against.
-/

/-! ## A219437.P1332832355463903034

`A219441(∑[n+4]+3)`
-/

namespace A219437.P1332832355463903034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219437.P1332832355463903034

/-!
# A219438: Unmatched value maps: number of nX5 binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nX5 array.

The programs for A219438, there is no canonical definition to state claims against.
-/

/-! ## A219438.P6212956153380100925

`A219441(∑[n+5]+6)`
-/

namespace A219438.P6212956153380100925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A219438.P6212956153380100925

/-!
# A219439: Unmatched value maps: number of nX6 binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nX6 array.

The programs for A219439, there is no canonical definition to state claims against.
-/

/-! ## A219439.P4036317833343160205

`A219441(A052905(n+3))`
-/

namespace A219439.P4036317833343160205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A052905 (n + 3)).toNat

end

end A219439.P4036317833343160205

/-!
# A219440: Unmatched value maps: number of nX7 binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nX7 array.

The programs for A219440, there is no canonical definition to state claims against.
-/

/-! ## A219440.P96258240869969374

`A219441(A055999(n+4))`
-/

namespace A219440.P96258240869969374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A055999 (n + 4)).toNat

end

end A219440.P96258240869969374

/-!
# A219441: T(n,k)=Unmatched value maps: number of nXk binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 nXk array.

The programs for A219441, there is no canonical definition to state claims against.
-/

/-! ## A219441.P797315440739252129

`A219142(n+1)-A061858(A322605(n+1))`
-/

namespace A219441.P797315440739252129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219142 (n + 1) - A061858 (A322605 (n + 1)).toNat

end

end A219441.P797315440739252129

/-! ## A219441.P10041838808173274634

`A219142(n+1)-A061858(A066119(n+1))`
-/

namespace A219441.P10041838808173274634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219142 (n + 1) - A061858 (A066119 (n + 1)).toNat

end

end A219441.P10041838808173274634

/-! ## A219441.P12126110620081436264

`A219142(n+1)+A133573(A355527(3*n+5))`
-/

namespace A219441.P12126110620081436264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219142 (n + 1) + A133573 (A355527 (3 * n + 5)).toNat

end

end A219441.P12126110620081436264

/-! ## A219441.P13510525363132387804

`A219142(n+1)-A240868(A014382(n))`
-/

namespace A219441.P13510525363132387804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219142 (n + 1) - A240868 (A014382 n).toNat

end

end A219441.P13510525363132387804

/-!
# A219442: Unmatched value maps: number of 4Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 4Xn array.

The programs for A219442, there is no canonical definition to state claims against.
-/

/-! ## A219442.P15423945490413002115

`A219441(∑[n+3]+7)`
-/

namespace A219442.P15423945490413002115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219442.P15423945490413002115

/-!
# A219443: Unmatched value maps: number of 5Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 5Xn array.

The programs for A219443, there is no canonical definition to state claims against.
-/

/-! ## A219443.P9026938819535537807

`A219441(A167499(n+3))`
-/

namespace A219443.P9026938819535537807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A167499 (n + 3)).toNat

end

end A219443.P9026938819535537807

/-!
# A219444: Unmatched value maps: number of 6Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 6Xn array.

The programs for A219444, there is no canonical definition to state claims against.
-/

/-! ## A219444.P13523568552563520260

`A219441(A166136(n+4))`
-/

namespace A219444.P13523568552563520260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (A166136 (n + 4)).toNat

end

end A219444.P13523568552563520260

/-!
# A219445: Unmatched value maps: number of 7Xn binary arrays indicating the locations of corresponding elements not equal to any horizontal, diagonal or antidiagonal neighbor in a random 0..1 7Xn array.

The programs for A219445, there is no canonical definition to state claims against.
-/

/-! ## A219445.P3051845968555751419

`A219441(C(n+8, 2)-n)`
-/

namespace A219445.P3051845968555751419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219441 (Nat.choose (n + 8) 2 - n)

end

end A219445.P3051845968555751419

/-!
# A219446: Unchanging value maps: number of n X n binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 n X n array.

The programs for A219446, there is no canonical definition to state claims against.
-/

/-! ## A219446.P5135534447659945755

`A219451(∑[4*n]+1)`
-/

namespace A219446.P5135534447659945755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219446.P5135534447659945755

/-! ## A219446.P12231350149022148320

`record[A219451(A330613(n+1))]`
-/

namespace A219446.P12231350149022148320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219446.P12231350149022148320

/-! ## A219446.P14789868220552417644

`record[A219451(Δ[A079824(n+1)])]`
-/

namespace A219446.P14789868220552417644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219446.P14789868220552417644

/-! ## A219446.P12957002052098141166

`record[A003982(n)*A219451(n+1)]`
-/

namespace A219446.P12957002052098141166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A219451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219446.P12957002052098141166

/-!
# A219447: Unchanging value maps: number of nX4 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 nX4 array.

The programs for A219447, there is no canonical definition to state claims against.
-/

/-! ## A219447.P5345323521049212971

`A219451(∑[n+3]+7)`
-/

namespace A219447.P5345323521049212971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219447.P5345323521049212971

/-!
# A219448: Unchanging value maps: number of nX5 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 nX5 array.

The programs for A219448, there is no canonical definition to state claims against.
-/

/-! ## A219448.P11683522280428973406

`A219451(A374005(n+1))`
-/

namespace A219448.P11683522280428973406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (A374005 (n + 1)).toNat

end

end A219448.P11683522280428973406

/-!
# A219449: Unchanging value maps: number of nX6 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 nX6 array.

The programs for A219449, there is no canonical definition to state claims against.
-/

/-! ## A219449.P3893678198435255495

`A219451(A374007(n+1))`
-/

namespace A219449.P3893678198435255495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (A374007 (n + 1)).toNat

end

end A219449.P3893678198435255495

/-!
# A219450: Unchanging value maps: number of n X 7 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 n X 7 array.

The programs for A219450, there is no canonical definition to state claims against.
-/

/-! ## A219450.P10780315154947072966

`A219451(A374008(n+1))`
-/

namespace A219450.P10780315154947072966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (A374008 (n + 1)).toNat

end

end A219450.P10780315154947072966

/-!
# A219451: T(n,k)=Unchanging value maps: number of nXk binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..2 nXk array.

The programs for A219451, there is no canonical definition to state claims against.
-/

/-! ## A219451.P15652751460706206556

`A222248(A219403(n+1)%A360628(2*n+5))`
-/

namespace A219451.P15652751460706206556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 (Int.tmod (A219403 (n + 1)) (A360628 (2 * n + 5))).toNat

end

end A219451.P15652751460706206556

/-! ## A219451.P7548978879039098165

`A222248(A219403(n+1))+A000007(A016116(n))`
-/

namespace A219451.P7548978879039098165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 (A219403 (n + 1)).toNat + A000007 (A016116 n).toNat

end

end A219451.P7548978879039098165

/-! ## A219451.P10713266079317745890

`A222248(A219403(n+1))+A000038(A110506(n))`
-/

namespace A219451.P10713266079317745890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 (A219403 (n + 1)).toNat + A000038 (A110506 n).toNat

end

end A219451.P10713266079317745890

/-! ## A219451.P188804115699086666

`A222248(A219403(n+1))%A359912(2*(n+2))`
-/

namespace A219451.P188804115699086666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222248 (A219403 (n + 1)).toNat) (A359912 (2 * (n + 2)))

end

end A219451.P188804115699086666

/-!
# A219453: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X n array.

The programs for A219453, there is no canonical definition to state claims against.
-/

/-! ## A219453.P12568683163607651442

`A219460(∑[4*n]+1)`
-/

namespace A219453.P12568683163607651442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219453.P12568683163607651442

/-!
# A219454: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.

The programs for A219454, the canonical program `A219454.P6814911322393538374` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219454 has offset 1).

The definition of A219454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219454.P6814911322393538374

`ogf((4-32x+121x^2-283x^3+459x^4-553x^5+525x^6-411x^7+271x^8-149x^9+71x^10-29x^11+8x^12-x^13)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219454

/-- `ogf((4-32x+121x^2-283x^3+459x^4-553x^5+525x^6-411x^7+271x^8-149x^9+71x^10-29x^11+8x^12-x^13)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P6814911322393538374.Spec : Prop :=
  ∀ n, P6814911322393538374.a n = A219454 (n + 1)

theorem P6814911322393538374.correct : P6814911322393538374.Spec := by
  intro n
  simp only [A219454, Nat.add_sub_cancel]

end A219454

/-! ## A219454.P8570236826199056261

`A219460(∑[n+1]+2)`
-/

namespace A219454.P8570236826199056261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219454.P8570236826199056261

namespace A219454

/-- `A219460(∑[n+1]+2)` -/
def P8570236826199056261.Spec : Prop :=
  ∀ n, P8570236826199056261.a n = A219454 (n + 1)

end A219454

/-! ## A219454.P7333606256490731811

`A219802(∑[2+n])`
-/

namespace A219454.P7333606256490731811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219454.P7333606256490731811

namespace A219454

/-- `A219802(∑[2+n])` -/
def P7333606256490731811.Spec : Prop :=
  ∀ n, P7333606256490731811.a n = A219454 (n + 1)

end A219454

/-!
# A219455: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX3 array.

The programs for A219455, there is no canonical definition to state claims against.
-/

/-! ## A219455.P16921261316707388635

`A219460(∑[n+2]+4)`
-/

namespace A219455.P16921261316707388635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219455.P16921261316707388635

/-! ## A219455.P14079339868387167152

`record[A219460(n+4)/A125172(n+1)]`
-/

namespace A219455.P14079339868387167152
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219460 (n + 4) : ℚ) / (A125172 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219455.P14079339868387167152

/-!
# A219456: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX4 array.

The programs for A219456, there is no canonical definition to state claims against.
-/

/-! ## A219456.P15020557588420764725

`A219460(∑[n+3]+7)`
-/

namespace A219456.P15020557588420764725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219456.P15020557588420764725

/-!
# A219457: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX5 array.

The programs for A219457, there is no canonical definition to state claims against.
-/

/-! ## A219457.P8138626652699235280

`A219460(A374005(n+1))`
-/

namespace A219457.P8138626652699235280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (A374005 (n + 1)).toNat

end

end A219457.P8138626652699235280

/-!
# A219458: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX6 array.

The programs for A219458, there is no canonical definition to state claims against.
-/

/-! ## A219458.P13335440063041923664

`A219460(A374007(n+1))`
-/

namespace A219458.P13335440063041923664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (A374007 (n + 1)).toNat

end

end A219458.P13335440063041923664

/-!
# A219459: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX7 array.

The programs for A219459, there is no canonical definition to state claims against.
-/

/-! ## A219459.P11670386571810073912

`A219460(A374008(n+1))`
-/

namespace A219459.P11670386571810073912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219460 (A374008 (n + 1)).toNat

end

end A219459.P11670386571810073912

/-!
# A219460: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nXk array.

The programs for A219460, there is no canonical definition to state claims against.
-/

/-! ## A219460.P10168770945441855916

`A219802(A062399(n)+A046854(n))`
-/

namespace A219460.P10168770945441855916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (A062399 n + A046854 n).toNat

end

end A219460.P10168770945441855916

/-!
# A219461: Primes p such that 2^p - 1 is a prime with primitive root 3.

The programs for A219461, there is no canonical definition to state claims against.
-/

/-! ## A219461.P10634504249649356887

`A000043(eq[A000188(3*n+1), A316081(n)])`
-/

namespace A219461.P10634504249649356887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316081 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A219461.P10634504249649356887

/-! ## A219461.P15112675217708211083

`∩[A000043(n+1), A000040(A051204(n+3))]`
-/

namespace A219461.P15112675217708211083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A051204 (n + 3)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219461.P15112675217708211083

/-! ## A219461.P8721754076229907097

`A322903(A292113(n+1))`
-/

namespace A219461.P8721754076229907097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322903 (A292113 (n + 1)).toNat

end

end A219461.P8721754076229907097

/-!
# A219462: a(n) = Sum_{k = 1..2*n} binomial(2*n,k) * Fibonacci(2*k).

The programs for A219462, the canonical program `A219462.P10607136953480996959` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219462 has offset 0).

The definition of A219462 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[2*n-1, C(2*n, #+1)*A000045(2*(#+1))]` (program `A219462.P10607136953480996959`, by `A219462.P10607136953480996959.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219462.P2258845418698595614

`ogf(5x/(1-15x+25x^2))`
-/

namespace A219462.P2258845418698595614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -15, 25] n

end

end A219462.P2258845418698595614

namespace A219462

/-- `ogf(5x/(1-15x+25x^2))` -/
def P2258845418698595614.Spec : Prop :=
  ∀ n, P2258845418698595614.a n = A219462 n

end A219462

/-! ## A219462.P11398418045978201308

`5^n*A000045(2*n)`
-/

namespace A219462.P11398418045978201308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A000045 (2 * n)

end

end A219462.P11398418045978201308

namespace A219462

/-- `5^n*A000045(2*n)` -/
def P11398418045978201308.Spec : Prop :=
  ∀ n, P11398418045978201308.a n = A219462 n

end A219462

/-! ## A219462.P10607136953480996959

`∑{#}[2*n-1, C(2*n, #+1)*A000045(2*(#+1))]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A219462

/-- `∑{#}[2*n-1, C(2*n, #+1)*A000045(2*(#+1))]` -/
def P10607136953480996959.Spec : Prop :=
  ∀ n, P10607136953480996959.a n = A219462 n

theorem P10607136953480996959.correct : P10607136953480996959.Spec := by
  intro n
  simp only [A219462]

end A219462

/-! ## A219462.P10832409031903927701

`∑{#}[2*n-1, C(2*n-1, #)*A000032(2*#+1)]`
-/

namespace A219462.P10832409031903927701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((2 * n : ℤ) - 1).toNat k : ℤ) * A000032 (2 * k + 1)

end

end A219462.P10832409031903927701

namespace A219462

/-- `∑{#}[2*n-1, C(2*n-1, #)*A000032(2*#+1)]` -/
def P10832409031903927701.Spec : Prop :=
  ∀ n, P10832409031903927701.a n = A219462 n

end A219462

/-! ## A219462.P5614578218388287376

`A000351(n)*A001906(n)`
-/

namespace A219462.P5614578218388287376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n * A001906 n

end

end A219462.P5614578218388287376

namespace A219462

/-- `A000351(n)*A001906(n)` -/
def P5614578218388287376.Spec : Prop :=
  ∀ n, P5614578218388287376.a n = A219462 n

end A219462

/-! ## A219462.P1832388826779337596

`∑{#}[n-1, C(2*n-1-#, #)*5^n]`
-/

namespace A219462.P1832388826779337596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - 1 - (k : ℤ)).toNat k * 5 ^ n

end

end A219462.P1832388826779337596

namespace A219462

/-- `∑{#}[n-1, C(2*n-1-#, #)*5^n]` -/
def P1832388826779337596.Spec : Prop :=
  ∀ n, (P1832388826779337596.a n : ℤ) = A219462 n

end A219462

/-! ## A219462.P1217302417867529664

`A093131(2*n)`
-/

namespace A219462.P1217302417867529664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093131 (2 * n)

end

end A219462.P1217302417867529664

namespace A219462

/-- `A093131(2*n)` -/
def P1217302417867529664.Spec : Prop :=
  ∀ n, P1217302417867529664.a n = A219462 n

end A219462

/-! ## A219462.P17330837026859912041

`A112091(2*n)-1`
-/

namespace A219462.P17330837026859912041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112091 (2 * n) - 1

end

end A219462.P17330837026859912041

namespace A219462

/-- `A112091(2*n)-1` -/
def P17330837026859912041.Spec : Prop :=
  ∀ n, P17330837026859912041.a n = A219462 n

end A219462

/-! ## A219462.P390844168565976859

`5^n*A001906(n)`
-/

namespace A219462.P390844168565976859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A001906 n

end

end A219462.P390844168565976859

namespace A219462

/-- `5^n*A001906(n)` -/
def P390844168565976859.Spec : Prop :=
  ∀ n, P390844168565976859.a n = A219462 n

end A219462

/-! ## A219462.P12051220849930455497

`(A001611(2*n)-1)*5^n`
-/

namespace A219462.P12051220849930455497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 (2 * n) - 1) * (5 ^ n : ℤ)

end

end A219462.P12051220849930455497

namespace A219462

/-- `(A001611(2*n)-1)*5^n` -/
def P12051220849930455497.Spec : Prop :=
  ∀ n, P12051220849930455497.a n = A219462 n

end A219462

/-!
# A219463: Triangle read by rows: T(n,k) = 1 - A047999(n,k), 0 <= k <= n.

The programs for A219463, the canonical program `A219463.P16758991508588374760` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219463 has offset 0).

The definition of A219463 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219463.P16758991508588374760

`1-A047999(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A219463

/-- `1-A047999(n)` -/
def P16758991508588374760.Spec : Prop :=
  ∀ n, P16758991508588374760.a n = A219463 n

theorem P16758991508588374760.correct : P16758991508588374760.Spec := by
  intro n
  simp only [A219463]

end A219463

/-! ## A219463.P4052421958597199164

`1-A047999(C(row(n)+1, 2)+col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A219463.P4052421958597199164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A047999 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A219463.P4052421958597199164

namespace A219463

/-- `1-A047999(C(row(n)+1, 2)+col(n))` -/
def P4052421958597199164.Spec : Prop :=
  ∀ n, P4052421958597199164.a n = A219463 n

end A219463

/-! ## A219463.P13526373320285094591

`char[lt[-36, xor(T(n-1,k), T(n-1,k-1))]]` with `a(0)=-72`
-/

namespace A219463.P13526373320285094591
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -36

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-72] fun n f3 =>
  Int.xor (SequenceMachineLib.triUp f3 n) (SequenceMachineLib.triUpLeft f3 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A219463.P13526373320285094591

namespace A219463

/-- `char[lt[-36, xor(T(n-1,k), T(n-1,k-1))]]` -/
def P13526373320285094591.Spec : Prop :=
  ∀ n, (P13526373320285094591.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P6350937547575687255

`char[eq[0, xor(T(n-1,k), T(n-1,k-1))]]` with `a(0)=1, a(1)=1`
-/

namespace A219463.P6350937547575687255
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f3 =>
  Nat.xor (SequenceMachineLib.triUp f3 n) (SequenceMachineLib.triUpLeft f3 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A219463.P6350937547575687255

namespace A219463

/-- `char[eq[0, xor(T(n-1,k), T(n-1,k-1))]]` -/
def P6350937547575687255.Spec : Prop :=
  ∀ n, (P6350937547575687255.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P9084648230701460819

`1-∑{e}[xor(T(n-1,k-1), T(n-1,k)), #]` with `a(0)=2`
-/

namespace A219463.P9084648230701460819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.xor (SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A219463.P9084648230701460819

namespace A219463

/-- `1-∑{e}[xor(T(n-1,k-1), T(n-1,k)), #]` -/
def P9084648230701460819.Spec : Prop :=
  ∀ n, P9084648230701460819.a n = A219463 n

end A219463

/-! ## A219463.P14096270521219454883

`char[eq[0, abs(T(n-1,k)-T(n-1,k-1))]]` with `a(0)=1`
-/

namespace A219463.P14096270521219454883
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  |SequenceMachineLib.triUp f3 n - SequenceMachineLib.triUpLeft f3 n|

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A219463.P14096270521219454883

namespace A219463

/-- `char[eq[0, abs(T(n-1,k)-T(n-1,k-1))]]` -/
def P14096270521219454883.Spec : Prop :=
  ∀ n, (P14096270521219454883.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P11024841492384682662

`char[eq[0, dr(T(n-1,k-1)-T(n-1,k))]]` with `a(0)=-1`
-/

namespace A219463.P11024841492384682662
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  (SequenceMachineLib.digitalRoot (SequenceMachineLib.triUpLeft f3 n - SequenceMachineLib.triUp f3 n) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A219463.P11024841492384682662

namespace A219463

/-- `char[eq[0, dr(T(n-1,k-1)-T(n-1,k))]]` -/
def P11024841492384682662.Spec : Prop :=
  ∀ n, (P11024841492384682662.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P13200747801050455756

`(1+C(row(n), col(n)))%2`
-/

namespace A219463.P13200747801050455756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)) % 2

end

end A219463.P13200747801050455756

namespace A219463

/-- `(1+C(row(n), col(n)))%2` -/
def P13200747801050455756.Spec : Prop :=
  ∀ n, (P13200747801050455756.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P15574943811161567274

`1-C(row(n), col(n))%2`
-/

namespace A219463.P15574943811161567274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) % 2 : ℕ) : ℤ)

end

end A219463.P15574943811161567274

namespace A219463

/-- `1-C(row(n), col(n))%2` -/
def P15574943811161567274.Spec : Prop :=
  ∀ n, P15574943811161567274.a n = A219463 n

end A219463

/-! ## A219463.P4949740677004472383

`gcd(2, C(row(n), col(n)))-1`
-/

namespace A219463.P4949740677004472383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)) : ℤ) - 1

end

end A219463.P4949740677004472383

namespace A219463

/-- `gcd(2, C(row(n), col(n)))-1` -/
def P4949740677004472383.Spec : Prop :=
  ∀ n, P4949740677004472383.a n = A219463 n

end A219463

/-! ## A219463.P17553191882057711495

`A014473(n)%2`
-/

namespace A219463.P17553191882057711495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014473 n) 2

end

end A219463.P17553191882057711495

namespace A219463

/-- `A014473(n)%2` -/
def P17553191882057711495.Spec : Prop :=
  ∀ n, P17553191882057711495.a n = A219463 n

end A219463

/-! ## A219463.P16920775957242201315

`val(A080396(n), 2)`
-/

namespace A219463.P16920775957242201315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A080396 n).toNat 2

end

end A219463.P16920775957242201315

namespace A219463

/-- `val(A080396(n), 2)` -/
def P16920775957242201315.Spec : Prop :=
  ∀ n, (P16920775957242201315.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P10948027528778063036

`1-abs(A143200(n))`
-/

namespace A219463.P10948027528778063036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |A143200 n|

end

end A219463.P10948027528778063036

namespace A219463

/-- `1-abs(A143200(n))` -/
def P10948027528778063036.Spec : Prop :=
  ∀ n, P10948027528778063036.a n = A219463 n

end A219463

/-! ## A219463.P9889187763118856687

`1-abs(A166282(n))`
-/

namespace A219463.P9889187763118856687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |A166282 n|

end

end A219463.P9889187763118856687

namespace A219463

/-- `1-abs(A166282(n))` -/
def P9889187763118856687.Spec : Prop :=
  ∀ n, P9889187763118856687.a n = A219463 n

end A219463

/-! ## A219463.P1225494500213373226

`(1-A166279(n))²`
-/

namespace A219463.P1225494500213373226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A166279 n) ^ 2

end

end A219463.P1225494500213373226

namespace A219463

/-- `(1-A166279(n))²` -/
def P1225494500213373226.Spec : Prop :=
  ∀ n, P1225494500213373226.a n = A219463 n

end A219463

/-! ## A219463.P16850020643087188896

`log2(gcd(2, A007318(n)))`
-/

namespace A219463.P16850020643087188896
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A007318 n) : ℝ)

end

end A219463.P16850020643087188896

namespace A219463

/-- `log2(gcd(2, A007318(n)))` -/
def P16850020643087188896.Spec : Prop :=
  ∀ n, P16850020643087188896.a n = (A219463 n : ℝ)

end A219463

/-! ## A219463.P7611557360126043526

`ceil(A065040(n)/7)`
-/

namespace A219463.P7611557360126043526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A065040 n : ℚ) / 7⌉

end

end A219463.P7611557360126043526

namespace A219463

/-- `ceil(A065040(n)/7)` -/
def P7611557360126043526.Spec : Prop :=
  ∀ n, P7611557360126043526.a n = A219463 n

end A219463

/-! ## A219463.P10549600648712831771

`ceil(A050602(n)/15)`
-/

namespace A219463.P10549600648712831771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A050602 n : ℚ) / 15⌉

end

end A219463.P10549600648712831771

namespace A219463

/-- `ceil(A050602(n)/15)` -/
def P10549600648712831771.Spec : Prop :=
  ∀ n, P10549600648712831771.a n = A219463 n

end A219463

/-! ## A219463.P4154460862904100444

`char[A268232(n+1)]`
-/

namespace A219463.P4154460862904100444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A219463.P4154460862904100444

namespace A219463

/-- `char[A268232(n+1)]` -/
def P4154460862904100444.Spec : Prop :=
  ∀ n, (P4154460862904100444.a n : ℤ) = A219463 n

end A219463

/-! ## A219463.P7038151373915849145

`val(A008459(n)+2, 2)`
-/

namespace A219463.P7038151373915849145
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A008459 n + 2).toNat 2

end

end A219463.P7038151373915849145

namespace A219463

/-- `val(A008459(n)+2, 2)` -/
def P7038151373915849145.Spec : Prop :=
  ∀ n, (P7038151373915849145.a n : ℤ) = A219463 n

end A219463

/-!
# A219464: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X n array.

The programs for A219464, there is no canonical definition to state claims against.
-/

/-! ## A219464.P4481158485059661189

`A219471(∑[4*n]+1)`
-/

namespace A219464.P4481158485059661189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219464.P4481158485059661189

/-! ## A219464.P13644139546640043362

`∑{digits}[n, A219471(A001844(#))]`
-/

namespace A219464.P13644139546640043362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A219471 (A001844 x).toNat).sum

end

end A219464.P13644139546640043362

/-!
# A219465: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.

The programs for A219465, the canonical program `A219465.P16354928786312891708` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219465 has offset 1).

The definition of A219465 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219465.P16354928786312891708

`ogf((4-13x+19x^2-7x^3-8x^4+10x^5-2x^6-x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219465

/-- `ogf((4-13x+19x^2-7x^3-8x^4+10x^5-2x^6-x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P16354928786312891708.Spec : Prop :=
  ∀ n, P16354928786312891708.a n = A219465 (n + 1)

theorem P16354928786312891708.correct : P16354928786312891708.Spec := by
  intro n
  simp only [A219465, Nat.add_sub_cancel]

end A219465

/-! ## A219465.P5094380544876216649

`A219471(∑[2+n])`
-/

namespace A219465.P5094380544876216649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219465.P5094380544876216649

namespace A219465

/-- `A219471(∑[2+n])` -/
def P5094380544876216649.Spec : Prop :=
  ∀ n, P5094380544876216649.a n = A219465 (n + 1)

end A219465

/-! ## A219465.P4337056697762725182

`record[root(A219471(n+1), A205005(n+1))]`
-/

namespace A219465.P4337056697762725182
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A219471 (n + 1) : ℝ) ^ (1 / (A205005 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219465.P4337056697762725182

namespace A219465

/-- `record[root(A219471(n+1), A205005(n+1))]` -/
def P4337056697762725182.Spec : Prop :=
  ∀ n, P4337056697762725182.a n = (A219465 (n + 1) : ℝ)

end A219465

/-! ## A219465.P15110092793135563985

`record[A219471(A000096(∑{e}[n+1, #]+1))]`
-/

namespace A219465.P15110092793135563985
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (A000096 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219465.P15110092793135563985

namespace A219465

/-- `record[A219471(A000096(∑{e}[n+1, #]+1))]` -/
def P15110092793135563985.Spec : Prop :=
  ∀ n, P15110092793135563985.a n = A219465 (n + 1)

end A219465

/-!
# A219466: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX3 array.

The programs for A219466, there is no canonical definition to state claims against.
-/

/-! ## A219466.P11294878803162747406

`A219471(∑[n+3]+1)`
-/

namespace A219466.P11294878803162747406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219466.P11294878803162747406

/-!
# A219467: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX4 array.

The programs for A219467, there is no canonical definition to state claims against.
-/

/-! ## A219467.P10001696829275590661

`A219471(∑[n+4]+3)`
-/

namespace A219467.P10001696829275590661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219467.P10001696829275590661

/-!
# A219468: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX5 array.

The programs for A219468, there is no canonical definition to state claims against.
-/

/-! ## A219468.P15006504921976301940

`A219471(Δ[A264443(n)])`
-/

namespace A219468.P15006504921976301940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (f1 (n + 1) - f1 n).toNat

end

end A219468.P15006504921976301940

/-!
# A219469: Number of n X 6 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 6 array.

The programs for A219469, there is no canonical definition to state claims against.
-/

/-! ## A219469.P8001759385526814887

`A219471(A052905(3+n))`
-/

namespace A219469.P8001759385526814887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (A052905 (3 + n)).toNat

end

end A219469.P8001759385526814887

/-!
# A219470: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX7 array.

The programs for A219470, there is no canonical definition to state claims against.
-/

/-! ## A219470.P16686512265744954880

`A219471(A055999(n+4))`
-/

namespace A219470.P16686512265744954880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (A055999 (n + 4)).toNat

end

end A219470.P16686512265744954880

/-!
# A219472: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 2 X n array.

The programs for A219472, the canonical program `A219472.P11702738840336994807` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219472 has offset 1).

The definition of A219472 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219472.P11702738840336994807

`ogf((10-67x+221x^2-413x^3+424x^4-153x^5-91x^6+35x^7+124x^8-129x^9+49x^10-7x^11)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219472

/-- `ogf((10-67x+221x^2-413x^3+424x^4-153x^5-91x^6+35x^7+124x^8-129x^9+49x^10-7x^11)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P11702738840336994807.Spec : Prop :=
  ∀ n, P11702738840336994807.a n = A219472 (n + 1)

theorem P11702738840336994807.correct : P11702738840336994807.Spec := by
  intro n
  simp only [A219472, Nat.add_sub_cancel]

end A219472

/-! ## A219472.P2940042988013264386

`A219471(∑[n+1]+2)`
-/

namespace A219472.P2940042988013264386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219472.P2940042988013264386

namespace A219472

/-- `A219471(∑[n+1]+2)` -/
def P2940042988013264386.Spec : Prop :=
  ∀ n, P2940042988013264386.a n = A219472 (n + 1)

end A219472

/-! ## A219472.P14770352146994844443

`record[A106270(n)*A219471(n+3)]`
-/

namespace A219472.P14770352146994844443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106270 n * A219471 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219472.P14770352146994844443

namespace A219472

/-- `record[A106270(n)*A219471(n+3)]` -/
def P14770352146994844443.Spec : Prop :=
  ∀ n, P14770352146994844443.a n = A219472 (n + 1)

end A219472

/-! ## A219472.P13415229246424116100

`record[A167374(n)*A219471(n+3)]`
-/

namespace A219472.P13415229246424116100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167374 n * A219471 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219472.P13415229246424116100

namespace A219472

/-- `record[A167374(n)*A219471(n+3)]` -/
def P13415229246424116100.Spec : Prop :=
  ∀ n, P13415229246424116100.a n = A219472 (n + 1)

end A219472

/-! ## A219472.P3673833656347808723

`record[A219471(n+3)/A049444(n)]`
-/

namespace A219472.P3673833656347808723
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219471 (n + 3) : ℚ) / (A049444 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219472.P3673833656347808723

namespace A219472

/-- `record[A219471(n+3)/A049444(n)]` -/
def P3673833656347808723.Spec : Prop :=
  ∀ n, P3673833656347808723.a n = (A219472 (n + 1) : ℚ)

end A219472

/-!
# A219473: Number of 3Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 3Xn array.

The programs for A219473, there is no canonical definition to state claims against.
-/

/-! ## A219473.P17689028902271814214

`A219471(∑[n+2]+4)`
-/

namespace A219473.P17689028902271814214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219473.P17689028902271814214

/-!
# A219474: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 4Xn array.

The programs for A219474, there is no canonical definition to state claims against.
-/

/-! ## A219474.P14388982275443063225

`A219471(∑[n+3]+7)`
-/

namespace A219474.P14388982275443063225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219474.P14388982275443063225

/-!
# A219475: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 5Xn array.

The programs for A219475, there is no canonical definition to state claims against.
-/

/-! ## A219475.P14597147158569692541

`A219471(C(n+6, 2)-n)`
-/

namespace A219475.P14597147158569692541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (Nat.choose (n + 6) 2 - n)

end

end A219475.P14597147158569692541

/-!
# A219476: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 6Xn array.

The programs for A219476, there is no canonical definition to state claims against.
-/

/-! ## A219476.P10643347828990221410

`A219471(∑[n+5]+16)`
-/

namespace A219476.P10643347828990221410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A219476.P10643347828990221410

/-!
# A219477: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 7Xn array.

The programs for A219477, there is no canonical definition to state claims against.
-/

/-! ## A219477.P18368615881759325655

`A219471(A056119(n)+28)`
-/

namespace A219477.P18368615881759325655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219471 (A056119 n + 28).toNat

end

end A219477.P18368615881759325655

/-!
# A219478: Prime numbers that are the mean of 5 successive primes.

The programs for A219478, there is no canonical definition to state claims against.
-/

/-! ## A219478.P10816283425364249551

`p?[A219505(n+1)]`
-/

namespace A219478.P10816283425364249551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219478.P10816283425364249551

/-! ## A219478.P12255322353130747574

`p?[A298102(n+1)+2]`
-/

namespace A219478.P12255322353130747574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298102 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219478.P12255322353130747574

/-! ## A219478.P11696106064075947971

`filter[A219505(1+n), A010051(#)]`
-/

namespace A219478.P11696106064075947971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A219478.P11696106064075947971

/-! ## A219478.P13676055458809625525

`filter[A219505(n+1), A257531(#)]`
-/

namespace A219478.P13676055458809625525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A219478.P13676055458809625525

/-! ## A219478.P14065370944776881465

`filter[A219505(n+1), A323152(#)]`
-/

namespace A219478.P14065370944776881465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A219478.P14065370944776881465

/-! ## A219478.P326312843423897289

`filter[A219505(n+1), A323153(#)]`
-/

namespace A219478.P326312843423897289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A219478.P326312843423897289

/-! ## A219478.P14718835310093263502

`filter[A219505(n+1), A327861(#)]`
-/

namespace A219478.P14718835310093263502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A219478.P14718835310093263502

/-! ## A219478.P8943222863871271718

`filter[A219505(n+1), A340371(#)]`
-/

namespace A219478.P8943222863871271718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A219478.P8943222863871271718

/-! ## A219478.P10606001911065487524

`filter[A219505(n+1), A340374(#)]`
-/

namespace A219478.P10606001911065487524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A219478.P10606001911065487524

/-! ## A219478.P9804076868954699171

`filter[A219505(n+1), A351957(#)]`
-/

namespace A219478.P9804076868954699171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A219478.P9804076868954699171

/-! ## A219478.P5705187005455763254

`filter[A219505(n+1), A353670(#)]`
-/

namespace A219478.P5705187005455763254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A219478.P5705187005455763254

/-! ## A219478.P14386228923550612689

`filter[A219505(n+1), A353817(#)]`
-/

namespace A219478.P14386228923550612689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A219478.P14386228923550612689

/-! ## A219478.P8909446153148701249

`filter[A219505(n+1), A365716(#)]`
-/

namespace A219478.P8909446153148701249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A219478.P8909446153148701249

/-! ## A219478.P5860441459284993519

`filter[A219505(n+1), A379969(#)]`
-/

namespace A219478.P5860441459284993519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A219478.P5860441459284993519

/-! ## A219478.P10319907113610072240

`filter[A219505(n+1), A380467(#)]`
-/

namespace A219478.P10319907113610072240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A219478.P10319907113610072240

/-! ## A219478.P12734337050487649878

`record[A006530(A298102(n+1)+2)]`
-/

namespace A219478.P12734337050487649878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A298102 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219478.P12734337050487649878

/-! ## A219478.P11997709722164501956

`record[A020639(A298102(n+1)+2)]`
-/

namespace A219478.P11997709722164501956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A298102 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219478.P11997709722164501956

/-! ## A219478.P16450438365024664590

`record[A006530(or(1, A219505(n+1)))]`
-/

namespace A219478.P16450438365024664590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.lor 1 (A219505 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219478.P16450438365024664590

/-! ## A219478.P8224704173993265115

`record[A020639(or(1, A219505(n+1)))]`
-/

namespace A219478.P8224704173993265115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.lor 1 (A219505 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219478.P8224704173993265115

/-! ## A219478.P10432990324171905688

`∩[A000040(n+1), A219505(n+1)]`
-/

namespace A219478.P10432990324171905688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219478.P10432990324171905688

/-!
# A219479: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 1, 6, 7, 13, 20, 33, 53, ....

The programs for A219479, there is no canonical definition to state claims against.
-/

/-! ## A219479.P10217794455454723713

`A219481(A111495(1+n)-n)`
-/

namespace A219479.P10217794455454723713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219481 (A111495 (1 + n) - (n : ℤ)).toNat

end

end A219479.P10217794455454723713

/-!
# A219480: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 1, 7, 8, 15, 23, 38, ....

The programs for A219480, there is no canonical definition to state claims against.
-/

/-! ## A219480.P12989041402435273377

`A219484(eq[0, A219484(n+1)])`
-/

namespace A219480.P12989041402435273377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219484 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219480.P12989041402435273377

/-! ## A219480.P11826906965637200242

`A219481(A004777(n+1)%A326005(n))`
-/

namespace A219480.P11826906965637200242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219481 (Int.tmod (A004777 (n + 1)) (A326005 n)).toNat

end

end A219480.P11826906965637200242

/-!
# A219481: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 1, 8, 9, 17, 26, ....

The programs for A219481, there is no canonical definition to state claims against.
-/

/-! ## A219481.P2702020812011633765

`A219482(lt[A172293(n), A083720(n+3)])`
-/

namespace A219481.P2702020812011633765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172293 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083720 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219482 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A219481.P2702020812011633765

/-!
# A219483: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 2, 7, 9, 16, 25, 41, ....

The programs for A219483, there is no canonical definition to state claims against.
-/

/-! ## A219483.P4038099695777350713

`A280749(A353319(n+1)+A267895(3*n+5))`
-/

namespace A219483.P4038099695777350713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280749 (A353319 (n + 1) + A267895 (3 * n + 5)).toNat

end

end A219483.P4038099695777350713

/-! ## A219483.P11679542170533635860

`A370813(2*A007095(2*(n+2)))`
-/

namespace A219483.P11679542170533635860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370813 (2 * A007095 (2 * (n + 2))).toNat

end

end A219483.P11679542170533635860

/-! ## A219483.P13591099048834433999

`A263635(A313703(n))`
-/

namespace A219483.P13591099048834433999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263635 (A313703 n).toNat

end

end A219483.P13591099048834433999

/-! ## A219483.P13367370541341652397

`A025457(A175158(n+1))`
-/

namespace A219483.P13367370541341652397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025457 (A175158 (n + 1)).toNat

end

end A219483.P13367370541341652397

/-!
# A219484: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 2, 9, 11, 20, 31, 51, ....

The programs for A219484, there is no canonical definition to state claims against.
-/

/-! ## A219484.P9040921135790330951

`A010180(A343376(n+4))%A010168(n)`
-/

namespace A219484.P9040921135790330951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010180 (A343376 (n + 4)).toNat) (A010168 n)

end

end A219484.P9040921135790330951

/-! ## A219484.P7199148311073314167

`A010180(A224262(n+1))%A010168(n)`
-/

namespace A219484.P7199148311073314167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010180 (A224262 (n + 1)).toNat) (A010168 n)

end

end A219484.P7199148311073314167

/-! ## A219484.P14020321632849738457

`A020639(A003242(n))%A010168(n)`
-/

namespace A219484.P14020321632849738457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020639 (A003242 n).toNat) (A010168 n)

end

end A219484.P14020321632849738457

/-! ## A219484.P9378245273534616291

`A005899(A195049(2*n))%A010168(n)`
-/

namespace A219484.P9378245273534616291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005899 (A195049 (2 * n)).toNat) (A010168 n)

end

end A219484.P9378245273534616291

/-!
# A219485: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 3, 7, 10, 17, 27, 44, ....

The programs for A219485, there is no canonical definition to state claims against.
-/

/-! ## A219485.P8164573288362145179

`A219488(eq[0, A219488(1+n)])`
-/

namespace A219485.P8164573288362145179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219488 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219488 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219485.P8164573288362145179

/-! ## A219485.P10184413895861903425

`A216512(A056153(n+1))`
-/

namespace A219485.P10184413895861903425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216512 (A056153 (n + 1)).toNat

end

end A219485.P10184413895861903425

/-! ## A219485.P13080093523693577585

`A033778(A323227(n))`
-/

namespace A219485.P13080093523693577585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033778 (A323227 n).toNat

end

end A219485.P13080093523693577585

/-! ## A219485.P4557965704906450274

`A033772(A007053(n+1))`
-/

namespace A219485.P4557965704906450274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033772 (A007053 (n + 1)).toNat

end

end A219485.P4557965704906450274

/-! ## A219485.P18325851687696274058

`A112378(A153439(n+1))`
-/

namespace A219485.P18325851687696274058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112378 (A153439 (n + 1)).toNat

end

end A219485.P18325851687696274058

/-!
# A219486: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 3, 8, 11, 19, 30, 49, ....

The programs for A219486, there is no canonical definition to state claims against.
-/

/-! ## A219486.P7023385642846739732

`A060632(A050228(n+1))%A010145(n)`
-/

namespace A219486.P7023385642846739732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060632 (A050228 (n + 1)).toNat) (A010145 n)

end

end A219486.P7023385642846739732

/-! ## A219486.P18098735183289899771

`and(A210850(A340060(n+3)), A340061(n+1))`
-/

namespace A219486.P18098735183289899771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A210850 (A340060 (n + 3)).toNat) (A340061 (n + 1))

end

end A219486.P18098735183289899771

/-! ## A219486.P8305752552262091737

`val(A059143(A061418(n+1)), 4)`
-/

namespace A219486.P8305752552262091737
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A059143 (A061418 (n + 1)).toNat).toNat 4

end

end A219486.P8305752552262091737

/-! ## A219486.P18307563238030007484

`A097331(A085058(A070885(n+1)))`
-/

namespace A219486.P18307563238030007484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (A085058 (A070885 (n + 1)).toNat).toNat

end

end A219486.P18307563238030007484

/-! ## A219486.P11246332916371361915

`A115060(A027379(n))%A040217(n)`
-/

namespace A219486.P11246332916371361915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115060 (A027379 n).toNat) (A040217 n)

end

end A219486.P11246332916371361915

/-!
# A219487: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 4, 3, 7, 10, 17, 27, ....

The programs for A219487, there is no canonical definition to state claims against.
-/

/-! ## A219487.P3079757872238300374

`A219492(eq[0, A219488(n+2)])`
-/

namespace A219487.P3079757872238300374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219488 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219492 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219487.P3079757872238300374

/-! ## A219487.P6343569295792858477

`A028958(A056371(n+1))%3`
-/

namespace A219487.P6343569295792858477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028958 (A056371 (n + 1)).toNat) 3

end

end A219487.P6343569295792858477

/-! ## A219487.P15326463033695723015

`A320655(A279958(n)+A139250(n))`
-/

namespace A219487.P15326463033695723015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320655 (A279958 n + A139250 n).toNat

end

end A219487.P15326463033695723015

/-! ## A219487.P15088624848683591628

`A168570(A178833(n+2))`
-/

namespace A219487.P15088624848683591628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168570 (A178833 (n + 2)).toNat

end

end A219487.P15088624848683591628

/-!
# A219488: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 4, 9, 13, 22, 35, 57, ....

The programs for A219488, there is no canonical definition to state claims against.
-/

/-! ## A219488.P8668509751232238190

`and(A302242(2*n+3), A327125(n+3))`
-/

namespace A219488.P8668509751232238190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A302242 (2 * n + 3)) (A327125 (n + 3))

end

end A219488.P8668509751232238190

/-! ## A219488.P14042735710480724921

`and(A112607(A306600(n)), A235151(n+1))`
-/

namespace A219488.P14042735710480724921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112607 (A306600 n).toNat) (A235151 (n + 1))

end

end A219488.P14042735710480724921

/-! ## A219488.P5275398404606935819

`A019269(A258023(n+1))^A296193(A082991(n+1))`
-/

namespace A219488.P5275398404606935819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019269 (A258023 (n + 1)).toNat : ℚ) ^ (A296193 (A082991 (n + 1)).toNat : ℤ)

end

end A219488.P5275398404606935819

/-! ## A219488.P10381954668769669483

`A193796(A246647(n+1))%3`
-/

namespace A219488.P10381954668769669483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A193796 (A246647 (n + 1)).toNat) 3

end

end A219488.P10381954668769669483

/-! ## A219488.P11341573613991571390

`val(A188434(A084920(n+1)), 5)`
-/

namespace A219488.P11341573613991571390
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A188434 (A084920 (n + 1)).toNat).toNat 5

end

end A219488.P11341573613991571390

/-!
# A219489: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 5, 1, 6, 7, 13, 20, ....

The programs for A219489, there is no canonical definition to state claims against.
-/

/-! ## A219489.P4881155359143632988

`A051168(n+11)%A063647(A214271(n+9))`
-/

namespace A219489.P4881155359143632988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051168 (n + 11)) (A063647 (A214271 (n + 9)).toNat)

end

end A219489.P4881155359143632988

/-! ## A219489.P4078079542061813371

`A077267(A008611(A022096(n)))`
-/

namespace A219489.P4078079542061813371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 (A008611 (A022096 n).toNat).toNat

end

end A219489.P4078079542061813371

/-! ## A219489.P14490760700532113100

`A219493(lt[A219539(3*(n+3)), A219514(n+1)])`
-/

namespace A219489.P14490760700532113100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219539 (3 * (n + 3))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219493 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A219489.P14490760700532113100

/-!
# A219490: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 5, 2, 7, 9, 16, 25, ....

The programs for A219490, there is no canonical definition to state claims against.
-/

/-! ## A219490.P12907816242319185176

`A209032(n+1)%A166198(A135814(n))`
-/

namespace A219490.P12907816242319185176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209032 (n + 1)) (A166198 (A135814 n).toNat)

end

end A219490.P12907816242319185176

/-! ## A219490.P8452517599191473788

`A089309(lcm(A156815(n), A349782(n+2)))`
-/

namespace A219490.P8452517599191473788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (Int.lcm (A156815 n) (A349782 (n + 2)))

end

end A219490.P8452517599191473788

/-! ## A219490.P18241562827807032311

`A333627(A374700(n)*A375124(3*n+1))`
-/

namespace A219490.P18241562827807032311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333627 (A374700 n * A375124 (3 * n + 1)).toNat

end

end A219490.P18241562827807032311

/-! ## A219490.P14909866223461393399

`A263635(A004474(n)+12)`
-/

namespace A219490.P14909866223461393399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263635 (A004474 n + 12).toNat

end

end A219490.P14909866223461393399

/-! ## A219490.P9205878219533903564

`A269911(A004479(n))%5`
-/

namespace A219490.P9205878219533903564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269911 (A004479 n).toNat) 5

end

end A219490.P9205878219533903564

/-!
# A219491: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 5, 3, 8, 11, 19, 30, ....

The programs for A219491, there is no canonical definition to state claims against.
-/

/-! ## A219491.P12837972816809287537

`A125203(A151795(n)+A005247(n))`
-/

namespace A219491.P12837972816809287537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125203 (A151795 n + A005247 n).toNat

end

end A219491.P12837972816809287537

/-! ## A219491.P17308801085535961602

`A036552(A247260(n+1))%A260454(n+1)`
-/

namespace A219491.P17308801085535961602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036552 (A247260 (n + 1)).toNat) (A260454 (n + 1))

end

end A219491.P17308801085535961602

/-! ## A219491.P172060286139680734

`A287240(7*A004136(n+2))`
-/

namespace A219491.P172060286139680734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287240 (7 * A004136 (n + 2)).toNat

end

end A219491.P172060286139680734

/-! ## A219491.P15289195741225375904

`A191250(A055048(n+1)%A046410(n+1))`
-/

namespace A219491.P15289195741225375904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191250 (Int.tmod (A055048 (n + 1)) (A046410 (n + 1))).toNat

end

end A219491.P15289195741225375904

/-! ## A219491.P4627564058442226104

`A073091(A327293(n))`
-/

namespace A219491.P4627564058442226104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073091 (A327293 (n + 55)).toNat

end

end A219491.P4627564058442226104

/-!
# A219492: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 5, 4, 9, 13, 22, 35, ....

The programs for A219492, there is no canonical definition to state claims against.
-/

/-! ## A219492.P9758904465342443024

`val(A020632(2*(n+1))+3, 10)`
-/

namespace A219492.P9758904465342443024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A020632 (2 * (n + 1)) + 3).toNat 10

end

end A219492.P9758904465342443024

/-! ## A219492.P9266698968597987692

`A200245(gcd(A000194(n), A246119(n)))`
-/

namespace A219492.P9266698968597987692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200245 (Int.gcd (A000194 n) (A246119 n))

end

end A219492.P9266698968597987692

/-! ## A219492.P3158587173146251150

`A083893(A273425(3*n+2)*A273429(2*n+3))`
-/

namespace A219492.P3158587173146251150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083893 (A273425 (3 * n + 2) * A273429 (2 * n + 3)).toNat

end

end A219492.P3158587173146251150

/-! ## A219492.P7620913275859638084

`A092078(p?[A264994(n)]+1)`
-/

namespace A219492.P7620913275859638084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264994 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092078 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat

end

end A219492.P7620913275859638084

/-! ## A219492.P683749538120239695

`val(A316841(A068564(n+1)), 4)`
-/

namespace A219492.P683749538120239695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A316841 (A068564 (n + 1)).toNat).toNat 4

end

end A219492.P683749538120239695

/-!
# A219493: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 6, 1, 7, 8, 15, 23, ....

The programs for A219493, there is no canonical definition to state claims against.
-/

/-! ## A219493.P15676343552867568018

`A219494(floor(A306683(2*n+1)/4))`
-/

namespace A219493.P15676343552867568018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219494 ⌊(A306683 (2 * n + 1) : ℚ) / 4⌋.toNat

end

end A219493.P15676343552867568018

/-!
# A219494: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 7, 1, 8, 9, 17, 26, ....

The programs for A219494, there is no canonical definition to state claims against.
-/

/-! ## A219494.P9630972987618638672

`A219496(A000196(∑[A256680(n)]))`
-/

namespace A219494.P9630972987618638672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219496 (A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A219494.P9630972987618638672

/-! ## A219494.P12325629084963614801

`A219496(A000196(A256680(∑[n])))`
-/

namespace A219494.P12325629084963614801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219496 (A000196 (A256680 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat).toNat

end

end A219494.P12325629084963614801

/-!
# A219495: Number of representations of n as a sum of distinct elements of the generalized Fibonacci sequence beginning 7, 2, 9, 11, 20, 31, 51, ....

The programs for A219495, there is no canonical definition to state claims against.
-/

/-! ## A219495.P16081703373197301607

`A053692(or(A095321(n+1), A095324(n+1)))`
-/

namespace A219495.P16081703373197301607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053692 (Int.lor (A095321 (n + 1)) (A095324 (n + 1))).toNat

end

end A219495.P16081703373197301607

/-! ## A219495.P1497410737341435062

`A108731(A008288(2*n+3)*A131689(n))`
-/

namespace A219495.P1497410737341435062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108731 (A008288 (2 * n + 3) * A131689 n).toNat

end

end A219495.P1497410737341435062

/-! ## A219495.P16882899551984919343

`A153719(n+1)%A165003(A000037(n+1))`
-/

namespace A219495.P16882899551984919343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153719 (n + 1)) (A165003 (A000037 (n + 1)).toNat)

end

end A219495.P16882899551984919343

/-! ## A219495.P5156058426166942169

`A186825(2*n+1)%A058288(A189398(n+1))`
-/

namespace A219495.P5156058426166942169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A186825 (2 * n + 1)) (A058288 (A189398 (n + 1)).toNat)

end

end A219495.P5156058426166942169

/-! ## A219495.P15249925468895261372

`A007814(A235117(2*n+1)+1)`
-/

namespace A219495.P15249925468895261372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A235117 (2 * n + 1) + 1).toNat

end

end A219495.P15249925468895261372

/-!
# A219497: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X n array.

The programs for A219497, there is no canonical definition to state claims against.
-/

/-! ## A219497.P16671586135710068947

`A219502(∑[4*n]+1)`
-/

namespace A219497.P16671586135710068947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219497.P16671586135710068947

/-! ## A219497.P10722571445567363575

`record[A219502(Δ[A235355(n)])]`
-/

namespace A219497.P10722571445567363575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219497.P10722571445567363575

/-! ## A219497.P16343126437142615791

`record[A219502(A330613(n+1))]`
-/

namespace A219497.P16343126437142615791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219497.P16343126437142615791

/-! ## A219497.P3481136853021942746

`record[gcd(A003987(n), A219502(n+1))]`
-/

namespace A219497.P3481136853021942746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A219502 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219497.P3481136853021942746

/-!
# A219498: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X 4 array.

The programs for A219498, the canonical program `A219498.P8036053599156951691` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219498 has offset 1).

The definition of A219498 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219498.P8672844393995237261

`ogf((4-9x+14x^2-11x^3+2x^4+x^5)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A219498.P8672844393995237261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -9, 14, -11, 2, 1] [1, -4, 6, -4, 1] n

end

end A219498.P8672844393995237261

namespace A219498

/-- `ogf((4-9x+14x^2-11x^3+2x^4+x^5)/(1-4x+6x^2-4x^3+x^4))` -/
def P8672844393995237261.Spec : Prop :=
  ∀ n, P8672844393995237261.a n = A219498 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8672844393995237261.correct : P8672844393995237261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219498, Nat.add_sub_cancel, A219498.P8672844393995237261.a, A219498.P8036053599156951691.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219498

/-! ## A219498.P8036053599156951691

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=4, a(1)=7, a(2)=18, a(3)=35, a(4)=58, a(5)=88`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219498

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8036053599156951691.Spec : Prop :=
  ∀ n, P8036053599156951691.a n = A219498 (n + 1)

theorem P8036053599156951691.correct : P8036053599156951691.Spec := by
  intro n
  simp only [A219498, Nat.add_sub_cancel]

end A219498

/-! ## A219498.P954407261069874391

`A008486(abs(1-n))+A005286(n)`
-/

namespace A219498.P954407261069874391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 |1 - (n : ℤ)|.toNat + A005286 n

end

end A219498.P954407261069874391

namespace A219498

/-- `A008486(abs(1-n))+A005286(n)` -/
def P954407261069874391.Spec : Prop :=
  ∀ n, P954407261069874391.a n = A219498 (n + 1)

end A219498

/-! ## A219498.P11665297662089904450

`∑[A167614(n+1)-A095121(C(2, n))]`
-/

namespace A219498.P11665297662089904450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (n + 1) - A095121 (Nat.choose 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219498.P11665297662089904450

namespace A219498

/-- `∑[A167614(n+1)-A095121(C(2, n))]` -/
def P11665297662089904450.Spec : Prop :=
  ∀ n, P11665297662089904450.a n = A219498 (n + 1)

end A219498

/-! ## A219498.P18155201243111489908

`∑[A055998(n)+6-A095121(C(2, n))]`
-/

namespace A219498.P18155201243111489908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 n + 6 - A095121 (Nat.choose 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219498.P18155201243111489908

namespace A219498

/-- `∑[A055998(n)+6-A095121(C(2, n))]` -/
def P18155201243111489908.Spec : Prop :=
  ∀ n, P18155201243111489908.a n = A219498 (n + 1)

end A219498

/-! ## A219498.P5358635550493730645

`∑[A167499(n)+n-A095121(C(2, n))]`
-/

namespace A219498.P5358635550493730645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 n + (n : ℤ) - A095121 (Nat.choose 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219498.P5358635550493730645

namespace A219498

/-- `∑[A167499(n)+n-A095121(C(2, n))]` -/
def P5358635550493730645.Spec : Prop :=
  ∀ n, P5358635550493730645.a n = A219498 (n + 1)

end A219498

/-! ## A219498.P16457053836329362747

`∑[∑[n+4]]-A285766(n+1)`
-/

namespace A219498.P16457053836329362747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A285766 (n + 1)

end

end A219498.P16457053836329362747

namespace A219498

/-- `∑[∑[n+4]]-A285766(n+1)` -/
def P16457053836329362747.Spec : Prop :=
  ∀ n, P16457053836329362747.a n = A219498 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16457053836329362747.correct : P16457053836329362747.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219498] [A219498.P16457053836329362747.f2, A219498.P16457053836329362747.f1, A219498.P16457053836329362747.a, A219498.P8036053599156951691.a] [A285766, A285766.P12349092431634229424.a]

end A219498

/-! ## A219498.P9094367247369668809

`A292576(A113127(n))+A008778(n)`
-/

namespace A219498.P9094367247369668809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292576 (A113127 n).toNat + A008778 n

end

end A219498.P9094367247369668809

namespace A219498

/-- `A292576(A113127(n))+A008778(n)` -/
def P9094367247369668809.Spec : Prop :=
  ∀ n, P9094367247369668809.a n = A219498 (n + 1)

end A219498

/-!
# A219499: Number of n X 5 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X 5 array.

The programs for A219499, the canonical program `A219499.P12666024461612089075` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219499 has offset 1).

The definition of A219499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219499.P10838691785577904103

`ogf((5-16x+31x^2-32x^3+12x^4+4x^5-3x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219499.P10838691785577904103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -16, 31, -32, 12, 4, -3] [1, -5, 10, -10, 5, -1] n

end

end A219499.P10838691785577904103

namespace A219499

/-- `ogf((5-16x+31x^2-32x^3+12x^4+4x^5-3x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10838691785577904103.Spec : Prop :=
  ∀ n, P10838691785577904103.a n = A219499 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10838691785577904103.correct : P10838691785577904103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219499, Nat.add_sub_cancel, A219499.P10838691785577904103.a, A219499.P12666024461612089075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219499

/-! ## A219499.P12666024461612089075

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=5, a(1)=9, a(2)=26, a(3)=58, a(4)=107, a(5)=179, a(6)=281`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219499

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P12666024461612089075.Spec : Prop :=
  ∀ n, P12666024461612089075.a n = A219499 (n + 1)

theorem P12666024461612089075.correct : P12666024461612089075.Spec := by
  intro n
  simp only [A219499, Nat.add_sub_cancel]

end A219499

/-! ## A219499.P819178592085054871

`A219502(∑[2*a(n-1)-a(n-2)])` with `a(0)=15, a(1)=5, a(2)=6`
-/

namespace A219499.P819178592085054871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15, 5, 6] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A219499.P819178592085054871

namespace A219499

/-- `A219502(∑[2*a(n-1)-a(n-2)])` -/
def P819178592085054871.Spec : Prop :=
  ∀ n, P819178592085054871.a n = A219499 (n + 1)

end A219499

