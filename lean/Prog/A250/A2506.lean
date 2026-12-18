import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C008
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A250600: Number of (n+2)X(7+2) 0..2 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250600, there is no canonical definition to state claims against.
-/

/-! ## A250600.P12317418380012806324

`A250868(A141214(n)+7)`
-/

namespace A250600.P12317418380012806324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (A141214 n + 7).toNat

end

end A250600.P12317418380012806324

/-!
# A250602: Numbers k whose reversal divides the reversal of k+1.

The programs for A250602, there is no canonical definition to state claims against.
-/

/-! ## A250602.P1390875945176443836

`eq[A004086(n), A103159(n+1)]`
-/

namespace A250602.P1390875945176443836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103159 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250602.P1390875945176443836

/-! ## A250602.P2772735964247873804

`eq[A004185(n), A103159(n+1)]`
-/

namespace A250602.P2772735964247873804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103159 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250602.P2772735964247873804

/-! ## A250602.P10189102409906605202

`eq[A103159(n+1)+n, A056964(n)]`
-/

namespace A250602.P10189102409906605202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103159 (n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056964 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250602.P10189102409906605202

/-! ## A250602.P15763567496480673946

`eq[n-A056965(n), A103159(n+1)]`
-/

namespace A250602.P15763567496480673946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056965 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103159 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250602.P15763567496480673946

/-! ## A250602.P12468634647969194940

`eq[xor(n, A256756(n)), A103159(n+1)]`
-/

namespace A250602.P12468634647969194940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A256756 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103159 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250602.P12468634647969194940

/-!
# A250604: Number of (n+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250604, there is no canonical definition to state claims against.
-/

/-! ## A250604.P375670534103638446

`A250611(∑[4*n]+1)`
-/

namespace A250604.P375670534103638446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250604.P375670534103638446

/-! ## A250604.P10642836572866679199

`record[A250611(Δ[A235355(n)])]`
-/

namespace A250604.P10642836572866679199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250604.P10642836572866679199

/-!
# A250605: Number of (n+1) X (2+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250605, the canonical program `A250605.P10809356307779175444` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250605 has offset 1).

The definition of A250605 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250605.P10809356307779175444

`36*2^n+(n+1)²-(n+1)-10`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250605

/-- `36*2^n+(n+1)²-(n+1)-10` -/
def P10809356307779175444.Spec : Prop :=
  ∀ n, P10809356307779175444.a n = A250605 (n + 1)

theorem P10809356307779175444.correct : P10809356307779175444.Spec := by
  intro n
  simp only [A250605, Nat.add_sub_cancel]

end A250605

/-! ## A250605.P13442107581750364989

`ogf((26-66x+54x^2-16x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250605.P13442107581750364989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [26, -66, 54, -16] [1, -5, 9, -7, 2] n

end

end A250605.P13442107581750364989

namespace A250605

/-- `ogf((26-66x+54x^2-16x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P13442107581750364989.Spec : Prop :=
  ∀ n, P13442107581750364989.a n = A250605 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13442107581750364989.correct : P13442107581750364989.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250605, Nat.add_sub_cancel, A250605.P13442107581750364989.a, A250605.P10809356307779175444.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250605

/-! ## A250605.P15382926687987097352

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=26, a(1)=64, a(2)=140, a(3)=290`
-/

namespace A250605.P15382926687987097352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [26, 64, 140, 290] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A250605.P15382926687987097352

namespace A250605

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P15382926687987097352.Spec : Prop :=
  ∀ n, P15382926687987097352.a n = A250605 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15382926687987097352.correct : P15382926687987097352.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A250605, Nat.add_sub_cancel, A250605.P15382926687987097352.a, A250605.P10809356307779175444.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A250605, Nat.add_sub_cancel, A250605.P15382926687987097352.a, A250605.P10809356307779175444.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250605

/-!
# A250606: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250606, the canonical program `A250606.P8227472187256811688` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250606 has offset 1).

The definition of A250606 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250606.P8227472187256811688

`64*2^n+5*(n+1)²+4*(n+1)-16`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250606

/-- `64*2^n+5*(n+1)²+4*(n+1)-16` -/
def P8227472187256811688.Spec : Prop :=
  ∀ n, P8227472187256811688.a n = A250606 (n + 1)

theorem P8227472187256811688.correct : P8227472187256811688.Spec := by
  intro n
  simp only [A250606, Nat.add_sub_cancel]

end A250606

/-! ## A250606.P1023194030302317768

`ogf((57-145x+110x^2-32x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250606.P1023194030302317768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [57, -145, 110, -32] [1, -5, 9, -7, 2] n

end

end A250606.P1023194030302317768

namespace A250606

/-- `ogf((57-145x+110x^2-32x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P1023194030302317768.Spec : Prop :=
  ∀ n, P1023194030302317768.a n = A250606 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1023194030302317768.correct : P1023194030302317768.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250606, Nat.add_sub_cancel, A250606.P1023194030302317768.a, A250606.P8227472187256811688.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250606

/-! ## A250606.P40475270018186173

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=57, a(1)=140, a(2)=297, a(3)=592`
-/

namespace A250606.P40475270018186173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [57, 140, 297, 592] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A250606.P40475270018186173

namespace A250606

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P40475270018186173.Spec : Prop :=
  ∀ n, P40475270018186173.a n = A250606 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P40475270018186173.correct : P40475270018186173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A250606, Nat.add_sub_cancel, A250606.P40475270018186173.a, A250606.P8227472187256811688.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A250606, Nat.add_sub_cancel, A250606.P40475270018186173.a, A250606.P8227472187256811688.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250606

/-! ## A250606.P8755104813611449789

`A250611(∑[n+2]+4)`
-/

namespace A250606.P8755104813611449789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250606.P8755104813611449789

namespace A250606

/-- `A250611(∑[n+2]+4)` -/
def P8755104813611449789.Spec : Prop :=
  ∀ n, P8755104813611449789.a n = A250606 (n + 1)

end A250606

/-! ## A250606.P11010920257221775115

`record[A250611(n+4)/A219002(n+1)]`
-/

namespace A250606.P11010920257221775115
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250611 (n + 4) : ℚ) / (A219002 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250606.P11010920257221775115

namespace A250606

/-- `record[A250611(n+4)/A219002(n+1)]` -/
def P11010920257221775115.Spec : Prop :=
  ∀ n, P11010920257221775115.a n = (A250606 (n + 1) : ℚ)

end A250606

/-!
# A250607: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250607, the canonical program `A250607.P17725678331929918653` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250607 has offset 1).

The definition of A250607 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250607.P17725678331929918653

`100*2^n+16*(n+1)²+22*(n+1)-18`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250607

/-- `100*2^n+16*(n+1)²+22*(n+1)-18` -/
def P17725678331929918653.Spec : Prop :=
  ∀ n, P17725678331929918653.a n = A250607 (n + 1)

theorem P17725678331929918653.correct : P17725678331929918653.Spec := by
  intro n
  simp only [A250607, Nat.add_sub_cancel]

end A250607

/-! ## A250607.P12123171140701494421

`ogf((120-310x+222x^2-64x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250607.P12123171140701494421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [120, -310, 222, -64] [1, -5, 9, -7, 2] n

end

end A250607.P12123171140701494421

namespace A250607

/-- `ogf((120-310x+222x^2-64x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P12123171140701494421.Spec : Prop :=
  ∀ n, P12123171140701494421.a n = A250607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12123171140701494421.correct : P12123171140701494421.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250607, Nat.add_sub_cancel, A250607.P12123171140701494421.a, A250607.P17725678331929918653.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250607

/-! ## A250607.P8625103863438956859

`A250611(∑[n+3]+7)`
-/

namespace A250607.P8625103863438956859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250607.P8625103863438956859

namespace A250607

/-- `A250611(∑[n+3]+7)` -/
def P8625103863438956859.Spec : Prop :=
  ∀ n, P8625103863438956859.a n = A250607 (n + 1)

end A250607

/-!
# A250608: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250608, the canonical program `A250608.P10006167449874516969` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250608 has offset 1).

The definition of A250608 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250608.P10006167449874516969

`144*2^n+42*(n+1)²+69*(n+1)-8`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250608

/-- `144*2^n+42*(n+1)²+69*(n+1)-8` -/
def P10006167449874516969.Spec : Prop :=
  ∀ n, P10006167449874516969.a n = A250608 (n + 1)

theorem P10006167449874516969.correct : P10006167449874516969.Spec := by
  intro n
  simp only [A250608, Nat.add_sub_cancel]

end A250608

/-! ## A250608.P4552032547822104651

`ogf((247-649x+446x^2-128x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250608.P4552032547822104651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [247, -649, 446, -128] [1, -5, 9, -7, 2] n

end

end A250608.P4552032547822104651

namespace A250608

/-- `ogf((247-649x+446x^2-128x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P4552032547822104651.Spec : Prop :=
  ∀ n, P4552032547822104651.a n = A250608 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4552032547822104651.correct : P4552032547822104651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250608, Nat.add_sub_cancel, A250608.P4552032547822104651.a, A250608.P10006167449874516969.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250608

/-! ## A250608.P8797341233920118047

`A250611(∑[n+4]+11)`
-/

namespace A250608.P8797341233920118047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250608.P8797341233920118047

namespace A250608

/-- `A250611(∑[n+4]+11)` -/
def P8797341233920118047.Spec : Prop :=
  ∀ n, P8797341233920118047.a n = A250608 (n + 1)

end A250608

/-!
# A250609: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250609, the canonical program `A250609.P17530561266331158023` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250609 has offset 1).

The definition of A250609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250609.P17530561266331158023

`196*2^n+99*(n+1)²+177*(n+1)+30`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250609

/-- `196*2^n+99*(n+1)²+177*(n+1)+30` -/
def P17530561266331158023.Spec : Prop :=
  ∀ n, (P17530561266331158023.a n : ℤ) = A250609 (n + 1)

theorem P17530561266331158023.correct : P17530561266331158023.Spec := by
  intro n
  simp only [A250609, Nat.add_sub_cancel]

end A250609

/-! ## A250609.P7709222376580910235

`A250611(∑[n+5]+16)`
-/

namespace A250609.P7709222376580910235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250609.P7709222376580910235

namespace A250609

/-- `A250611(∑[n+5]+16)` -/
def P7709222376580910235.Spec : Prop :=
  ∀ n, P7709222376580910235.a n = A250609 (n + 1)

end A250609

/-!
# A250610: Number of (n+1) X (7+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250610, the canonical program `A250610.P11073064587794010919` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250610 has offset 1).

The definition of A250610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250610.P11073064587794010919

`128+2^(7+n+1)+410*(n+1)+219*(n+1)²`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250610

/-- `128+2^(7+n+1)+410*(n+1)+219*(n+1)²` -/
def P11073064587794010919.Spec : Prop :=
  ∀ n, (P11073064587794010919.a n : ℤ) = A250610 (n + 1)

theorem P11073064587794010919.correct : P11073064587794010919.Spec := by
  intro n
  simp only [A250610, Nat.add_sub_cancel]

end A250610

/-! ## A250610.P703135834249285050

`A250611(C(n+7, 2)+7)`
-/

namespace A250610.P703135834249285050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250611 (Nat.choose (n + 7) 2 + 7)

end

end A250610.P703135834249285050

namespace A250610

/-- `A250611(C(n+7, 2)+7)` -/
def P703135834249285050.Spec : Prop :=
  ∀ n, P703135834249285050.a n = A250610 (n + 1)

end A250610

/-!
# A250611: T(n,k)=Number of (n+1)X(k+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250611, there is no canonical definition to state claims against.
-/

/-! ## A250611.P1699493506583993958

`A337125(xor(6, A251201(n+1)))`
-/

namespace A250611.P1699493506583993958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337125 (Int.xor 6 (A251201 (n + 1))).toNat

end

end A250611.P1699493506583993958

/-!
# A250612: Number of (n+1)X(n+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250612, there is no canonical definition to state claims against.
-/

/-! ## A250612.P15175990419143526686

`A250620(∑[4*n]+1)`
-/

namespace A250612.P15175990419143526686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250612.P15175990419143526686

/-!
# A250613: Number of (n+1)X(1+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250613, the canonical program `A250613.P2999142405487198393` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250613 has offset 1).

The definition of A250613 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 162 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250613.P2999142405487198393

`(∑[A094687(n+4)]+3)²`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250613

/-- `(∑[A094687(n+4)]+3)²` -/
def P2999142405487198393.Spec : Prop :=
  ∀ n, P2999142405487198393.a n = A250613 (n + 1)

theorem P2999142405487198393.correct : P2999142405487198393.Spec := by
  intro n
  simp only [A250613, Nat.add_sub_cancel]

end A250613

/-! ## A250613.P6163561899646973333

`(A020695(n+4)-A005578(n+6))²`
-/

namespace A250613.P6163561899646973333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020695 (n + 4) - A005578 (n + 6)) ^ 2

end

end A250613.P6163561899646973333

namespace A250613

/-- `(A020695(n+4)-A005578(n+6))²` -/
def P6163561899646973333.Spec : Prop :=
  ∀ n, P6163561899646973333.a n = A250613 (n + 1)

end A250613

/-! ## A250613.P11978493524490685236

`(A000975(n+5)-A000071(n+7))²`
-/

namespace A250613.P11978493524490685236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000975 (n + 5) - A000071 (n + 7)) ^ 2

end

end A250613.P11978493524490685236

namespace A250613

/-- `(A000975(n+5)-A000071(n+7))²` -/
def P11978493524490685236.Spec : Prop :=
  ∀ n, P11978493524490685236.a n = A250613 (n + 1)

end A250613

/-! ## A250613.P8813093939428511060

`A250620(∑[n]+1)`
-/

namespace A250613.P8813093939428511060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250613.P8813093939428511060

namespace A250613

/-- `A250620(∑[n]+1)` -/
def P8813093939428511060.Spec : Prop :=
  ∀ n, P8813093939428511060.a n = A250613 (n + 1)

end A250613

/-! ## A250613.P13052840966781391218

`record[A250620(n+1)/A022169(n)]`
-/

namespace A250613.P13052840966781391218
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250620 (n + 1) : ℚ) / (A022169 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250613.P13052840966781391218

namespace A250613

/-- `record[A250620(n+1)/A022169(n)]` -/
def P13052840966781391218.Spec : Prop :=
  ∀ n, P13052840966781391218.a n = (A250613 (n + 1) : ℚ)

end A250613

/-!
# A250614: Number of (n+1)X(2+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250614, there is no canonical definition to state claims against.
-/

/-! ## A250614.P17151482938289950631

`A250620(∑[n+1]+2)`
-/

namespace A250614.P17151482938289950631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250614.P17151482938289950631

/-! ## A250614.P7091073224046311118

`record[A250620(abs(A201163(n)))]`
-/

namespace A250614.P7091073224046311118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250614.P7091073224046311118

/-! ## A250614.P7795713939437338162

`record[A250620(Δ[A003453(n+5)])]`
-/

namespace A250614.P7795713939437338162
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250614.P7795713939437338162

/-! ## A250614.P3601878601077278553

`record[A250620(A198453(n+1))]`
-/

namespace A250614.P3601878601077278553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A198453 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250614.P3601878601077278553

/-!
# A250615: Number of (n+1)X(3+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250615, there is no canonical definition to state claims against.
-/

/-! ## A250615.P1002102636774428041

`A250620(∑[n+2]+4)`
-/

namespace A250615.P1002102636774428041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250615.P1002102636774428041

/-!
# A250616: Number of (n+1) X (4+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250616, there is no canonical definition to state claims against.
-/

/-! ## A250616.P12113080424324426016

`A250620(A374004(n+1))`
-/

namespace A250616.P12113080424324426016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A374004 (n + 1)).toNat

end

end A250616.P12113080424324426016

/-! ## A250616.P6399074901835426857

`A250620(A141214(n+1))`
-/

namespace A250616.P6399074901835426857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A141214 (n + 1)).toNat

end

end A250616.P6399074901835426857

/-!
# A250617: Number of (n+1)X(5+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250617, there is no canonical definition to state claims against.
-/

/-! ## A250617.P9038779466613014946

`A250620(A374005(n+1))`
-/

namespace A250617.P9038779466613014946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A374005 (n + 1)).toNat

end

end A250617.P9038779466613014946

/-!
# A250618: Number of (n+1)X(6+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250618, there is no canonical definition to state claims against.
-/

/-! ## A250618.P14058920037727096782

`A250620(A374007(n+1))`
-/

namespace A250618.P14058920037727096782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A374007 (n + 1)).toNat

end

end A250618.P14058920037727096782

/-!
# A250619: Number of (n+1)X(7+1) 0..2 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250619, there is no canonical definition to state claims against.
-/

/-! ## A250619.P15840758779946903854

`A250620(eq[8, A131818(n+1)])`
-/

namespace A250619.P15840758779946903854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A250619.P15840758779946903854

/-! ## A250619.P5119442436733335601

`A250620(A055999(n+4))`
-/

namespace A250619.P5119442436733335601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250620 (A055999 (n + 4)).toNat

end

end A250619.P5119442436733335601

/-!
# A250621: a(n) = floor(n*log(prime(n))).

The programs for A250621, the canonical program `A250621.P17073922274883011414` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250621 has offset 1).

The definition of A250621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*log(A000040(n+1)))` (program `A250621.P17073922274883011414`, by `A250621.P17073922274883011414.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A250621.P17073922274883011414

`floor((n+1)*log(A000040(n+1)))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250621

/-- `floor((n+1)*log(A000040(n+1)))` -/
def P17073922274883011414.Spec : Prop :=
  ∀ n, P17073922274883011414.a n = A250621 (n + 1)

theorem P17073922274883011414.correct : P17073922274883011414.Spec := by
  intro n
  simp only [A250621, Nat.add_sub_cancel]

end A250621

/-! ## A250621.P17378942158274678856

`floor((1+n)*log(Δ[A007504(n)]))`
-/

namespace A250621.P17378942158274678856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) * Real.log (f1 (n + 1) - f1 n : ℝ)⌋

end

end A250621.P17378942158274678856

namespace A250621

/-- `floor((1+n)*log(Δ[A007504(n)]))` -/
def P17378942158274678856.Spec : Prop :=
  ∀ n, P17378942158274678856.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P506279392009154227

`floor((n+1)*log(A006005(n+1)))`
-/

namespace A250621.P506279392009154227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.log (A006005 (n + 1) : ℝ)⌋

end

end A250621.P506279392009154227

namespace A250621

/-- `floor((n+1)*log(A006005(n+1)))` -/
def P506279392009154227.Spec : Prop :=
  ∀ n, P506279392009154227.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P8464051493443327801

`A250622(n+1)+A000040(n+1)`
-/

namespace A250621.P8464051493443327801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) + A000040 (n + 1)

end

end A250621.P8464051493443327801

namespace A250621

/-- `A250622(n+1)+A000040(n+1)` -/
def P8464051493443327801.Spec : Prop :=
  ∀ n, P8464051493443327801.a n = A250621 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8464051493443327801.correct : P8464051493443327801.Spec := by
  intro n
  simp only [A250621, Nat.add_sub_cancel, A250621.P8464051493443327801.a, A250621.P17073922274883011414.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A250622, A250622.P6101694569032814672.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250621

/-! ## A250621.P17361620438260648668

`A050504(n+1)+A250622(n+1)+A064658(n+1)`
-/

namespace A250621.P17361620438260648668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050504 (n + 1) + (A250622 (n + 1) + A064658 (n + 1))

end

end A250621.P17361620438260648668

namespace A250621

/-- `A050504(n+1)+A250622(n+1)+A064658(n+1)` -/
def P17361620438260648668.Spec : Prop :=
  ∀ n, P17361620438260648668.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P12906155868505943200

`floor((n+1)*log(A182986(2+n)))`
-/

namespace A250621.P12906155868505943200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.log (A182986 (2 + n) : ℝ)⌋

end

end A250621.P12906155868505943200

namespace A250621

/-- `floor((n+1)*log(A182986(2+n)))` -/
def P12906155868505943200.Spec : Prop :=
  ∀ n, P12906155868505943200.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P14875698588858820400

`floor((n+1)*record[log(A006530(n+2))])`
-/

namespace A250621.P14875698588858820400
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A006530 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A250621.P14875698588858820400

namespace A250621

/-- `floor((n+1)*record[log(A006530(n+2))])` -/
def P14875698588858820400.Spec : Prop :=
  ∀ n, P14875698588858820400.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P12583000418309365456

`floor((n+1)*record[log(A020639(n+2))])`
-/

namespace A250621.P12583000418309365456
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A020639 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A250621.P12583000418309365456

namespace A250621

/-- `floor((n+1)*record[log(A020639(n+2))])` -/
def P12583000418309365456.Spec : Prop :=
  ∀ n, P12583000418309365456.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P1413989425015988576

`floor((n+1)*record[log(A000010(n+1)+1)])`
-/

namespace A250621.P1413989425015988576
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A000010 (n + 1) + 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A250621.P1413989425015988576

namespace A250621

/-- `floor((n+1)*record[log(A000010(n+1)+1)])` -/
def P1413989425015988576.Spec : Prop :=
  ∀ n, P1413989425015988576.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P15985691109772055861

`A250622(n+1)+p?[A001057(n)]`
-/

namespace A250621.P15985691109772055861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A250621.P15985691109772055861

namespace A250621

/-- `A250622(n+1)+p?[A001057(n)]` -/
def P15985691109772055861.Spec : Prop :=
  ∀ n, P15985691109772055861.a n = A250621 (n + 1)

end A250621

/-! ## A250621.P15552478104400140184

`A250622(n+1)+p?[A006370(n)]`
-/

namespace A250621.P15552478104400140184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A250621.P15552478104400140184

namespace A250621

/-- `A250622(n+1)+p?[A006370(n)]` -/
def P15552478104400140184.Spec : Prop :=
  ∀ n, P15552478104400140184.a n = A250621 (n + 1)

end A250621

/-!
# A250622: a(n) = floor(n*log(prime(n)))-prime(n), n >= 1.

The programs for A250622, the canonical program `A250622.P6101694569032814672` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250622 has offset 1).

The definition of A250622 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*log(A000040(n+1)))-A000040(n+1)` (program `A250622.P12615184059284122279`, by `A250622.P12615184059284122279.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A250622.P6101694569032814672

`A250621(n+1)-A000040(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A250622

/-- `A250621(n+1)-A000040(n+1)` -/
def P6101694569032814672.Spec : Prop :=
  ∀ n, P6101694569032814672.a n = A250622 (n + 1)

theorem P6101694569032814672.correct : P6101694569032814672.Spec := by
  intro n
  simp only [A250622, Nat.add_sub_cancel]

end A250622

/-! ## A250622.P6061438522120100316

`floor((n+1)*log(A000040(n+1))-A000040(n+1))`
-/

namespace A250622.P6061438522120100316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.log (A000040 (n + 1) : ℝ) - (A000040 (n + 1) : ℝ)⌋

end

end A250622.P6061438522120100316

namespace A250622

/-- `floor((n+1)*log(A000040(n+1))-A000040(n+1))` -/
def P6061438522120100316.Spec : Prop :=
  ∀ n, P6061438522120100316.a n = A250622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6061438522120100316.correct : P6061438522120100316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250622] [A250622.P6061438522120100316.a, A250622.P6101694569032814672.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A250621, A250621.P17073922274883011414.a]

end A250622

/-! ## A250622.P12615184059284122279

`floor((n+1)*log(A000040(n+1)))-A000040(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A250622.P12615184059284122279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.log (A000040 (n + 1) : ℝ)⌋ - A000040 (n + 1)

end

end A250622.P12615184059284122279

namespace A250622

/-- `floor((n+1)*log(A000040(n+1)))-A000040(n+1)` -/
def P12615184059284122279.Spec : Prop :=
  ∀ n, P12615184059284122279.a n = A250622 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12615184059284122279.correct : P12615184059284122279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250622] [A250622.P12615184059284122279.a, A250622.P6101694569032814672.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A250621, A250621.P17073922274883011414.a]

end A250622

/-! ## A250622.P14356813351706754984

`A250621(1+n)-Δ[A007504(n)]`
-/

namespace A250622.P14356813351706754984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (1 + n) - (f1 (n + 1) - f1 n)

end

end A250622.P14356813351706754984

namespace A250622

/-- `A250621(1+n)-Δ[A007504(n)]` -/
def P14356813351706754984.Spec : Prop :=
  ∀ n, P14356813351706754984.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P8154405463575213156

`A250623(n+1)+A059111(n+1)`
-/

namespace A250622.P8154405463575213156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250623 (n + 1) + A059111 (n + 1)

end

end A250622.P8154405463575213156

namespace A250622

/-- `A250623(n+1)+A059111(n+1)` -/
def P8154405463575213156.Spec : Prop :=
  ∀ n, P8154405463575213156.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P5057029422414339809

`A064658(n+1)+A250623(n+1)+A057428(n)`
-/

namespace A250622.P5057029422414339809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064658 (n + 1) + (A250623 (n + 1) + A057428 n)

end

end A250622.P5057029422414339809

namespace A250622

/-- `A064658(n+1)+A250623(n+1)+A057428(n)` -/
def P5057029422414339809.Spec : Prop :=
  ∀ n, P5057029422414339809.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P10826086430405181050

`A064658(n+1)+A250623(n+1)-A057427(n)`
-/

namespace A250622.P10826086430405181050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064658 (n + 1) + (A250623 (n + 1) - A057427 n)

end

end A250622.P10826086430405181050

namespace A250622

/-- `A064658(n+1)+A250623(n+1)-A057427(n)` -/
def P10826086430405181050.Spec : Prop :=
  ∀ n, P10826086430405181050.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P11229403455747591023

`A000040(n+1)+A250623(n+1)-A050502(n+1)`
-/

namespace A250622.P11229403455747591023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A250623 (n + 1) - A050502 (n + 1))

end

end A250622.P11229403455747591023

namespace A250622

/-- `A000040(n+1)+A250623(n+1)-A050502(n+1)` -/
def P11229403455747591023.Spec : Prop :=
  ∀ n, P11229403455747591023.a n = A250622 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11229403455747591023.correct : P11229403455747591023.Spec := by
  intro n
  simp only [A250622, Nat.add_sub_cancel, A250622.P11229403455747591023.a, A250622.P6101694569032814672.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050502, A050502.P8059689843118801007.a, A250621, A250621.P17073922274883011414.a, A250623, A250623.P3707548778749929836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250622

/-! ## A250622.P16807495403155924670

`A250621(n+1)-(A064658(n+1)+A050504(n+1))`
-/

namespace A250622.P16807495403155924670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (n + 1) - (A064658 (n + 1) + A050504 (n + 1))

end

end A250622.P16807495403155924670

namespace A250622

/-- `A250621(n+1)-(A064658(n+1)+A050504(n+1))` -/
def P16807495403155924670.Spec : Prop :=
  ∀ n, P16807495403155924670.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P12059206621852211458

`A250623(n+1)+A064658(n+1)-and(1, A000040(n+1))`
-/

namespace A250622.P12059206621852211458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250623 (n + 1) + (A064658 (n + 1) - Int.land 1 (A000040 (n + 1)))

end

end A250622.P12059206621852211458

namespace A250622

/-- `A250623(n+1)+A064658(n+1)-and(1, A000040(n+1))` -/
def P12059206621852211458.Spec : Prop :=
  ∀ n, P12059206621852211458.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P8872851754013494906

`A250621(n+1)-record[A051698(n)]`
-/

namespace A250622.P8872851754013494906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250622.P8872851754013494906

namespace A250622

/-- `A250621(n+1)-record[A051698(n)]` -/
def P8872851754013494906.Spec : Prop :=
  ∀ n, P8872851754013494906.a n = A250622 (n + 1)

end A250622

/-! ## A250622.P14126062331828259297

`A250621(n+1)-p?[A001057(n)]`
-/

namespace A250622.P14126062331828259297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (n + 1) - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A250622.P14126062331828259297

namespace A250622

/-- `A250621(n+1)-p?[A001057(n)]` -/
def P14126062331828259297.Spec : Prop :=
  ∀ n, P14126062331828259297.a n = A250622 (n + 1)

end A250622

/-!
# A250623: a(n) = floor(n*log(prime(n))) + ceiling(n*log(n)) - 2*prime(n).

The programs for A250623, the canonical program `A250623.P3707548778749929836` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250623 has offset 1).

The definition of A250623 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*log(A000040(n+1)))+ceil((n+1)*log(n+1))-2*A000040(n+1)` (program `A250623.P17548566680283473902`, by `A250623.P17548566680283473902.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A250623.P17548566680283473902

`floor((n+1)*log(A000040(n+1)))+ceil((n+1)*log(n+1))-2*A000040(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A250623.P17548566680283473902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.log (A000040 (n + 1) : ℝ)⌋ + ⌈(n + 1 : ℝ) * Real.log (n + 1 : ℝ)⌉ - 2 * A000040 (n + 1)

end

end A250623.P17548566680283473902

namespace A250623

/-- `floor((n+1)*log(A000040(n+1)))+ceil((n+1)*log(n+1))-2*A000040(n+1)` -/
def P17548566680283473902.Spec : Prop :=
  ∀ n, P17548566680283473902.a n = A250623 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17548566680283473902.correct : P17548566680283473902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250623] [A250623.P17548566680283473902.a, A250623.P3707548778749929836.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050502, A050502.P8059689843118801007.a, A250621, A250621.P17073922274883011414.a]

end A250623

/-! ## A250623.P3707548778749929836

`A250621(n+1)+A050502(n+1)-2*A000040(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A250623

/-- `A250621(n+1)+A050502(n+1)-2*A000040(n+1)` -/
def P3707548778749929836.Spec : Prop :=
  ∀ n, P3707548778749929836.a n = A250623 (n + 1)

theorem P3707548778749929836.correct : P3707548778749929836.Spec := by
  intro n
  simp only [A250623, Nat.add_sub_cancel]

end A250623

/-! ## A250623.P4706015851985728183

`A250622(n+1)-A059111(n+1)`
-/

namespace A250623.P4706015851985728183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) - A059111 (n + 1)

end

end A250623.P4706015851985728183

namespace A250623

/-- `A250622(n+1)-A059111(n+1)` -/
def P4706015851985728183.Spec : Prop :=
  ∀ n, P4706015851985728183.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P8312984222249197879

`A250622(n+1)-floor(A000040(n+1)-(n+1)*log(n+1))`
-/

namespace A250623.P8312984222249197879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) - ⌊(A000040 (n + 1) : ℝ) - (n + 1 : ℝ) * Real.log (n + 1 : ℝ)⌋

end

end A250623.P8312984222249197879

namespace A250623

/-- `A250622(n+1)-floor(A000040(n+1)-(n+1)*log(n+1))` -/
def P8312984222249197879.Spec : Prop :=
  ∀ n, P8312984222249197879.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P9888003411312952600

`A250622(n+1)+A057427(n)-A064658(n+1)`
-/

namespace A250623.P9888003411312952600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) + (A057427 n - A064658 (n + 1))

end

end A250623.P9888003411312952600

namespace A250623

/-- `A250622(n+1)+A057427(n)-A064658(n+1)` -/
def P9888003411312952600.Spec : Prop :=
  ∀ n, P9888003411312952600.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P11525768457044671223

`A250622(n+1)-(A064658(n+1)+A057428(n))`
-/

namespace A250623.P11525768457044671223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) - (A064658 (n + 1) + A057428 n)

end

end A250623.P11525768457044671223

namespace A250623

/-- `A250622(n+1)-(A064658(n+1)+A057428(n))` -/
def P11525768457044671223.Spec : Prop :=
  ∀ n, P11525768457044671223.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P15190213486625197275

`A250621(n+1)-(A059111(n+1)+Δ[A007504(n)])`
-/

namespace A250623.P15190213486625197275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (n + 1) - (A059111 (n + 1) + (f1 (n + 1) - f1 n))

end

end A250623.P15190213486625197275

namespace A250623

/-- `A250621(n+1)-(A059111(n+1)+Δ[A007504(n)])` -/
def P15190213486625197275.Spec : Prop :=
  ∀ n, P15190213486625197275.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P8103237225772491190

`A050502(n+1)+A250622(n+1)-A000040(n+1)`
-/

namespace A250623.P8103237225772491190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050502 (n + 1) + (A250622 (n + 1) - A000040 (n + 1))

end

end A250623.P8103237225772491190

namespace A250623

/-- `A050502(n+1)+A250622(n+1)-A000040(n+1)` -/
def P8103237225772491190.Spec : Prop :=
  ∀ n, P8103237225772491190.a n = A250623 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8103237225772491190.correct : P8103237225772491190.Spec := by
  intro n
  simp only [A250623, Nat.add_sub_cancel, A250623.P8103237225772491190.a, A250623.P3707548778749929836.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050502, A050502.P8059689843118801007.a, A250621, A250621.P17073922274883011414.a, A250622, A250622.P6101694569032814672.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250623

/-! ## A250623.P18419721785756339592

`A250621(n+1)-(A059111(n+1)+A000040(n+1))`
-/

namespace A250623.P18419721785756339592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250621 (n + 1) - (A059111 (n + 1) + A000040 (n + 1))

end

end A250623.P18419721785756339592

namespace A250623

/-- `A250621(n+1)-(A059111(n+1)+A000040(n+1))` -/
def P18419721785756339592.Spec : Prop :=
  ∀ n, P18419721785756339592.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P463880807567291513

`A250622(n+1)-(A064658(n+1)-and(1, A000040(n+1)))`
-/

namespace A250623.P463880807567291513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) - (A064658 (n + 1) - Int.land 1 (A000040 (n + 1)))

end

end A250623.P463880807567291513

namespace A250623

/-- `A250622(n+1)-(A064658(n+1)-and(1, A000040(n+1)))` -/
def P463880807567291513.Spec : Prop :=
  ∀ n, P463880807567291513.a n = A250623 (n + 1)

end A250623

/-! ## A250623.P12831024500313552958

`A250622(n+1)-floor(A008578(n+2)-(n+1)*log(n+1))`
-/

namespace A250623.P12831024500313552958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250622 (n + 1) - ⌊(A008578 (n + 2) : ℝ) - (n + 1 : ℝ) * Real.log (n + 1 : ℝ)⌋

end

end A250623.P12831024500313552958

namespace A250623

/-- `A250622(n+1)-floor(A008578(n+2)-(n+1)*log(n+1))` -/
def P12831024500313552958.Spec : Prop :=
  ∀ n, P12831024500313552958.a n = A250623 (n + 1)

end A250623

/-!
# A250624: Number of (n+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250624, there is no canonical definition to state claims against.
-/

/-! ## A250624.P5152028559378394248

`A250632(∑[4*n]+1)`
-/

namespace A250624.P5152028559378394248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250624.P5152028559378394248

/-! ## A250624.P6211189908023356402

`record[A003982(n)*A250632(n+1)]`
-/

namespace A250624.P6211189908023356402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A250632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250624.P6211189908023356402

/-! ## A250624.P16932173950626849132

`record[gcd(A250632(n+1), A296339(n))]`
-/

namespace A250624.P16932173950626849132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A250632 (n + 1)) (A296339 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250624.P16932173950626849132

/-! ## A250624.P6874006874683311064

`record[root(A250632(n+1), A304337(n+1))]`
-/

namespace A250624.P6874006874683311064
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250632 (n + 1) : ℝ) ^ (1 / (A304337 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250624.P6874006874683311064

/-!
# A250625: Number of (n+1) X (1+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250625, the canonical program `A250625.P6219904774566624418` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250625 has offset 1).

The definition of A250625 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 277 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250625.P6219904774566624418

`ogf((36-91x+26x^2+131x^3-97x^4-57x^5+55x^6+8x^7-9x^8)/(1-6x+11x^2-x^3-16x^4+10x^5+7x^6-6x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250625

/-- `ogf((36-91x+26x^2+131x^3-97x^4-57x^5+55x^6+8x^7-9x^8)/(1-6x+11x^2-x^3-16x^4+10x^5+7x^6-6x^7-x^8+x^9))` -/
def P6219904774566624418.Spec : Prop :=
  ∀ n, P6219904774566624418.a n = A250625 (n + 1)

theorem P6219904774566624418.correct : P6219904774566624418.Spec := by
  intro n
  simp only [A250625, Nat.add_sub_cancel]

end A250625

/-! ## A250625.P9232134836314983581

`A250632(∑[n+1])`
-/

namespace A250625.P9232134836314983581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250625.P9232134836314983581

namespace A250625

/-- `A250632(∑[n+1])` -/
def P9232134836314983581.Spec : Prop :=
  ∀ n, P9232134836314983581.a n = A250625 (n + 1)

end A250625

/-! ## A250625.P3666249764413947795

`record[A250632(A257506(n+1))]`
-/

namespace A250625.P3666249764413947795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A257506 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250625.P3666249764413947795

namespace A250625

/-- `record[A250632(A257506(n+1))]` -/
def P3666249764413947795.Spec : Prop :=
  ∀ n, P3666249764413947795.a n = A250625 (n + 1)

end A250625

/-! ## A250625.P11733257200274295663

`record[A250632(n+1)/A038327(n)]`
-/

namespace A250625.P11733257200274295663
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250632 (n + 1) : ℚ) / (A038327 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250625.P11733257200274295663

namespace A250625

/-- `record[A250632(n+1)/A038327(n)]` -/
def P11733257200274295663.Spec : Prop :=
  ∀ n, P11733257200274295663.a n = (A250625 (n + 1) : ℚ)

end A250625

/-! ## A250625.P17051274588561435611

`record[root(A250632(n+1), A130321(n))]`
-/

namespace A250625.P17051274588561435611
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250632 (n + 1) : ℝ) ^ (1 / (A130321 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250625.P17051274588561435611

namespace A250625

/-- `record[root(A250632(n+1), A130321(n))]` -/
def P17051274588561435611.Spec : Prop :=
  ∀ n, P17051274588561435611.a n = (A250625 (n + 1) : ℝ)

end A250625

/-!
# A250626: Number of (n+1)X(2+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250626, there is no canonical definition to state claims against.
-/

/-! ## A250626.P15067055777911058103

`A250632(∑[n+2])`
-/

namespace A250626.P15067055777911058103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250626.P15067055777911058103

/-! ## A250626.P2829672686710194493

`record[A250632(A000096(A106466(n)))]`
-/

namespace A250626.P2829672686710194493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A000096 (A106466 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250626.P2829672686710194493

/-! ## A250626.P10413964257030891936

`record[A250632(A117142(A133265(n)))]`
-/

namespace A250626.P10413964257030891936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A117142 (A133265 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250626.P10413964257030891936

/-! ## A250626.P8771375643246772795

`record[A250632(A000096(A331742(n)))]`
-/

namespace A250626.P8771375643246772795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A000096 (A331742 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250626.P8771375643246772795

/-! ## A250626.P16221919233639184514

`record[A250632(A000096(A344180(n)))]`
-/

namespace A250626.P16221919233639184514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A000096 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250626.P16221919233639184514

/-!
# A250627: Number of (n+1)X(3+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250627, there is no canonical definition to state claims against.
-/

/-! ## A250627.P12526919354110989820

`A250632(∑[n+3]+1)`
-/

namespace A250627.P12526919354110989820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250627.P12526919354110989820

/-!
# A250628: Number of (n+1)X(4+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250628, there is no canonical definition to state claims against.
-/

/-! ## A250628.P11051999312854291750

`A250632(∑[n+4]+3)`
-/

namespace A250628.P11051999312854291750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250628.P11051999312854291750

/-!
# A250629: Number of (n+1)X(5+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250629, there is no canonical definition to state claims against.
-/

/-! ## A250629.P1316489300807032519

`A250632(∑[n+5]+6)`
-/

namespace A250629.P1316489300807032519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250629.P1316489300807032519

/-!
# A250630: Number of (n+1)X(6+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250630, there is no canonical definition to state claims against.
-/

/-! ## A250630.P2693561066772079258

`A250632(A052905(n+3))`
-/

namespace A250630.P2693561066772079258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A052905 (n + 3)).toNat

end

end A250630.P2693561066772079258

/-!
# A250631: Number of (n+1)X(7+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250631, there is no canonical definition to state claims against.
-/

/-! ## A250631.P8514259857445100550

`A250632(C(n+7, 2)+n+1)`
-/

namespace A250631.P8514259857445100550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (Nat.choose (n + 7) 2 + (n + 1))

end

end A250631.P8514259857445100550

/-!
# A250633: Number of (1+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250633, the canonical program `A250633.P11004702364766590393` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250633 has offset 1).

The definition of A250633 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 181 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250633.P11004702364766590393

`ogf((36-26x-113x^2+70x^3+83x^4-46x^5-17x^6+9x^7)/(1-5x+2x^2+14x^3-7x^4-10x^5+5x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250633

/-- `ogf((36-26x-113x^2+70x^3+83x^4-46x^5-17x^6+9x^7)/(1-5x+2x^2+14x^3-7x^4-10x^5+5x^6+2x^7-x^8))` -/
def P11004702364766590393.Spec : Prop :=
  ∀ n, P11004702364766590393.a n = A250633 (n + 1)

theorem P11004702364766590393.correct : P11004702364766590393.Spec := by
  intro n
  simp only [A250633, Nat.add_sub_cancel]

end A250633

/-! ## A250633.P16133755939727170012

`A250632(∑[n]+1)`
-/

namespace A250633.P16133755939727170012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250633.P16133755939727170012

namespace A250633

/-- `A250632(∑[n]+1)` -/
def P16133755939727170012.Spec : Prop :=
  ∀ n, P16133755939727170012.a n = A250633 (n + 1)

end A250633

/-! ## A250633.P5731947380286034810

`record[A250632(∑[A057979(n)])]`
-/

namespace A250633.P5731947380286034810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250633.P5731947380286034810

namespace A250633

/-- `record[A250632(∑[A057979(n)])]` -/
def P5731947380286034810.Spec : Prop :=
  ∀ n, P5731947380286034810.a n = A250633 (n + 1)

end A250633

/-! ## A250633.P7984785971865696330

`record[A010054(n)*A250632(n+1)]`
-/

namespace A250633.P7984785971865696330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A250632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250633.P7984785971865696330

namespace A250633

/-- `record[A010054(n)*A250632(n+1)]` -/
def P7984785971865696330.Spec : Prop :=
  ∀ n, P7984785971865696330.a n = A250633 (n + 1)

end A250633

/-! ## A250633.P3648750890778725709

`record[A250632(n+1)/A008288(n)]`
-/

namespace A250633.P3648750890778725709
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250632 (n + 1) : ℚ) / (A008288 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250633.P3648750890778725709

namespace A250633

/-- `record[A250632(n+1)/A008288(n)]` -/
def P3648750890778725709.Spec : Prop :=
  ∀ n, P3648750890778725709.a n = (A250633 (n + 1) : ℚ)

end A250633

/-!
# A250634: Number of (2+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250634, there is no canonical definition to state claims against.
-/

/-! ## A250634.P11158828018732134707

`A250632(∑[n+1]+2)`
-/

namespace A250634.P11158828018732134707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250634.P11158828018732134707

/-!
# A250635: Number of (3+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250635, there is no canonical definition to state claims against.
-/

/-! ## A250635.P6375041483399047241

`A250632(∑[n+2]+4)`
-/

namespace A250635.P6375041483399047241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250635.P6375041483399047241

/-!
# A250636: Number of (4+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250636, there is no canonical definition to state claims against.
-/

/-! ## A250636.P8084391405903138210

`A250632(A145018(n+4))`
-/

namespace A250636.P8084391405903138210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A145018 (n + 4)).toNat

end

end A250636.P8084391405903138210

/-!
# A250637: Number of (5+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250637, there is no canonical definition to state claims against.
-/

/-! ## A250637.P10251017442282964403

`A250632(A167499(n+3))`
-/

namespace A250637.P10251017442282964403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A167499 (n + 3)).toNat

end

end A250637.P10251017442282964403

/-!
# A250638: Number of (6+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250638, there is no canonical definition to state claims against.
-/

/-! ## A250638.P14957336097816491790

`A250632(A167614(n+4)+3)`
-/

namespace A250638.P14957336097816491790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A167614 (n + 4) + 3).toNat

end

end A250638.P14957336097816491790

/-!
# A250639: Number of (7+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250639, there is no canonical definition to state claims against.
-/

/-! ## A250639.P8840236614641848702

`A250632(A166136(5+n)+1)`
-/

namespace A250639.P8840236614641848702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250632 (A166136 (5 + n) + 1).toNat

end

end A250639.P8840236614641848702

/-!
# A250640: Number of length n+1 0..2 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250640, the canonical program `A250640.P17131509092619708826` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250640 has offset 1).

The definition of A250640 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 206 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250640.P17131509092619708826

`ogf((1+11x-76x^2+80x^3+242x^4-541x^5+201x^6+239x^7-192x^8+36x^9)/(1-6x+3x^2+42x^3-71x^4-56x^5+192x^6-80x^7-77x^8+64x^9-12x^10))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250640

/-- `ogf((1+11x-76x^2+80x^3+242x^4-541x^5+201x^6+239x^7-192x^8+36x^9)/(1-6x+3x^2+42x^3-71x^4-56x^5+192x^6-80x^7-77x^8+64x^9-12x^10))` -/
def P17131509092619708826.Spec : Prop :=
  ∀ n, P17131509092619708826.a n = A250640 (n + 1)

theorem P17131509092619708826.correct : P17131509092619708826.Spec := by
  intro n
  simp only [A250640, Nat.add_sub_cancel]

end A250640

/-! ## A250640.P6402232938443192718

`A250646(∑[2+n])`
-/

namespace A250640.P6402232938443192718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250640.P6402232938443192718

namespace A250640

/-- `A250646(∑[2+n])` -/
def P6402232938443192718.Spec : Prop :=
  ∀ n, P6402232938443192718.a n = A250640 (n + 1)

end A250640

/-! ## A250640.P1451924757540833124

`record[A250646(gcd(n, A262553(n)))]`
-/

namespace A250640.P1451924757540833124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (Int.gcd (n : ℤ) (A262553 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250640.P1451924757540833124

namespace A250640

/-- `record[A250646(gcd(n, A262553(n)))]` -/
def P1451924757540833124.Spec : Prop :=
  ∀ n, P1451924757540833124.a n = A250640 (n + 1)

end A250640

/-! ## A250640.P6163937301722219769

`record[gcd(A055137(n), A250646(n+1))]`
-/

namespace A250640.P6163937301722219769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055137 n) (A250646 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250640.P6163937301722219769

namespace A250640

/-- `record[gcd(A055137(n), A250646(n+1))]` -/
def P6163937301722219769.Spec : Prop :=
  ∀ n, (P6163937301722219769.a n : ℤ) = A250640 (n + 1)

end A250640

/-! ## A250640.P193784896279422975

`record[and(A167374(n), A250646(n+1))]`
-/

namespace A250640.P193784896279422975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A167374 n) (A250646 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250640.P193784896279422975

namespace A250640

/-- `record[and(A167374(n), A250646(n+1))]` -/
def P193784896279422975.Spec : Prop :=
  ∀ n, P193784896279422975.a n = A250640 (n + 1)

end A250640

/-!
# A250641: Number of length n+1 0..3 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250641, there is no canonical definition to state claims against.
-/

/-! ## A250641.P8512291040434828851

`A250646(∑[n+3]+1)`
-/

namespace A250641.P8512291040434828851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250641.P8512291040434828851

/-! ## A250641.P16206581263059569795

`record[A250646(A198464(n+1))]`
-/

namespace A250641.P16206581263059569795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250641.P16206581263059569795

/-! ## A250641.P14858502656658365475

`record[A250646(gcd(n, A180177(n+1)))]`
-/

namespace A250641.P14858502656658365475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (Int.gcd (n : ℤ) (A180177 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250641.P14858502656658365475

/-! ## A250641.P18382248386491388742

`record[A010054(n+3)*A250646(n+1)]`
-/

namespace A250641.P18382248386491388742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 3) * A250646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250641.P18382248386491388742

/-!
# A250642: Number of length n+1 0..4 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250642, there is no canonical definition to state claims against.
-/

/-! ## A250642.P4338060521226382096

`A250646(∑[n+4]+3)`
-/

namespace A250642.P4338060521226382096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250642.P4338060521226382096

/-! ## A250642.P7629196236853820654

`record[A250646(A019304(n))]`
-/

namespace A250642.P7629196236853820654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A019304 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250642.P7629196236853820654

/-!
# A250643: Number of length n+1 0..5 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250643, there is no canonical definition to state claims against.
-/

/-! ## A250643.P6492997632388709949

`A250646(∑[n+5]+6)`
-/

namespace A250643.P6492997632388709949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250643.P6492997632388709949

/-! ## A250643.P14837547694615131946

`record[A250646(A198464(n+3)-2)]`
-/

namespace A250643.P14837547694615131946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A198464 (n + 3) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250643.P14837547694615131946

/-!
# A250644: Number of length n+1 0..6 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250644, there is no canonical definition to state claims against.
-/

/-! ## A250644.P15405711045227265310

`A250646(A052905(n+3))`
-/

namespace A250644.P15405711045227265310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A052905 (n + 3)).toNat

end

end A250644.P15405711045227265310

/-!
# A250645: Number of length n+1 0..7 arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250645, there is no canonical definition to state claims against.
-/

/-! ## A250645.P11380458938168793690

`A250646(A055999(n+4))`
-/

namespace A250645.P11380458938168793690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A055999 (n + 4)).toNat

end

end A250645.P11380458938168793690

/-!
# A250647: Number of length 3+1 0..n arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250647, the canonical program `A250647.P17494374938927961577` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250647 has offset 1).

The definition of A250647 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250647.P17494374938927961577

`ogf((6+17x+3x^2-6x^3+x^5-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250647

/-- `ogf((6+17x+3x^2-6x^3+x^5-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P17494374938927961577.Spec : Prop :=
  ∀ n, P17494374938927961577.a n = A250647 (n + 1)

theorem P17494374938927961577.correct : P17494374938927961577.Spec := by
  intro n
  simp only [A250647, Nat.add_sub_cancel]

end A250647

/-! ## A250647.P11488661799959492549

`record[A250646(∑[n]+3)]`
-/

namespace A250647.P11488661799959492549
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f2 j + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250647.P11488661799959492549

namespace A250647

/-- `record[A250646(∑[n]+3)]` -/
def P11488661799959492549.Spec : Prop :=
  ∀ n, P11488661799959492549.a n = A250647 (n + 1)

end A250647

/-! ## A250647.P2649158508951873319

`A250646(∑[n+2]+4)`
-/

namespace A250647.P2649158508951873319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250647.P2649158508951873319

namespace A250647

/-- `A250646(∑[n+2]+4)` -/
def P2649158508951873319.Spec : Prop :=
  ∀ n, P2649158508951873319.a n = A250647 (n + 1)

end A250647

/-! ## A250647.P5484009760549365433

`record[A010054(n)*A250646(n+3)]`
-/

namespace A250647.P5484009760549365433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A250646 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250647.P5484009760549365433

namespace A250647

/-- `record[A010054(n)*A250646(n+3)]` -/
def P5484009760549365433.Spec : Prop :=
  ∀ n, P5484009760549365433.a n = A250647 (n + 1)

end A250647

/-!
# A250648: Number of length 4+1 0..n arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250648, there is no canonical definition to state claims against.
-/

/-! ## A250648.P11093729167819462041

`A250646(∑[n+3]+7)`
-/

namespace A250648.P11093729167819462041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250648.P11093729167819462041

/-!
# A250649: Number of length 5+1 0..n arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250649, there is no canonical definition to state claims against.
-/

/-! ## A250649.P8952768826732919876

`A250646(∑[n+6]+9-2*n)`
-/

namespace A250649.P8952768826732919876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 9 - 2 * n)

end

end A250649.P8952768826732919876

/-!
# A250650: Number of length 6+1 0..n arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250650, there is no canonical definition to state claims against.
-/

/-! ## A250650.P1718092155953264357

`A250646(∑[n+5]+16)`
-/

namespace A250650.P1718092155953264357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250650.P1718092155953264357

/-!
# A250651: Number of length 7+1 0..n arrays with the sum of the maximum of each adjacent pair multiplied by some arrangement of +-1 equal to zero.

The programs for A250651, there is no canonical definition to state claims against.
-/

/-! ## A250651.P14436990235196666388

`A250646(A167614(n+5)+4)`
-/

namespace A250651.P14436990235196666388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250646 (A167614 (n + 5) + 4).toNat

end

end A250651.P14436990235196666388

/-!
# A250652: Number of (n+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250652, the canonical program `A250652.P6248837234100144830` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250652 has offset 1).

The definition of A250652 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 316 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250652.P6248837234100144830

`(n+2)*A047859(n+1)+1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250652

/-- `(n+2)*A047859(n+1)+1` -/
def P6248837234100144830.Spec : Prop :=
  ∀ n, P6248837234100144830.a n = A250652 (n + 1)

theorem P6248837234100144830.correct : P6248837234100144830.Spec := by
  intro n
  simp only [A250652, Nat.add_sub_cancel]

end A250652

/-! ## A250652.P14531317781675581363

`2*A001793(n+2)-(n+1)`
-/

namespace A250652.P14531317781675581363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001793 (n + 2) - (n + 1 : ℤ)

end

end A250652.P14531317781675581363

namespace A250652

/-- `2*A001793(n+2)-(n+1)` -/
def P14531317781675581363.Spec : Prop :=
  ∀ n, P14531317781675581363.a n = A250652 (n + 1)

end A250652

/-! ## A250652.P11788519098086618907

`(n+2)*A045623(n+2)-(n+1)`
-/

namespace A250652.P11788519098086618907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A045623 (n + 2) - (n + 1 : ℤ)

end

end A250652.P11788519098086618907

namespace A250652

/-- `(n+2)*A045623(n+2)-(n+1)` -/
def P11788519098086618907.Spec : Prop :=
  ∀ n, P11788519098086618907.a n = A250652 (n + 1)

end A250652

/-! ## A250652.P17739225287048704513

`Δ[∑[2^n]*∑[n+1]]+1`
-/

namespace A250652.P17739225287048704513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1

end

end A250652.P17739225287048704513

namespace A250652

/-- `Δ[∑[2^n]*∑[n+1]]+1` -/
def P17739225287048704513.Spec : Prop :=
  ∀ n, P17739225287048704513.a n = A250652 (n + 1)

end A250652

/-! ## A250652.P11598969239040863012

`Δ[A001815(n+2)-∑[n]]`
-/

namespace A250652.P11598969239040863012
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001815 (n + 2) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250652.P11598969239040863012

namespace A250652

/-- `Δ[A001815(n+2)-∑[n]]` -/
def P11598969239040863012.Spec : Prop :=
  ∀ n, P11598969239040863012.a n = A250652 (n + 1)

end A250652

/-!
# A250653: Number of (n+1)X(5+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250653, the canonical program `A250653.P15395283541703789085` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250653 has offset 1).

The definition of A250653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250653.P15395283541703789085

`27*2^(n+1)-5`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250653

/-- `27*2^(n+1)-5` -/
def P15395283541703789085.Spec : Prop :=
  ∀ n, P15395283541703789085.a n = A250653 (n + 1)

theorem P15395283541703789085.correct : P15395283541703789085.Spec := by
  intro n
  simp only [A250653, Nat.add_sub_cancel]

end A250653

/-! ## A250653.P8025378056242857068

`3*a(n-1)-2*a(n-2)` with `a(0)=49, a(1)=103`
-/

namespace A250653.P8025378056242857068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [49, 103] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250653.P8025378056242857068

namespace A250653

/-- `3*a(n-1)-2*a(n-2)` -/
def P8025378056242857068.Spec : Prop :=
  ∀ n, P8025378056242857068.a n = A250653 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8025378056242857068.correct : P8025378056242857068.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250653, Nat.add_sub_cancel, A250653.P8025378056242857068.a, A250653.P15395283541703789085.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250653, Nat.add_sub_cancel, A250653.P8025378056242857068.a, A250653.P15395283541703789085.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250653

/-! ## A250653.P12153577547360173137

`2*a(n-1)+5` with `a(0)=49`
-/

namespace A250653.P12153577547360173137
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [49] fun n a =>
  2 * a (n - 1) + 5

end

end A250653.P12153577547360173137

namespace A250653

/-- `2*a(n-1)+5` -/
def P12153577547360173137.Spec : Prop :=
  ∀ n, (P12153577547360173137.a n : ℤ) = A250653 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P12153577547360173137.correct : P12153577547360173137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250653, Nat.add_sub_cancel, A250653.P12153577547360173137.a, A250653.P15395283541703789085.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250653, Nat.add_sub_cancel, A250653.P12153577547360173137.a, A250653.P15395283541703789085.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250653

/-! ## A250653.P4663859778368889867

`∑[2*a(n-1)]` with `a(0)=49, a(1)=54`
-/

namespace A250653.P4663859778368889867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [49, 54] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250653.P4663859778368889867

namespace A250653

/-- `∑[2*a(n-1)]` -/
def P4663859778368889867.Spec : Prop :=
  ∀ n, (P4663859778368889867.a n : ℤ) = A250653 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4663859778368889867.correct : P4663859778368889867.Spec := by
  sequence_tactic Tactics.keepers_merged [A250653] [A250653.P4663859778368889867.f1, A250653.P4663859778368889867.a, A250653.P15395283541703789085.a] []

end A250653

/-! ## A250653.P14855536266158941615

`A304387(1+n)`
-/

namespace A250653.P14855536266158941615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304387 (1 + n)

end

end A250653.P14855536266158941615

namespace A250653

/-- `A304387(1+n)` -/
def P14855536266158941615.Spec : Prop :=
  ∀ n, P14855536266158941615.a n = A250653 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14855536266158941615.correct : P14855536266158941615.Spec := by
  intro n
  simp only [A250653, Nat.add_sub_cancel, A250653.P14855536266158941615.a, A250653.P15395283541703789085.a, A304387, A304387.P6746975513748740161.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250653

/-! ## A250653.P17593587361014239060

`or(1, A182467(n)+12)`
-/

namespace A250653.P17593587361014239060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A182467 n + 12)

end

end A250653.P17593587361014239060

namespace A250653

/-- `or(1, A182467(n)+12)` -/
def P17593587361014239060.Spec : Prop :=
  ∀ n, P17593587361014239060.a n = A250653 (n + 1)

end A250653

/-! ## A250653.P9722887531878665600

`record[A304387(abs(1-n))]`
-/

namespace A250653.P9722887531878665600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304387 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250653.P9722887531878665600

namespace A250653

/-- `record[A304387(abs(1-n))]` -/
def P9722887531878665600.Spec : Prop :=
  ∀ n, P9722887531878665600.a n = A250653 (n + 1)

end A250653

/-! ## A250653.P3262204184174845221

`Δ[A182467(n)-A016885(n)]`
-/

namespace A250653.P3262204184174845221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182467 n - A016885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250653.P3262204184174845221

namespace A250653

/-- `Δ[A182467(n)-A016885(n)]` -/
def P3262204184174845221.Spec : Prop :=
  ∀ n, P3262204184174845221.a n = A250653 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3262204184174845221.correct : P3262204184174845221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250653] [A250653.P3262204184174845221.f1, A250653.P3262204184174845221.a, A250653.P15395283541703789085.a] [A016885, A016885.P12442016633976001399.a, A182467, A182467.P17951284258517298808.a]

end A250653

/-! ## A250653.P18410215867019683248

`ceil((18*(A134067(n+1)+A000225(n)+2)+1)/3)`
-/

namespace A250653.P18410215867019683248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(18 * (A134067 (n + 1) + A000225 n + 2) + 1 : ℚ) / 3⌉

end

end A250653.P18410215867019683248

namespace A250653

/-- `ceil((18*(A134067(n+1)+A000225(n)+2)+1)/3)` -/
def P18410215867019683248.Spec : Prop :=
  ∀ n, P18410215867019683248.a n = A250653 (n + 1)

end A250653

/-!
# A250654: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250654, the canonical program `A250654.P5230803088626083405` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250654 has offset 1).

The definition of A250654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250654.P5230803088626083405

`ogf((64-58x)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250654

/-- `ogf((64-58x)/(1-3x+2x^2))` -/
def P5230803088626083405.Spec : Prop :=
  ∀ n, P5230803088626083405.a n = A250654 (n + 1)

theorem P5230803088626083405.correct : P5230803088626083405.Spec := by
  intro n
  simp only [A250654, Nat.add_sub_cancel]

end A250654

/-! ## A250654.P18051801203334396755

`2^n*36+(5*2^n-1)*6+2^(n+2)`
-/

namespace A250654.P18051801203334396755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n * 36 : ℤ) + ((5 * 2 ^ n : ℤ) - 1) * 6 + (2 ^ (n + 2) : ℤ)

end

end A250654.P18051801203334396755

namespace A250654

/-- `2^n*36+(5*2^n-1)*6+2^(n+2)` -/
def P18051801203334396755.Spec : Prop :=
  ∀ n, P18051801203334396755.a n = A250654 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18051801203334396755.correct : P18051801203334396755.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250654, Nat.add_sub_cancel, A250654.P18051801203334396755.a, A250654.P5230803088626083405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A250654

/-! ## A250654.P9583625482658592993

`3*a(n-1)-2*a(n-2)` with `a(0)=64, a(1)=134`
-/

namespace A250654.P9583625482658592993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [64, 134] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250654.P9583625482658592993

namespace A250654

/-- `3*a(n-1)-2*a(n-2)` -/
def P9583625482658592993.Spec : Prop :=
  ∀ n, P9583625482658592993.a n = A250654 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9583625482658592993.correct : P9583625482658592993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250654, Nat.add_sub_cancel, A250654.P9583625482658592993.a, A250654.P5230803088626083405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250654

/-! ## A250654.P1790549277304397872

`2*(3+a(n-1))` with `a(0)=64`
-/

namespace A250654.P1790549277304397872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [64] fun n a =>
  2 * (3 + a (n - 1))

end

end A250654.P1790549277304397872

namespace A250654

/-- `2*(3+a(n-1))` -/
def P1790549277304397872.Spec : Prop :=
  ∀ n, (P1790549277304397872.a n : ℤ) = A250654 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1790549277304397872.correct : P1790549277304397872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250654, Nat.add_sub_cancel, A250654.P1790549277304397872.a, A250654.P5230803088626083405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250654

/-! ## A250654.P18371251137808449777

`lcm(2, a(n-1)+3)` with `a(0)=64`
-/

namespace A250654.P18371251137808449777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [64] fun n a =>
  Nat.lcm 2 (a (n - 1) + 3)

end

end A250654.P18371251137808449777

namespace A250654

/-- `lcm(2, a(n-1)+3)` -/
def P18371251137808449777.Spec : Prop :=
  ∀ n, (P18371251137808449777.a n : ℤ) = A250654 (n + 1)

end A250654

/-! ## A250654.P17085044319653253293

`∑[2*a(n-1)]` with `a(0)=64, a(1)=70`
-/

namespace A250654.P17085044319653253293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [64, 70] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250654.P17085044319653253293

namespace A250654

/-- `∑[2*a(n-1)]` -/
def P17085044319653253293.Spec : Prop :=
  ∀ n, (P17085044319653253293.a n : ℤ) = A250654 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17085044319653253293.correct : P17085044319653253293.Spec := by
  sequence_tactic Tactics.keepers_merged [A250654] [A250654.P17085044319653253293.f1, A250654.P17085044319653253293.a, A250654.P5230803088626083405.a] []

end A250654

/-! ## A250654.P9157292715918781648

`floor(6+a(n-1)+a(n-1))` with `a(0)=64`

`floor` is left out, it is the identity on integers.
-/

namespace A250654.P9157292715918781648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [64] fun n a =>
  6 + a (n - 1) + a (n - 1)

end

end A250654.P9157292715918781648

namespace A250654

/-- `floor(6+a(n-1)+a(n-1))` -/
def P9157292715918781648.Spec : Prop :=
  ∀ n, (P9157292715918781648.a n : ℤ) = A250654 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9157292715918781648.correct : P9157292715918781648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250654, Nat.add_sub_cancel, A250654.P9157292715918781648.a, A250654.P5230803088626083405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250654

/-!
# A250655: Number of (n+1) X (7+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250655, the canonical program `A250655.P80028470227986854` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250655 has offset 1).

The definition of A250655 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250655.P80028470227986854

`ogf((81-74x)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250655

/-- `ogf((81-74x)/(1-3x+2x^2))` -/
def P80028470227986854.Spec : Prop :=
  ∀ n, P80028470227986854.a n = A250655 (n + 1)

theorem P80028470227986854.correct : P80028470227986854.Spec := by
  intro n
  simp only [A250655, Nat.add_sub_cancel]

end A250655

/-! ## A250655.P14061480374335666850

`3*a(n-1)-2*a(n-2)` with `a(0)=81, a(1)=169`
-/

namespace A250655.P14061480374335666850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [81, 169] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250655.P14061480374335666850

namespace A250655

/-- `3*a(n-1)-2*a(n-2)` -/
def P14061480374335666850.Spec : Prop :=
  ∀ n, P14061480374335666850.a n = A250655 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14061480374335666850.correct : P14061480374335666850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250655, Nat.add_sub_cancel, A250655.P14061480374335666850.a, A250655.P80028470227986854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250655

/-! ## A250655.P11906728481142094567

`2^n*49+(5*2^n-1)*7+2^(n+2)`
-/

namespace A250655.P11906728481142094567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n * 49 : ℤ) + ((5 * 2 ^ n : ℤ) - 1) * 7 + (2 ^ (n + 2) : ℤ)

end

end A250655.P11906728481142094567

namespace A250655

/-- `2^n*49+(5*2^n-1)*7+2^(n+2)` -/
def P11906728481142094567.Spec : Prop :=
  ∀ n, P11906728481142094567.a n = A250655 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11906728481142094567.correct : P11906728481142094567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250655, Nat.add_sub_cancel, A250655.P11906728481142094567.a, A250655.P80028470227986854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A250655

/-! ## A250655.P16467426842295574865

`2*(a(n-1)+3)+1` with `a(0)=81`
-/

namespace A250655.P16467426842295574865
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [81] fun n a =>
  2 * (a (n - 1) + 3) + 1

end

end A250655.P16467426842295574865

namespace A250655

/-- `2*(a(n-1)+3)+1` -/
def P16467426842295574865.Spec : Prop :=
  ∀ n, (P16467426842295574865.a n : ℤ) = A250655 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16467426842295574865.correct : P16467426842295574865.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250655, Nat.add_sub_cancel, A250655.P16467426842295574865.a, A250655.P80028470227986854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250655

/-! ## A250655.P2303912999929470380

`xor(6, A086225(n+3))`
-/

namespace A250655.P2303912999929470380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A086225 (n + 3))

end

end A250655.P2303912999929470380

namespace A250655

/-- `xor(6, A086225(n+3))` -/
def P2303912999929470380.Spec : Prop :=
  ∀ n, P2303912999929470380.a n = A250655 (n + 1)

end A250655

/-! ## A250655.P12453731912795599122

`or(1, 8*A086225(n))`
-/

namespace A250655.P12453731912795599122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (8 * A086225 n)

end

end A250655.P12453731912795599122

namespace A250655

/-- `or(1, 8*A086225(n))` -/
def P12453731912795599122.Spec : Prop :=
  ∀ n, P12453731912795599122.a n = A250655 (n + 1)

end A250655

/-! ## A250655.P1810211352287030602

`or(1, A139635(n+4)+2)`
-/

namespace A250655.P1810211352287030602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A139635 (n + 4) + 2)

end

end A250655.P1810211352287030602

namespace A250655

/-- `or(1, A139635(n+4)+2)` -/
def P1810211352287030602.Spec : Prop :=
  ∀ n, P1810211352287030602.a n = A250655 (n + 1)

end A250655

/-! ## A250655.P3876425590704515833

`or(1, A099944(n+3)+4)`
-/

namespace A250655.P3876425590704515833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A099944 (n + 3) + 4)

end

end A250655.P3876425590704515833

namespace A250655

/-- `or(1, A099944(n+3)+4)` -/
def P3876425590704515833.Spec : Prop :=
  ∀ n, P3876425590704515833.a n = A250655 (n + 1)

end A250655

/-!
# A250657: Number of (3+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250657, the canonical program `A250657.P3307041040459966666` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250657 has offset 1).

The definition of A250657 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250657.P3307041040459966666

`4*(n+1)²+19*(n+1)+16`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250657

/-- `4*(n+1)²+19*(n+1)+16` -/
def P3307041040459966666.Spec : Prop :=
  ∀ n, (P3307041040459966666.a n : ℤ) = A250657 (n + 1)

theorem P3307041040459966666.correct : P3307041040459966666.Spec := by
  intro n
  simp only [A250657, Nat.add_sub_cancel]

end A250657

/-! ## A250657.P12815985571992381552

`∑[a(n-1)+8]` with `a(0)=39, a(1)=31`
-/

namespace A250657.P12815985571992381552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [39, 31] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250657.P12815985571992381552

namespace A250657

/-- `∑[a(n-1)+8]` -/
def P12815985571992381552.Spec : Prop :=
  ∀ n, (P12815985571992381552.a n : ℤ) = A250657 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12815985571992381552.correct : P12815985571992381552.Spec := by
  sequence_tactic Tactics.keepers_merged [A250657] [A250657.P12815985571992381552.f1, A250657.P12815985571992381552.a, A250657.P3307041040459966666.a] []

end A250657

/-! ## A250657.P6041057332672748054

`abs(2-∑[a(n-1)-8])` with `a(0)=-37, a(1)=-31`
-/

namespace A250657.P6041057332672748054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-37, -31] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A250657.P6041057332672748054

namespace A250657

/-- `abs(2-∑[a(n-1)-8])` -/
def P6041057332672748054.Spec : Prop :=
  ∀ n, P6041057332672748054.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P11634458247600648783

`∑[2*a(n-1)-a(n-2)]` with `a(0)=39, a(1)=31, a(2)=39`
-/

namespace A250657.P11634458247600648783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [39, 31, 39] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250657.P11634458247600648783

namespace A250657

/-- `∑[2*a(n-1)-a(n-2)]` -/
def P11634458247600648783.Spec : Prop :=
  ∀ n, P11634458247600648783.a n = A250657 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11634458247600648783.correct : P11634458247600648783.Spec := by
  sequence_tactic Tactics.keepers_merged [A250657] [A250657.P11634458247600648783.f1, A250657.P11634458247600648783.a, A250657.P3307041040459966666.a] []

end A250657

/-! ## A250657.P7192469537012886912

`floor(a(n-1)+a(n-1)+8-a(n-2))` with `a(0)=39, a(1)=70`

`floor` is left out, it is the identity on integers.
-/

namespace A250657.P7192469537012886912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [39, 70] fun n a =>
  a (n - 1) + (a (n - 1) + (8 - a (n - 2)))

end

end A250657.P7192469537012886912

namespace A250657

/-- `floor(a(n-1)+a(n-1)+8-a(n-2))` -/
def P7192469537012886912.Spec : Prop :=
  ∀ n, P7192469537012886912.a n = A250657 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7192469537012886912.correct : P7192469537012886912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250657, Nat.add_sub_cancel, A250657.P7192469537012886912.a, A250657.P3307041040459966666.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250657, Nat.add_sub_cancel, A250657.P7192469537012886912.a, A250657.P3307041040459966666.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250657

/-! ## A250657.P2351609993173145905

`(A250658(n+1)-(n+1))/2`
-/

namespace A250657.P2351609993173145905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250658 (n + 1) - (n + 1 : ℤ) : ℚ) / 2

end

end A250657.P2351609993173145905

namespace A250657

/-- `(A250658(n+1)-(n+1))/2` -/
def P2351609993173145905.Spec : Prop :=
  ∀ n, P2351609993173145905.a n = (A250657 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2351609993173145905.correct : P2351609993173145905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250657] [A250657.P2351609993173145905.a, A250657.P3307041040459966666.a] [A250658, A250658.P12525471161855872583.a]

end A250657

/-! ## A250657.P13579115489916139762

`∑[Δ[A005818(n+1)²]-1]`
-/

namespace A250657.P13579115489916139762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250657.P13579115489916139762

namespace A250657

/-- `∑[Δ[A005818(n+1)²]-1]` -/
def P13579115489916139762.Spec : Prop :=
  ∀ n, P13579115489916139762.a n = A250657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13579115489916139762.correct : P13579115489916139762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250657] [A250657.P13579115489916139762.f2, A250657.P13579115489916139762.f1, A250657.P13579115489916139762.a, A250657.P3307041040459966666.a] [A005818, A005818.P7425641468792731073.a]

end A250657

/-! ## A250657.P3438589824679047461

`abs(6-A033954(n+3))`
-/

namespace A250657.P3438589824679047461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |6 - A033954 (n + 3)|

end

end A250657.P3438589824679047461

namespace A250657

/-- `abs(6-A033954(n+3))` -/
def P3438589824679047461.Spec : Prop :=
  ∀ n, P3438589824679047461.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P3857056568453475043

`abs(7-A033951(n+3))`
-/

namespace A250657.P3857056568453475043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |7 - A033951 (n + 3)|

end

end A250657.P3857056568453475043

namespace A250657

/-- `abs(7-A033951(n+3))` -/
def P3857056568453475043.Spec : Prop :=
  ∀ n, P3857056568453475043.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P17608863483464831078

`floor((A033587(n+3)-11)/2)`
-/

namespace A250657.P17608863483464831078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A033587 (n + 3) - 11 : ℚ) / 2⌋

end

end A250657.P17608863483464831078

namespace A250657

/-- `floor((A033587(n+3)-11)/2)` -/
def P17608863483464831078.Spec : Prop :=
  ∀ n, P17608863483464831078.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P9902177198389569964

`Δ[A023545(2*(n+1))-A000096(n)]`
-/

namespace A250657.P9902177198389569964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (2 * (n + 1)) - A000096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250657.P9902177198389569964

namespace A250657

/-- `Δ[A023545(2*(n+1))-A000096(n)]` -/
def P9902177198389569964.Spec : Prop :=
  ∀ n, P9902177198389569964.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P1890448806043171507

`Δ[A264443(2*n+1)-A167499(n)]`
-/

namespace A250657.P1890448806043171507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 (2 * n + 1) - A167499 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250657.P1890448806043171507

namespace A250657

/-- `Δ[A264443(2*n+1)-A167499(n)]` -/
def P1890448806043171507.Spec : Prop :=
  ∀ n, P1890448806043171507.a n = A250657 (n + 1)

end A250657

/-! ## A250657.P17092720185788849147

`Δ[A034857(2*n+3)-A052905(n)]`
-/

namespace A250657.P17092720185788849147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034857 (2 * n + 3) - A052905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250657.P17092720185788849147

namespace A250657

/-- `Δ[A034857(2*n+3)-A052905(n)]` -/
def P17092720185788849147.Spec : Prop :=
  ∀ n, P17092720185788849147.a n = A250657 (n + 1)

end A250657

/-!
# A250658: Number of (4+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250658, the canonical program `A250658.P12525471161855872583` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250658 has offset 1).

The definition of A250658 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250658.P12525471161855872583

`ogf((79-95x+32x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250658

/-- `ogf((79-95x+32x^2)/(1-3x+3x^2-x^3))` -/
def P12525471161855872583.Spec : Prop :=
  ∀ n, P12525471161855872583.a n = A250658 (n + 1)

theorem P12525471161855872583.correct : P12525471161855872583.Spec := by
  intro n
  simp only [A250658, Nat.add_sub_cancel]

end A250658

/-! ## A250658.P1560619900725300945

`8*(n+1)²+39*(n+1)+32`
-/

namespace A250658.P1560619900725300945
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (n + 1) ^ 2 + 39 * (n + 1) + 32

end

end A250658.P1560619900725300945

namespace A250658

/-- `8*(n+1)²+39*(n+1)+32` -/
def P1560619900725300945.Spec : Prop :=
  ∀ n, (P1560619900725300945.a n : ℤ) = A250658 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1560619900725300945.correct : P1560619900725300945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250658, Nat.add_sub_cancel, A250658.P1560619900725300945.a, A250658.P12525471161855872583.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250658

/-! ## A250658.P3259164417238898378

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=79, a(1)=142, a(2)=221`
-/

namespace A250658.P3259164417238898378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [79, 142, 221] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A250658.P3259164417238898378

namespace A250658

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P3259164417238898378.Spec : Prop :=
  ∀ n, P3259164417238898378.a n = A250658 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3259164417238898378.correct : P3259164417238898378.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250658, Nat.add_sub_cancel, A250658.P3259164417238898378.a, A250658.P12525471161855872583.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250658

/-! ## A250658.P6162376032423455966

`(A250659(n+1)-(n+1))/2`
-/

namespace A250658.P6162376032423455966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250659 (n + 1) - (n + 1 : ℤ) : ℚ) / 2

end

end A250658.P6162376032423455966

namespace A250658

/-- `(A250659(n+1)-(n+1))/2` -/
def P6162376032423455966.Spec : Prop :=
  ∀ n, P6162376032423455966.a n = (A250658 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6162376032423455966.correct : P6162376032423455966.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250658, Nat.add_sub_cancel, A250658.P6162376032423455966.a, A250658.P12525471161855872583.a, A250659, A250659.P14101645898004072326.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [79, -95, 32] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [159, -191, 64] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250658

/-! ## A250658.P17953763738702858700

`Δ[∑[A051938(4*n+9)]+∑[n+5]]`
-/

namespace A250658.P17953763738702858700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051938 (4 * n + 9)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250658.P17953763738702858700

namespace A250658

/-- `Δ[∑[A051938(4*n+9)]+∑[n+5]]` -/
def P17953763738702858700.Spec : Prop :=
  ∀ n, P17953763738702858700.a n = A250658 (n + 1)

end A250658

/-! ## A250658.P3664385484537178873

`∑[A004767(A004767(abs(1-n)+3))]`
-/

namespace A250658.P3664385484537178873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 (A004767 (|1 - (n : ℤ)| + 3).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250658.P3664385484537178873

namespace A250658

/-- `∑[A004767(A004767(abs(1-n)+3))]` -/
def P3664385484537178873.Spec : Prop :=
  ∀ n, P3664385484537178873.a n = A250658 (n + 1)

end A250658

/-! ## A250658.P18407653692925142509

`∑[A004273(Δ[A005818(n+1)²])]`
-/

namespace A250658.P18407653692925142509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250658.P18407653692925142509

namespace A250658

/-- `∑[A004273(Δ[A005818(n+1)²])]` -/
def P18407653692925142509.Spec : Prop :=
  ∀ n, P18407653692925142509.a n = A250658 (n + 1)

end A250658

/-!
# A250659: Number of (5+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250659, the canonical program `A250659.P14101645898004072326` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250659 has offset 1).

The definition of A250659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250659.P14101645898004072326

`ogf((159-191x+64x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250659

/-- `ogf((159-191x+64x^2)/(1-3x+3x^2-x^3))` -/
def P14101645898004072326.Spec : Prop :=
  ∀ n, P14101645898004072326.a n = A250659 (n + 1)

theorem P14101645898004072326.correct : P14101645898004072326.Spec := by
  intro n
  simp only [A250659, Nat.add_sub_cancel]

end A250659

/-! ## A250659.P3051639238593034552

`16*(n+1)²+79*(n+1)+64`
-/

namespace A250659.P3051639238593034552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * (n + 1) ^ 2 + 79 * (n + 1) + 64

end

end A250659.P3051639238593034552

namespace A250659

/-- `16*(n+1)²+79*(n+1)+64` -/
def P3051639238593034552.Spec : Prop :=
  ∀ n, (P3051639238593034552.a n : ℤ) = A250659 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3051639238593034552.correct : P3051639238593034552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250659, Nat.add_sub_cancel, A250659.P3051639238593034552.a, A250659.P14101645898004072326.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250659

/-! ## A250659.P12799925188434350410

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=159, a(1)=286, a(2)=445`
-/

namespace A250659.P12799925188434350410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [159, 286, 445] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A250659.P12799925188434350410

namespace A250659

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P12799925188434350410.Spec : Prop :=
  ∀ n, P12799925188434350410.a n = A250659 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12799925188434350410.correct : P12799925188434350410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250659, Nat.add_sub_cancel, A250659.P12799925188434350410.a, A250659.P14101645898004072326.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250659

/-! ## A250659.P18147637434295035757

`(A250660(1+n)-(n+1))/2`
-/

namespace A250659.P18147637434295035757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250660 (1 + n) - (n + 1 : ℤ) : ℚ) / 2

end

end A250659.P18147637434295035757

namespace A250659

/-- `(A250660(1+n)-(n+1))/2` -/
def P18147637434295035757.Spec : Prop :=
  ∀ n, P18147637434295035757.a n = (A250659 (n + 1) : ℚ)

end A250659

/-! ## A250659.P4055909958156410949

`Δ[32*A005286(n)-A000124(n)]`
-/

namespace A250659.P4055909958156410949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  32 * A005286 n - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250659.P4055909958156410949

namespace A250659

/-- `Δ[32*A005286(n)-A000124(n)]` -/
def P4055909958156410949.Spec : Prop :=
  ∀ n, P4055909958156410949.a n = A250659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4055909958156410949.correct : P4055909958156410949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250659] [A250659.P4055909958156410949.f1, A250659.P4055909958156410949.a, A250659.P14101645898004072326.a] [A000124, A000124.P675563980313077261.a, A005286, A005286.P17547056377097703813.a]

end A250659

/-! ## A250659.P18405361643111702702

`Δ[32*A005286(n)-A000217(n)]`
-/

namespace A250659.P18405361643111702702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  32 * A005286 n - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250659.P18405361643111702702

namespace A250659

/-- `Δ[32*A005286(n)-A000217(n)]` -/
def P18405361643111702702.Spec : Prop :=
  ∀ n, P18405361643111702702.a n = A250659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18405361643111702702.correct : P18405361643111702702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250659] [A250659.P18405361643111702702.f1, A250659.P18405361643111702702.a, A250659.P14101645898004072326.a] [A000217, A000217.P10269402890581615239.a, A005286, A005286.P17547056377097703813.a]

end A250659

/-! ## A250659.P538093913070155263

`Δ[32*A005586(n)-A000124(n)]`
-/

namespace A250659.P538093913070155263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  32 * A005586 n - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250659.P538093913070155263

namespace A250659

/-- `Δ[32*A005586(n)-A000124(n)]` -/
def P538093913070155263.Spec : Prop :=
  ∀ n, P538093913070155263.a n = A250659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P538093913070155263.correct : P538093913070155263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250659] [A250659.P538093913070155263.f1, A250659.P538093913070155263.a, A250659.P14101645898004072326.a] [A000124, A000124.P675563980313077261.a, A005586, A005586.P9208734561395852364.a]

end A250659

/-! ## A250659.P16082077646588054087

`Δ[32*A005586(n)-A000217(n)]`
-/

namespace A250659.P16082077646588054087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  32 * A005586 n - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250659.P16082077646588054087

namespace A250659

/-- `Δ[32*A005586(n)-A000217(n)]` -/
def P16082077646588054087.Spec : Prop :=
  ∀ n, P16082077646588054087.a n = A250659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16082077646588054087.correct : P16082077646588054087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250659] [A250659.P16082077646588054087.f1, A250659.P16082077646588054087.a, A250659.P14101645898004072326.a] [A000217, A000217.P10269402890581615239.a, A005586, A005586.P9208734561395852364.a]

end A250659

/-! ## A250659.P5826532180338529451

`∑[A239128(abs(1-n)+4)]`
-/

namespace A250659.P5826532180338529451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239128 (|1 - (n : ℤ)| + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250659.P5826532180338529451

namespace A250659

/-- `∑[A239128(abs(1-n)+4)]` -/
def P5826532180338529451.Spec : Prop :=
  ∀ n, P5826532180338529451.a n = A250659 (n + 1)

end A250659

/-! ## A250659.P5207316936618622988

`∑[A047524(Δ[A005818(n+1)²])]`
-/

namespace A250659.P5207316936618622988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047524 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250659.P5207316936618622988

namespace A250659

/-- `∑[A047524(Δ[A005818(n+1)²])]` -/
def P5207316936618622988.Spec : Prop :=
  ∀ n, P5207316936618622988.a n = A250659 (n + 1)

end A250659

/-!
# A250660: Number of (6+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250660, the canonical program `A250660.P15113403406162750905` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250660 has offset 1).

The definition of A250660 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250660.P15113403406162750905

`ogf((319-383x+128x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250660

/-- `ogf((319-383x+128x^2)/(1-3x+3x^2-x^3))` -/
def P15113403406162750905.Spec : Prop :=
  ∀ n, P15113403406162750905.a n = A250660 (n + 1)

theorem P15113403406162750905.correct : P15113403406162750905.Spec := by
  intro n
  simp only [A250660, Nat.add_sub_cancel]

end A250660

/-! ## A250660.P8657093867840067945

`32*(n+1)²+159*(n+1)+128`
-/

namespace A250660.P8657093867840067945
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * (n + 1) ^ 2 + 159 * (n + 1) + 128

end

end A250660.P8657093867840067945

namespace A250660

/-- `32*(n+1)²+159*(n+1)+128` -/
def P8657093867840067945.Spec : Prop :=
  ∀ n, (P8657093867840067945.a n : ℤ) = A250660 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8657093867840067945.correct : P8657093867840067945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250660, Nat.add_sub_cancel, A250660.P8657093867840067945.a, A250660.P15113403406162750905.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250660

/-! ## A250660.P6832646842369896071

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=319, a(1)=574, a(2)=893`
-/

namespace A250660.P6832646842369896071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [319, 574, 893] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A250660.P6832646842369896071

namespace A250660

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P6832646842369896071.Spec : Prop :=
  ∀ n, P6832646842369896071.a n = A250660 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6832646842369896071.correct : P6832646842369896071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250660, Nat.add_sub_cancel, A250660.P6832646842369896071.a, A250660.P15113403406162750905.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250660

/-! ## A250660.P13708884734964839868

`floor((A250661(n+1)-n)/2)`
-/

namespace A250660.P13708884734964839868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A250661 (n + 1) - (n : ℤ) : ℚ) / 2⌋

end

end A250660.P13708884734964839868

namespace A250660

/-- `floor((A250661(n+1)-n)/2)` -/
def P13708884734964839868.Spec : Prop :=
  ∀ n, P13708884734964839868.a n = A250660 (n + 1)

end A250660

/-! ## A250660.P17378549237770191057

`Δ[64*A005286(n)-A000124(n)]`
-/

namespace A250660.P17378549237770191057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * A005286 n - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250660.P17378549237770191057

namespace A250660

/-- `Δ[64*A005286(n)-A000124(n)]` -/
def P17378549237770191057.Spec : Prop :=
  ∀ n, P17378549237770191057.a n = A250660 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17378549237770191057.correct : P17378549237770191057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250660] [A250660.P17378549237770191057.f1, A250660.P17378549237770191057.a, A250660.P15113403406162750905.a] [A000124, A000124.P675563980313077261.a, A005286, A005286.P17547056377097703813.a]

end A250660

/-! ## A250660.P9756566099906911230

`Δ[64*A005286(n)-A000217(n)]`
-/

namespace A250660.P9756566099906911230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * A005286 n - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250660.P9756566099906911230

namespace A250660

/-- `Δ[64*A005286(n)-A000217(n)]` -/
def P9756566099906911230.Spec : Prop :=
  ∀ n, P9756566099906911230.a n = A250660 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9756566099906911230.correct : P9756566099906911230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250660] [A250660.P9756566099906911230.f1, A250660.P9756566099906911230.a, A250660.P15113403406162750905.a] [A000217, A000217.P10269402890581615239.a, A005286, A005286.P17547056377097703813.a]

end A250660

/-! ## A250660.P9403415560277328057

`Δ[64*A005586(n)-A000124(n)]`
-/

namespace A250660.P9403415560277328057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * A005586 n - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250660.P9403415560277328057

namespace A250660

/-- `Δ[64*A005586(n)-A000124(n)]` -/
def P9403415560277328057.Spec : Prop :=
  ∀ n, P9403415560277328057.a n = A250660 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9403415560277328057.correct : P9403415560277328057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250660] [A250660.P9403415560277328057.f1, A250660.P9403415560277328057.a, A250660.P15113403406162750905.a] [A000124, A000124.P675563980313077261.a, A005586, A005586.P9208734561395852364.a]

end A250660

/-! ## A250660.P17462972285120261997

`Δ[64*A005586(n)-A000217(n)]`
-/

namespace A250660.P17462972285120261997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * A005586 n - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250660.P17462972285120261997

namespace A250660

/-- `Δ[64*A005586(n)-A000217(n)]` -/
def P17462972285120261997.Spec : Prop :=
  ∀ n, P17462972285120261997.a n = A250660 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17462972285120261997.correct : P17462972285120261997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250660] [A250660.P17462972285120261997.f1, A250660.P17462972285120261997.a, A250660.P15113403406162750905.a] [A000217, A000217.P10269402890581615239.a, A005586, A005586.P9208734561395852364.a]

end A250660

/-!
# A250661: Number of (7+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250661, the canonical program `A250661.P14796329929780912272` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250661 has offset 1).

The definition of A250661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250661.P14796329929780912272

`ogf((639-767x+256x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250661

/-- `ogf((639-767x+256x^2)/(1-3x+3x^2-x^3))` -/
def P14796329929780912272.Spec : Prop :=
  ∀ n, P14796329929780912272.a n = A250661 (n + 1)

theorem P14796329929780912272.correct : P14796329929780912272.Spec := by
  intro n
  simp only [A250661, Nat.add_sub_cancel]

end A250661

/-! ## A250661.P9770252859539275233

`64*(n+1)²+319*(n+1)+256`
-/

namespace A250661.P9770252859539275233
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64 * (n + 1) ^ 2 + 319 * (n + 1) + 256

end

end A250661.P9770252859539275233

namespace A250661

/-- `64*(n+1)²+319*(n+1)+256` -/
def P9770252859539275233.Spec : Prop :=
  ∀ n, (P9770252859539275233.a n : ℤ) = A250661 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9770252859539275233.correct : P9770252859539275233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250661, Nat.add_sub_cancel, A250661.P9770252859539275233.a, A250661.P14796329929780912272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250661

/-! ## A250661.P11370363611545095197

`Δ[∑[∑[A157951(n+2)]]-(n+1)²]`
-/

namespace A250661.P11370363611545095197
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157951 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250661.P11370363611545095197

namespace A250661

/-- `Δ[∑[∑[A157951(n+2)]]-(n+1)²]` -/
def P11370363611545095197.Spec : Prop :=
  ∀ n, P11370363611545095197.a n = A250661 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11370363611545095197.correct : P11370363611545095197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250661] [A250661.P11370363611545095197.f3, A250661.P11370363611545095197.f2, A250661.P11370363611545095197.f1, A250661.P11370363611545095197.a, A250661.P14796329929780912272.a] [A157951, A157951.P4580848866771164817.a]

end A250661

/-! ## A250661.P13945985806133672669

`A017138(A004771(n+4))%A157948(n+5)`
-/

namespace A250661.P13945985806133672669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017138 (A004771 (n + 4)).toNat) (A157948 (n + 5))

end

end A250661.P13945985806133672669

namespace A250661

/-- `A017138(A004771(n+4))%A157948(n+5)` -/
def P13945985806133672669.Spec : Prop :=
  ∀ n, P13945985806133672669.a n = A250661 (n + 1)

end A250661

/-! ## A250661.P7012901699866179548

`A250656(A056119(n)+28)`
-/

namespace A250661.P7012901699866179548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250656 (A056119 n + 28).toNat

end

end A250661.P7012901699866179548

namespace A250661

/-- `A250656(A056119(n)+28)` -/
def P7012901699866179548.Spec : Prop :=
  ∀ n, P7012901699866179548.a n = A250661 (n + 1)

end A250661

/-!
# A250663: Number of tilings of a 12 X n rectangle using 2n hexominoes of shape I.

The programs for A250663, there is no canonical definition to state claims against.
-/

/-! ## A250663.P6706130393562016044

`A250662(A046691(n+5)-3)`
-/

namespace A250663.P6706130393562016044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250662 (A046691 (n + 5) - 3).toNat

end

end A250663.P6706130393562016044

/-! ## A250663.P7245737182987907555

`A375763(A041205(n))`
-/

namespace A250663.P7245737182987907555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375763 (A041205 n).toNat

end

end A250663.P7245737182987907555

/-! ## A250663.P7955847962134042413

`A176346(A363813(n))`
-/

namespace A250663.P7955847962134042413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176346 (A363813 n).toNat

end

end A250663.P7955847962134042413

/-! ## A250663.P5686063756099940630

`A258208(A394799(n))`
-/

namespace A250663.P5686063756099940630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258208 (A394799 n).toNat

end

end A250663.P5686063756099940630

/-! ## A250663.P11477608969501750517

`A069481(A364468(n+1))`
-/

namespace A250663.P11477608969501750517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069481 (A364468 (n + 1)).toNat

end

end A250663.P11477608969501750517

/-!
# A250664: Number of tilings of a 14 X n rectangle using 2n heptominoes of shape I.

The programs for A250664, there is no canonical definition to state claims against.
-/

/-! ## A250664.P11143611462113070142

`A250662(A155212(n+4))`
-/

namespace A250664.P11143611462113070142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250662 (A155212 (n + 4)).toNat

end

end A250664.P11143611462113070142

/-! ## A250664.P12337233119615272726

`A274933(A250665(n+1))`
-/

namespace A250664.P12337233119615272726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274933 (A250665 (n + 1)).toNat

end

end A250664.P12337233119615272726

/-! ## A250664.P888933847717652705

`A246698(A250665(n+1))`
-/

namespace A250664.P888933847717652705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246698 (A250665 (n + 1)).toNat

end

end A250664.P888933847717652705

/-! ## A250664.P3131229501602987550

`A153903(A047197(n+2))`
-/

namespace A250664.P3131229501602987550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153903 (A047197 (n + 2)).toNat

end

end A250664.P3131229501602987550

/-!
# A250665: Number of tilings of a 16 X n rectangle using 2n octominoes of shape I.

The programs for A250665, there is no canonical definition to state claims against.
-/

/-! ## A250665.P9682056071235092458

`A250662(eq[8, A025581(n)])`
-/

namespace A250665.P9682056071235092458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250662 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A250665.P9682056071235092458

/-! ## A250665.P5612233526370968116

`A114800(n+2)-A070939(A000079(n))`
-/

namespace A250665.P5612233526370968116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (n + 2) - A070939 (A000079 n).toNat

end

end A250665.P5612233526370968116

/-! ## A250665.P1254899699164602511

`A094802(A250666(n+1))`
-/

namespace A250665.P1254899699164602511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A250666 (n + 1)).toNat

end

end A250665.P1254899699164602511

/-! ## A250665.P1602603103103149603

`A257347(A323423(n+1))`
-/

namespace A250665.P1602603103103149603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257347 (A323423 (n + 1)).toNat

end

end A250665.P1602603103103149603

/-! ## A250665.P10303324367684378979

`A391991(A298122(n+1))`
-/

namespace A250665.P10303324367684378979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391991 (A298122 (n + 1)).toNat

end

end A250665.P10303324367684378979

/-!
# A250666: Number of tilings of a 18 X n rectangle using 2n nonominoes of shape I.

The programs for A250666, there is no canonical definition to state claims against.
-/

/-! ## A250666.P3659591787071083109

`A250662(eq[9, A025581(n)])`
-/

namespace A250666.P3659591787071083109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250662 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A250666.P3659591787071083109

/-! ## A250666.P4120191321163770763

`A114806(n+2)-A000005(A000079(n))`
-/

namespace A250666.P4120191321163770763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 (n + 2) - A000005 (A000079 n).toNat

end

end A250666.P4120191321163770763

/-! ## A250666.P10156600330136203469

`A254661(A238919(n))`
-/

namespace A250666.P10156600330136203469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254661 (A238919 n).toNat

end

end A250666.P10156600330136203469

/-! ## A250666.P9461194960532767854

`A053035(A127194(n+2))`
-/

namespace A250666.P9461194960532767854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053035 (A127194 (n + 2)).toNat

end

end A250666.P9461194960532767854

/-!
# A250667: Number of tilings of a 20 X n rectangle using 2n decominoes of shape I.

The programs for A250667, there is no canonical definition to state claims against.
-/

/-! ## A250667.P6056695757439108957

`A250662(A056000(n+7)-1)`
-/

namespace A250667.P6056695757439108957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250662 (A056000 (n + 7) - 1).toNat

end

end A250667.P6056695757439108957

/-! ## A250667.P17006437019724514770

`A020753(n+1)*A053392(n)+1`
-/

namespace A250667.P17006437019724514770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020753 (n + 1) * A053392 n + 1

end

end A250667.P17006437019724514770

/-! ## A250667.P3123554078833060330

`A020753(n+1)*A307629(n)+1`
-/

namespace A250667.P3123554078833060330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020753 (n + 1) * A307629 n + 1

end

end A250667.P3123554078833060330

/-! ## A250667.P13036085858847874570

`A004442(A020753(n+1)*A307629(n))`
-/

namespace A250667.P13036085858847874570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A020753 (n + 1) * A307629 n).toNat

end

end A250667.P13036085858847874570

/-! ## A250667.P13010219191104736183

`A194058(A127194(n+1))`
-/

namespace A250667.P13010219191104736183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194058 (A127194 (n + 1)).toNat

end

end A250667.P13010219191104736183

/-!
# A250668: Number of (n+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250668, there is no canonical definition to state claims against.
-/

/-! ## A250668.P1185479387934904027

`A250676(∑[4*n]+1)`
-/

namespace A250668.P1185479387934904027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250668.P1185479387934904027

/-! ## A250668.P16859249052580563685

`record[A250676(Δ[A235355(n)])]`
-/

namespace A250668.P16859249052580563685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250668.P16859249052580563685

/-!
# A250669: Number of (n+1)X(1+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250669, there is no canonical definition to state claims against.
-/

/-! ## A250669.P12385434943722218168

`A250676(∑[1+n])`
-/

namespace A250669.P12385434943722218168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250669.P12385434943722218168

/-! ## A250669.P7025945131364309532

`A250691(∑[1+n])`
-/

namespace A250669.P7025945131364309532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250669.P7025945131364309532

/-! ## A250669.P6058773321887475972

`record[A250676(abs(A122432(n)))]`
-/

namespace A250669.P6058773321887475972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250669.P6058773321887475972

/-! ## A250669.P13519565184215481976

`record[A250691(abs(A122432(n)))]`
-/

namespace A250669.P13519565184215481976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250669.P13519565184215481976

/-! ## A250669.P17430484589833321148

`record[A250676(A115017(n+1))]`
-/

namespace A250669.P17430484589833321148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A115017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250669.P17430484589833321148

/-!
# A250670: Number of (n+1)X(2+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250670, there is no canonical definition to state claims against.
-/

/-! ## A250670.P17125951671796948450

`A250676(∑[2+n])`
-/

namespace A250670.P17125951671796948450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250670.P17125951671796948450

/-! ## A250670.P18232502793660667046

`record[A250676(A117142(n+2))]`
-/

namespace A250670.P18232502793660667046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A117142 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250670.P18232502793660667046

/-! ## A250670.P3867208311790092933

`record[A250676(Δ[A003453(n+5)])]`
-/

namespace A250670.P3867208311790092933
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250670.P3867208311790092933

/-! ## A250670.P7876725722323238724

`record[A250676(A000096(∑{e}[n+1, #]+1))]`
-/

namespace A250670.P7876725722323238724
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A000096 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250670.P7876725722323238724

/-!
# A250671: Number of (n+1)X(3+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250671, there is no canonical definition to state claims against.
-/

/-! ## A250671.P16719868211010774137

`A250676(∑[n+3]+1)`
-/

namespace A250671.P16719868211010774137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250671.P16719868211010774137

/-!
# A250672: Number of (n+1)X(4+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250672, there is no canonical definition to state claims against.
-/

/-! ## A250672.P15120691977242087425

`A250676(∑[n+4]+3)`
-/

namespace A250672.P15120691977242087425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250672.P15120691977242087425

/-!
# A250673: Number of (n+1)X(5+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250673, there is no canonical definition to state claims against.
-/

/-! ## A250673.P837908279141385078

`A250676(∑[n+5]+6)`
-/

namespace A250673.P837908279141385078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250673.P837908279141385078

/-!
# A250674: Number of (n+1)X(6+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250674, there is no canonical definition to state claims against.
-/

/-! ## A250674.P17486417689753391692

`A250676(A052905(n+3))`
-/

namespace A250674.P17486417689753391692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A052905 (n + 3)).toNat

end

end A250674.P17486417689753391692

/-!
# A250675: Number of (n+1)X(7+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250675, there is no canonical definition to state claims against.
-/

/-! ## A250675.P7357952844179271528

`A250676(A055999(n+4))`
-/

namespace A250675.P7357952844179271528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A055999 (n + 4)).toNat

end

end A250675.P7357952844179271528

/-!
# A250677: Number of (1+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250677, there is no canonical definition to state claims against.
-/

/-! ## A250677.P11700363781658850973

`A250676(∑[n]+1)`
-/

namespace A250677.P11700363781658850973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250677.P11700363781658850973

/-! ## A250677.P13134135080084564739

`record[A250676(∑[floor(n/2)^(n%2)])]`
-/

namespace A250677.P13134135080084564739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ ^ (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250677.P13134135080084564739

/-! ## A250677.P12605368117361222980

`record[A250676(∑[A057979(n)])]`
-/

namespace A250677.P12605368117361222980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250677.P12605368117361222980

/-! ## A250677.P5866400136946802724

`record[A250676(A056534(n+1))]`
-/

namespace A250677.P5866400136946802724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A056534 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250677.P5866400136946802724

/-! ## A250677.P1640051717494446355

`record[A250676(A114091(n+1))]`
-/

namespace A250677.P1640051717494446355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250677.P1640051717494446355

/-!
# A250678: Number of (2+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250678, there is no canonical definition to state claims against.
-/

/-! ## A250678.P15859574918583982442

`A250676(∑[n+1]+2)`
-/

namespace A250678.P15859574918583982442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250678.P15859574918583982442

/-! ## A250678.P1604533470381653489

`record[A250676(A133263(val(n+1, 2)+1))]`
-/

namespace A250678.P1604533470381653489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A133263 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250678.P1604533470381653489

/-! ## A250678.P12814177702580495266

`record[A250676(n+3)/A049375(n+1)]`
-/

namespace A250678.P12814177702580495266
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250676 (n + 3) : ℚ) / (A049375 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250678.P12814177702580495266

/-!
# A250679: Number of (3+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250679, there is no canonical definition to state claims against.
-/

/-! ## A250679.P8130009705821699341

`A250676(∑[n+2]+4)`
-/

namespace A250679.P8130009705821699341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250679.P8130009705821699341

/-!
# A250680: Number of (4+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250680, there is no canonical definition to state claims against.
-/

/-! ## A250680.P18279269638288547507

`A250676(∑[n+3]+7)`
-/

namespace A250680.P18279269638288547507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250680.P18279269638288547507

/-!
# A250681: Number of (5+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250681, there is no canonical definition to state claims against.
-/

/-! ## A250681.P9141611460647491871

`A250676(A077169(n+5))`
-/

namespace A250681.P9141611460647491871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A077169 (n + 5)).toNat

end

end A250681.P9141611460647491871

/-!
# A250682: Number of (6+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250682, there is no canonical definition to state claims against.
-/

/-! ## A250682.P3479015570348029124

`A250676(A166136(n+4))`
-/

namespace A250682.P3479015570348029124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A166136 (n + 4)).toNat

end

end A250682.P3479015570348029124

/-!
# A250683: Number of (7+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250683, there is no canonical definition to state claims against.
-/

/-! ## A250683.P5514110039409335358

`A250676(A167487(n+5))`
-/

namespace A250683.P5514110039409335358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (A167487 (n + 5)).toNat

end

end A250683.P5514110039409335358

/-! ## A250683.P13889783041633310967

`record[A250676(lt[8, A066657(n)])]`
-/

namespace A250683.P13889783041633310967
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250676 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250683.P13889783041633310967

/-!
# A250684: Number of (n+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250684, there is no canonical definition to state claims against.
-/

/-! ## A250684.P17708088823129087996

`A250691(∑[4*n]+1)`
-/

namespace A250684.P17708088823129087996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250684.P17708088823129087996

/-! ## A250684.P1271435707410319770

`record[A250691(Δ[A235355(n)])]`
-/

namespace A250684.P1271435707410319770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250684.P1271435707410319770

/-!
# A250685: Number of (n+1)X(2+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250685, there is no canonical definition to state claims against.
-/

/-! ## A250685.P4029310330305243505

`A250691(∑[2+n])`
-/

namespace A250685.P4029310330305243505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250685.P4029310330305243505

/-! ## A250685.P10966358831985457460

`record[A250691(abs(A201163(n)))]`
-/

namespace A250685.P10966358831985457460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250685.P10966358831985457460

/-! ## A250685.P9993001104398812211

`record[A250691(A333530(n+1))]`
-/

namespace A250685.P9993001104398812211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A333530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250685.P9993001104398812211

/-! ## A250685.P17992872396079555271

`record[A250691(Δ[A003453(n+5)])]`
-/

namespace A250685.P17992872396079555271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250685.P17992872396079555271

/-!
# A250686: Number of (n+1) X (3+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250686, there is no canonical definition to state claims against.
-/

/-! ## A250686.P3369475745374181427

`A250691(∑[n+3]+1)`
-/

namespace A250686.P3369475745374181427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250686.P3369475745374181427

/-! ## A250686.P14743937070142064592

`record[A250691(A198464(n+1))]`
-/

namespace A250686.P14743937070142064592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250686.P14743937070142064592

/-!
# A250687: Number of (n+1)X(4+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250687, there is no canonical definition to state claims against.
-/

/-! ## A250687.P12746430245738652295

`A250691(∑[n+4]+3)`
-/

namespace A250687.P12746430245738652295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250687.P12746430245738652295

/-!
# A250688: Number of (n+1)X(5+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250688, there is no canonical definition to state claims against.
-/

/-! ## A250688.P6377410971607241335

`A250691(∑[n+5]+6)`
-/

namespace A250688.P6377410971607241335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250688.P6377410971607241335

/-!
# A250689: Number of (n+1)X(6+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250689, there is no canonical definition to state claims against.
-/

/-! ## A250689.P292719798211575765

`A250691(A052905(n+3))`
-/

namespace A250689.P292719798211575765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A052905 (n + 3)).toNat

end

end A250689.P292719798211575765

/-!
# A250690: Number of (n+1)X(7+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250690, there is no canonical definition to state claims against.
-/

/-! ## A250690.P6674472913212585688

`A250691(A055999(n+4))`
-/

namespace A250690.P6674472913212585688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A055999 (n + 4)).toNat

end

end A250690.P6674472913212585688

/-!
# A250692: Number of (1+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250692, there is no canonical definition to state claims against.
-/

/-! ## A250692.P283334778167074478

`A250691(∑[n]+1)`
-/

namespace A250692.P283334778167074478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250692.P283334778167074478

/-! ## A250692.P15118309489910847170

`record[A250691(A049780(n)+1)]`
-/

namespace A250692.P15118309489910847170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A049780 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250692.P15118309489910847170

/-! ## A250692.P1802135666263595456

`record[A250691(A056536(n+1))]`
-/

namespace A250692.P1802135666263595456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250692.P1802135666263595456

/-! ## A250692.P16958203393299745871

`record[A250691(A114091(n+1))]`
-/

namespace A250692.P16958203393299745871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250692.P16958203393299745871

/-! ## A250692.P18191803513642892190

`record[A250691(A286235(n+1))]`
-/

namespace A250692.P18191803513642892190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A286235 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250692.P18191803513642892190

/-!
# A250693: Number of (2+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250693, there is no canonical definition to state claims against.
-/

/-! ## A250693.P14452579159835723613

`A250691(∑[n+1]+2)`
-/

namespace A250693.P14452579159835723613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250693.P14452579159835723613

/-! ## A250693.P383452984011836367

`record[A250691(A130270(n+1)+2)]`
-/

namespace A250693.P383452984011836367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A130270 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250693.P383452984011836367

/-! ## A250693.P2615313423642213286

`record[A250691(A286157(n+1)+2)]`
-/

namespace A250693.P2615313423642213286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A286157 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250693.P2615313423642213286

/-!
# A250694: Number of (3+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250694, there is no canonical definition to state claims against.
-/

/-! ## A250694.P16650860011690531512

`A250691(∑[n+2]+4)`
-/

namespace A250694.P16650860011690531512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250694.P16650860011690531512

/-!
# A250695: Number of (4+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250695, there is no canonical definition to state claims against.
-/

/-! ## A250695.P3355569613404025579

`A250691(∑[n+3]+7)`
-/

namespace A250695.P3355569613404025579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250695.P3355569613404025579

/-!
# A250696: Number of (5+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250696, there is no canonical definition to state claims against.
-/

/-! ## A250696.P5076921902354434962

`A250691(∑[n+4]+11)`
-/

namespace A250696.P5076921902354434962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250696.P5076921902354434962

/-!
# A250697: Number of (6+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250697, there is no canonical definition to state claims against.
-/

/-! ## A250697.P6056236831275827522

`A250691((∑[(n+3)²+6]+30)%(2*(∑[∑[n+2]+3]+7)))`
-/

namespace A250697.P6056236831275827522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) ^ 2 + 6

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 ((∑ j ∈ Finset.range (n + 1), f1 j + 30) % (2 * (∑ j ∈ Finset.range (n + 1), f2 j + 7)))

end

end A250697.P6056236831275827522

/-!
# A250698: Number of (7+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250698, there is no canonical definition to state claims against.
-/

/-! ## A250698.P14407880480374367110

`A250691(A302537(n)+27)`
-/

namespace A250698.P14407880480374367110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250691 (A302537 n + 27).toNat

end

end A250698.P14407880480374367110

/-!
# A250699: Number of (n+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250699, there is no canonical definition to state claims against.
-/

/-! ## A250699.P4494707818792068490

`A250707(∑[4*n]+1)`
-/

namespace A250699.P4494707818792068490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250699.P4494707818792068490

/-! ## A250699.P12890848303405634927

`record[gcd(A003987(n), A250707(n+1))]`
-/

namespace A250699.P12890848303405634927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A250707 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250699.P12890848303405634927

