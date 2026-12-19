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
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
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
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C001
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A192900: Number of nXnXn triangular 0..4 arrays with each element equal to at least two neighbors and with new values 0..4 introduced in row major order.

The programs for A192900, there is no canonical definition to state claims against.
-/

/-! ## A192900.P1501971639576116915

`A192901(n+1)-A003987(A192889(n+1))`
-/

namespace A192900.P1501971639576116915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192901 (n + 1) - A003987 (A192889 (n + 1)).toNat

end

end A192900.P1501971639576116915

/-! ## A192900.P3320184384489210251

`A192903(n+1)-A003987(A192889(n+1))`
-/

namespace A192900.P3320184384489210251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192903 (n + 1) - A003987 (A192889 (n + 1)).toNat

end

end A192900.P3320184384489210251

/-!
# A192901: Number of nXnXn triangular 0..5 arrays with each element equal to at least two neighbors and with new values 0..5 introduced in row major order.

The programs for A192901, there is no canonical definition to state claims against.
-/

/-! ## A192901.P4323486033727644548

`A192902(A005940(n+1))`
-/

namespace A192901.P4323486033727644548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192902 (A005940 (n + 1)).toNat

end

end A192901.P4323486033727644548

/-!
# A192904: Constant term in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192904, the canonical program `A192904.P9627420283949321158` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192904 has offset 0).

The definition of A192904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192904.P5882101289936298141

`ogf((1-3x+x^2+x^3)/(1-3x-x^3-x^4))`
-/

namespace A192904.P5882101289936298141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 1, 1] [1, -3, 0, -1, -1] n

end

end A192904.P5882101289936298141

namespace A192904

/-- `ogf((1-3x+x^2+x^3)/(1-3x-x^3-x^4))` -/
def P5882101289936298141.Spec : Prop :=
  ∀ n, P5882101289936298141.a n = A192904 n

/-- Found by the tactic `generating_function`. -/
theorem P5882101289936298141.correct : P5882101289936298141.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192904, Nat.add_sub_cancel, A192904.P5882101289936298141.a, A192904.P9627420283949321158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192904

/-! ## A192904.P9627420283949321158

`3*a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192904

/-- `3*a(n-1)+a(n-3)+a(n-4)` -/
def P9627420283949321158.Spec : Prop :=
  ∀ n, (P9627420283949321158.a n : ℤ) = A192904 n

theorem P9627420283949321158.correct : P9627420283949321158.Spec := by
  intro n
  simp only [A192904]

end A192904

/-! ## A192904.P8187267609485198999

`A192906(n)+A192909(n)-∑[A192906(n)]`
-/

namespace A192904.P8187267609485198999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 n + (A192909 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192904.P8187267609485198999

namespace A192904

/-- `A192906(n)+A192909(n)-∑[A192906(n)]` -/
def P8187267609485198999.Spec : Prop :=
  ∀ n, P8187267609485198999.a n = A192904 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8187267609485198999.correct : P8187267609485198999.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192904] [A192904.P8187267609485198999.f1, A192904.P8187267609485198999.a, A192904.P9627420283949321158.a] [A192906, A192906.P12940654415230282139.a, A192909, A192909.P17709941719691582096.a]

end A192904

/-! ## A192904.P9272559387352898736

`Δ[∑[A192906(n)]-A192909(n)]`
-/

namespace A192904.P9272559387352898736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A192909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192904.P9272559387352898736

namespace A192904

/-- `Δ[∑[A192906(n)]-A192909(n)]` -/
def P9272559387352898736.Spec : Prop :=
  ∀ n, P9272559387352898736.a n = A192904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9272559387352898736.correct : P9272559387352898736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192904] [A192904.P9272559387352898736.f2, A192904.P9272559387352898736.f1, A192904.P9272559387352898736.a, A192904.P9627420283949321158.a] [A192906, A192906.P12940654415230282139.a, A192909, A192909.P17709941719691582096.a]

end A192904

/-! ## A192904.P245612114247498166

`A192906(n+1)-Δ[A192909(n)]`
-/

namespace A192904.P245612114247498166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 (n + 1) - (f1 (n + 1) - f1 n)

end

end A192904.P245612114247498166

namespace A192904

/-- `A192906(n+1)-Δ[A192909(n)]` -/
def P245612114247498166.Spec : Prop :=
  ∀ n, P245612114247498166.a n = A192904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P245612114247498166.correct : P245612114247498166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192904] [A192904.P245612114247498166.f1, A192904.P245612114247498166.a, A192904.P9627420283949321158.a] [A192906, A192906.P12940654415230282139.a, A192909, A192909.P17709941719691582096.a]

end A192904

/-! ## A192904.P5268728245801179452

`A192906(n+1)+A192906(n)-A192905(n+1)`
-/

namespace A192904.P5268728245801179452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 (n + 1) + (A192906 n - A192905 (n + 1))

end

end A192904.P5268728245801179452

namespace A192904

/-- `A192906(n+1)+A192906(n)-A192905(n+1)` -/
def P5268728245801179452.Spec : Prop :=
  ∀ n, P5268728245801179452.a n = A192904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5268728245801179452.correct : P5268728245801179452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192904] [A192904.P5268728245801179452.a, A192904.P9627420283949321158.a] [A192905, A192905.P16332483063725436395.a, A192906, A192906.P12940654415230282139.a]

end A192904

/-! ## A192904.P6155049539136599364

`Δ[Δ[A192909(n+1)-A192905(n+1)]]`
-/

namespace A192904.P6155049539136599364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192909 (n + 1) - A192905 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192904.P6155049539136599364

namespace A192904

/-- `Δ[Δ[A192909(n+1)-A192905(n+1)]]` -/
def P6155049539136599364.Spec : Prop :=
  ∀ n, P6155049539136599364.a n = A192904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6155049539136599364.correct : P6155049539136599364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192904] [A192904.P6155049539136599364.f2, A192904.P6155049539136599364.f1, A192904.P6155049539136599364.a, A192904.P9627420283949321158.a] [A192905, A192905.P16332483063725436395.a, A192909, A192909.P17709941719691582096.a]

end A192904

/-!
# A192905: Coefficient of x in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192905, the canonical program `A192905.P16332483063725436395` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192905 has offset 0).

The definition of A192905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192905.P7011677194192756794

`ogf((x-x^3)/(1-3x-x^3-x^4))`
-/

namespace A192905.P7011677194192756794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -3, 0, -1, -1] n

end

end A192905.P7011677194192756794

namespace A192905

/-- `ogf((x-x^3)/(1-3x-x^3-x^4))` -/
def P7011677194192756794.Spec : Prop :=
  ∀ n, P7011677194192756794.a n = A192905 n

/-- Found by the tactic `generating_function`. -/
theorem P7011677194192756794.correct : P7011677194192756794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192905, Nat.add_sub_cancel, A192905.P7011677194192756794.a, A192905.P16332483063725436395.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192905

/-! ## A192905.P16332483063725436395

`3*a(n-1)+a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=8`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192905

/-- `3*a(n-1)+a(n-3)+a(n-4)` -/
def P16332483063725436395.Spec : Prop :=
  ∀ n, (P16332483063725436395.a n : ℤ) = A192905 n

theorem P16332483063725436395.correct : P16332483063725436395.Spec := by
  intro n
  simp only [A192905]

end A192905

/-! ## A192905.P6792147467890682434

`Δ[A192907(A289207(n+1))]`
-/

namespace A192905.P6792147467890682434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 (A289207 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192905.P6792147467890682434

namespace A192905

/-- `Δ[A192907(A289207(n+1))]` -/
def P6792147467890682434.Spec : Prop :=
  ∀ n, P6792147467890682434.a n = A192905 n

end A192905

/-! ## A192905.P9450506563588905459

`Δ[A192907(A289207(2*n)/2)]`
-/

namespace A192905.P9450506563588905459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 (SequenceMachineLib.roundAway ((A289207 (2 * n) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192905.P9450506563588905459

namespace A192905

/-- `Δ[A192907(A289207(2*n)/2)]` -/
def P9450506563588905459.Spec : Prop :=
  ∀ n, P9450506563588905459.a n = A192905 n

end A192905

/-! ## A192905.P10666109969948608071

`A192907(n)-A192907(A289207(n+1))`
-/

namespace A192905.P10666109969948608071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 n - A192907 (A289207 (n + 1)).toNat

end

end A192905.P10666109969948608071

namespace A192905

/-- `A192907(n)-A192907(A289207(n+1))` -/
def P10666109969948608071.Spec : Prop :=
  ∀ n, P10666109969948608071.a n = A192905 n

end A192905

/-! ## A192905.P1496452703079944698

`A192907(n)+A192907(n)-A192904(n+1)`
-/

namespace A192905.P1496452703079944698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 n + (A192907 n - A192904 (n + 1))

end

end A192905.P1496452703079944698

namespace A192905

/-- `A192907(n)+A192907(n)-A192904(n+1)` -/
def P1496452703079944698.Spec : Prop :=
  ∀ n, P1496452703079944698.a n = A192905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1496452703079944698.correct : P1496452703079944698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192905] [A192905.P1496452703079944698.a, A192905.P16332483063725436395.a] [A192904, A192904.P9627420283949321158.a, A192907, A192907.P7254948515185080444.a]

end A192905

/-! ## A192905.P2106714143025765629

`Δ[A192904(n+1)-A192907(n)]`
-/

namespace A192905.P2106714143025765629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192904 (n + 1) - A192907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192905.P2106714143025765629

namespace A192905

/-- `Δ[A192904(n+1)-A192907(n)]` -/
def P2106714143025765629.Spec : Prop :=
  ∀ n, P2106714143025765629.a n = A192905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2106714143025765629.correct : P2106714143025765629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192905] [A192905.P2106714143025765629.f1, A192905.P2106714143025765629.a, A192905.P16332483063725436395.a] [A192904, A192904.P9627420283949321158.a, A192907, A192907.P7254948515185080444.a]

end A192905

/-! ## A192905.P4548129631652834606

`A192907(n+1)-Δ[A192910(n)]`
-/

namespace A192905.P4548129631652834606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 (n + 1) - (f1 (n + 1) - f1 n)

end

end A192905.P4548129631652834606

namespace A192905

/-- `A192907(n+1)-Δ[A192910(n)]` -/
def P4548129631652834606.Spec : Prop :=
  ∀ n, P4548129631652834606.a n = A192905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4548129631652834606.correct : P4548129631652834606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192905] [A192905.P4548129631652834606.f1, A192905.P4548129631652834606.a, A192905.P16332483063725436395.a] [A192907, A192907.P7254948515185080444.a, A192910, A192910.P2408440867341000545.a]

end A192905

/-! ## A192905.P7380342512330266594

`A192907(n)-Δ[A192910(n)-A192907(n)]`
-/

namespace A192905.P7380342512330266594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192910 n - A192907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 n - (f1 (n + 1) - f1 n)

end

end A192905.P7380342512330266594

namespace A192905

/-- `A192907(n)-Δ[A192910(n)-A192907(n)]` -/
def P7380342512330266594.Spec : Prop :=
  ∀ n, P7380342512330266594.a n = A192905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7380342512330266594.correct : P7380342512330266594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192905] [A192905.P7380342512330266594.f1, A192905.P7380342512330266594.a, A192905.P16332483063725436395.a] [A192907, A192907.P7254948515185080444.a, A192910, A192910.P2408440867341000545.a]

end A192905

/-! ## A192905.P11967213132264742242

`Δ[Δ[A192910(n)-A192907(n)]]`
-/

namespace A192905.P11967213132264742242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192910 n - A192907 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192905.P11967213132264742242

namespace A192905

/-- `Δ[Δ[A192910(n)-A192907(n)]]` -/
def P11967213132264742242.Spec : Prop :=
  ∀ n, P11967213132264742242.a n = A192905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11967213132264742242.correct : P11967213132264742242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192905] [A192905.P11967213132264742242.f2, A192905.P11967213132264742242.f1, A192905.P11967213132264742242.a, A192905.P16332483063725436395.a] [A192907, A192907.P7254948515185080444.a, A192910, A192910.P2408440867341000545.a]

end A192905

/-! ## A192905.P13700348816512957804

`A208481(n+2)%A208481(n+1)`
-/

namespace A192905.P13700348816512957804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A208481 (n + 2)) (A208481 (n + 1))

end

end A192905.P13700348816512957804

namespace A192905

/-- `A208481(n+2)%A208481(n+1)` -/
def P13700348816512957804.Spec : Prop :=
  ∀ n, P13700348816512957804.a n = A192905 n

end A192905

/-!
# A192906: Constant term in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192906, the canonical program `A192906.P12940654415230282139` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192906 has offset 0).

The definition of A192906 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192906.P17252282970376115318

`ogf((1-2x-x^2)/(1-3x-x^3-x^4))`
-/

namespace A192906.P17252282970376115318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1] [1, -3, 0, -1, -1] n

end

end A192906.P17252282970376115318

namespace A192906

/-- `ogf((1-2x-x^2)/(1-3x-x^3-x^4))` -/
def P17252282970376115318.Spec : Prop :=
  ∀ n, P17252282970376115318.a n = A192906 n

/-- Found by the tactic `generating_function`. -/
theorem P17252282970376115318.correct : P17252282970376115318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192906, Nat.add_sub_cancel, A192906.P17252282970376115318.a, A192906.P12940654415230282139.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192906

/-! ## A192906.P12940654415230282139

`3*a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192906

/-- `3*a(n-1)+a(n-3)+a(n-4)` -/
def P12940654415230282139.Spec : Prop :=
  ∀ n, (P12940654415230282139.a n : ℤ) = A192906 n

theorem P12940654415230282139.correct : P12940654415230282139.Spec := by
  intro n
  simp only [A192906]

end A192906

/-! ## A192906.P16410364058802987601

`∑[A192904(n)]`
-/

namespace A192906.P16410364058802987601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192904 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192906.P16410364058802987601

namespace A192906

/-- `∑[A192904(n)]` -/
def P16410364058802987601.Spec : Prop :=
  ∀ n, P16410364058802987601.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16410364058802987601.correct : P16410364058802987601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P16410364058802987601.f1, A192906.P16410364058802987601.a, A192906.P12940654415230282139.a] [A192904, A192904.P9627420283949321158.a]

end A192906

/-! ## A192906.P10537110282942778248

`A192905(n)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A192906.P10537110282942778248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A192905 n - a (n - 2)

end

end A192906.P10537110282942778248

namespace A192906

/-- `A192905(n)-a(n-2)` -/
def P10537110282942778248.Spec : Prop :=
  ∀ n, P10537110282942778248.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10537110282942778248.correct : P10537110282942778248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P10537110282942778248.a, A192906.P12940654415230282139.a] [A192905, A192905.P16332483063725436395.a]

end A192906

/-! ## A192906.P1636888322107475684

`A208481(n)-A192907(n)`
-/

namespace A192906.P1636888322107475684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208481 n - A192907 n

end

end A192906.P1636888322107475684

namespace A192906

/-- `A208481(n)-A192907(n)` -/
def P1636888322107475684.Spec : Prop :=
  ∀ n, P1636888322107475684.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1636888322107475684.correct : P1636888322107475684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P1636888322107475684.a, A192906.P12940654415230282139.a] [A192907, A192907.P7254948515185080444.a, A208481, A208481.P15168360570091873687.a]

end A192906

/-! ## A192906.P687445158800284839

`Δ[A192909(n)-A192904(n)]`
-/

namespace A192906.P687445158800284839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192909 n - A192904 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192906.P687445158800284839

namespace A192906

/-- `Δ[A192909(n)-A192904(n)]` -/
def P687445158800284839.Spec : Prop :=
  ∀ n, P687445158800284839.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P687445158800284839.correct : P687445158800284839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P687445158800284839.f1, A192906.P687445158800284839.a, A192906.P12940654415230282139.a] [A192904, A192904.P9627420283949321158.a, A192909, A192909.P17709941719691582096.a]

end A192906

/-! ## A192906.P16908789558190434966

`Δ[A192907(n)-A192909(n)]`
-/

namespace A192906.P16908789558190434966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 n - A192909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192906.P16908789558190434966

namespace A192906

/-- `Δ[A192907(n)-A192909(n)]` -/
def P16908789558190434966.Spec : Prop :=
  ∀ n, P16908789558190434966.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16908789558190434966.correct : P16908789558190434966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P16908789558190434966.f1, A192906.P16908789558190434966.a, A192906.P12940654415230282139.a] [A192907, A192907.P7254948515185080444.a, A192909, A192909.P17709941719691582096.a]

end A192906

/-! ## A192906.P16209413992591040420

`A192905(n+1)-Δ[A192909(n)]`
-/

namespace A192906.P16209413992591040420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192905 (n + 1) - (f1 (n + 1) - f1 n)

end

end A192906.P16209413992591040420

namespace A192906

/-- `A192905(n+1)-Δ[A192909(n)]` -/
def P16209413992591040420.Spec : Prop :=
  ∀ n, P16209413992591040420.a n = A192906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16209413992591040420.correct : P16209413992591040420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P16209413992591040420.f1, A192906.P16209413992591040420.a, A192906.P12940654415230282139.a] [A192905, A192905.P16332483063725436395.a, A192909, A192909.P17709941719691582096.a]

end A192906

/-! ## A192906.P4343020049680011531

`Δ[(A192907(n)-A192904(n))/2]`
-/

namespace A192906.P4343020049680011531
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192907 n - A192904 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192906.P4343020049680011531

namespace A192906

/-- `Δ[(A192907(n)-A192904(n))/2]` -/
def P4343020049680011531.Spec : Prop :=
  ∀ n, P4343020049680011531.a n = (A192906 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4343020049680011531.correct : P4343020049680011531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192906] [A192906.P4343020049680011531.f1, A192906.P4343020049680011531.a, A192906.P12940654415230282139.a] [A192904, A192904.P9627420283949321158.a, A192907, A192907.P7254948515185080444.a]

end A192906

/-!
# A192907: Coefficient of x in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192907, the canonical program `A192907.P7254948515185080444` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192907 has offset 0).

The definition of A192907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192907.P7254948515185080444

`3*a(n-1)+a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=12`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192907

/-- `3*a(n-1)+a(n-3)+a(n-4)` -/
def P7254948515185080444.Spec : Prop :=
  ∀ n, (P7254948515185080444.a n : ℤ) = A192907 n

theorem P7254948515185080444.correct : P7254948515185080444.Spec := by
  intro n
  simp only [A192907]

end A192907

/-! ## A192907.P13079539078155492903

`ogf((x+x^2)/(1-3x-x^3-x^4))`
-/

namespace A192907.P13079539078155492903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1] [1, -3, 0, -1, -1] n

end

end A192907.P13079539078155492903

namespace A192907

/-- `ogf((x+x^2)/(1-3x-x^3-x^4))` -/
def P13079539078155492903.Spec : Prop :=
  ∀ n, P13079539078155492903.a n = A192907 n

/-- Found by the tactic `generating_function`. -/
theorem P13079539078155492903.correct : P13079539078155492903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192907, Nat.add_sub_cancel, A192907.P13079539078155492903.a, A192907.P7254948515185080444.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192907

/-! ## A192907.P6050380803751136080

`∑[A192905(n)]`
-/

namespace A192907.P6050380803751136080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192907.P6050380803751136080

namespace A192907

/-- `∑[A192905(n)]` -/
def P6050380803751136080.Spec : Prop :=
  ∀ n, P6050380803751136080.a n = A192907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6050380803751136080.correct : P6050380803751136080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192907] [A192907.P6050380803751136080.f1, A192907.P6050380803751136080.a, A192907.P7254948515185080444.a] [A192905, A192905.P16332483063725436395.a]

end A192907

/-! ## A192907.P9621782792637869265

`A192904(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A192907.P9621782792637869265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A192904 (n + 1) - a (n - 1)

end

end A192907.P9621782792637869265

namespace A192907

/-- `A192904(n+1)-a(n-1)` -/
def P9621782792637869265.Spec : Prop :=
  ∀ n, P9621782792637869265.a n = A192907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9621782792637869265.correct : P9621782792637869265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192907] [A192907.P9621782792637869265.a, A192907.P7254948515185080444.a] [A192904, A192904.P9627420283949321158.a]

end A192907

/-! ## A192907.P3742738141482095232

`∑{#}[floor(n/2), C(n-#, #)*A000045(2*n-3*#)]`
-/

namespace A192907.P3742738141482095232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A000045 (2 * n - 3 * k)

end

end A192907.P3742738141482095232

namespace A192907

/-- `∑{#}[floor(n/2), C(n-#, #)*A000045(2*n-3*#)]` -/
def P3742738141482095232.Spec : Prop :=
  ∀ n, P3742738141482095232.a n = A192907 n

end A192907

/-! ## A192907.P8811353448049060300

`A192905(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A192907.P8811353448049060300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A192905 n + a (A023443 n).toNat

end

end A192907.P8811353448049060300

namespace A192907

/-- `A192905(n)+a(A023443(n))` -/
def P8811353448049060300.Spec : Prop :=
  ∀ n, P8811353448049060300.a n = A192907 n

end A192907

/-! ## A192907.P1871369994236326344

`A208481(n)-A192906(n)`
-/

namespace A192907.P1871369994236326344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208481 n - A192906 n

end

end A192907.P1871369994236326344

namespace A192907

/-- `A208481(n)-A192906(n)` -/
def P1871369994236326344.Spec : Prop :=
  ∀ n, P1871369994236326344.a n = A192907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1871369994236326344.correct : P1871369994236326344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192907] [A192907.P1871369994236326344.a, A192907.P7254948515185080444.a] [A192906, A192906.P12940654415230282139.a, A208481, A208481.P15168360570091873687.a]

end A192907

/-! ## A192907.P2203673897915818383

`Δ[A192910(n)-A192905(n)]`
-/

namespace A192907.P2203673897915818383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192910 n - A192905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192907.P2203673897915818383

namespace A192907

/-- `Δ[A192910(n)-A192905(n)]` -/
def P2203673897915818383.Spec : Prop :=
  ∀ n, P2203673897915818383.a n = A192907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2203673897915818383.correct : P2203673897915818383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192907] [A192907.P2203673897915818383.f1, A192907.P2203673897915818383.a, A192907.P7254948515185080444.a] [A192905, A192905.P16332483063725436395.a, A192910, A192910.P2408440867341000545.a]

end A192907

/-!
# A192908: Constant term in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192908, the canonical program `A192908.P4007311795250061469` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192908 has offset 0).

The definition of A192908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192908.P17029968338364695457

`ogf((1-3x+3x^2-2x^3)/(1-4x+4x^2-x^3))`
-/

namespace A192908.P17029968338364695457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3, -2] [1, -4, 4, -1] n

end

end A192908.P17029968338364695457

namespace A192908

/-- `ogf((1-3x+3x^2-2x^3)/(1-4x+4x^2-x^3))` -/
def P17029968338364695457.Spec : Prop :=
  ∀ n, P17029968338364695457.a n = A192908 n

/-- Found by the tactic `generating_function`. -/
theorem P17029968338364695457.correct : P17029968338364695457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192908, Nat.add_sub_cancel, A192908.P17029968338364695457.a, A192908.P4007311795250061469.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192908

/-! ## A192908.P4007311795250061469

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192908

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P4007311795250061469.Spec : Prop :=
  ∀ n, P4007311795250061469.a n = A192908 n

theorem P4007311795250061469.correct : P4007311795250061469.Spec := by
  intro n
  simp only [A192908]

end A192908

/-! ## A192908.P16171986738993236049

`∑[ogf((1-3x+3x^2-2x^3)/(1-3x+x^2))]`
-/

namespace A192908.P16171986738993236049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3, -2] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192908.P16171986738993236049

namespace A192908

/-- `∑[ogf((1-3x+3x^2-2x^3)/(1-3x+x^2))]` -/
def P16171986738993236049.Spec : Prop :=
  ∀ n, P16171986738993236049.a n = A192908 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16171986738993236049.correct : P16171986738993236049.Spec := by
  sequence_tactic Tactics.keepers_merged [A192908] [A192908.P16171986738993236049.f1, A192908.P16171986738993236049.a, A192908.P4007311795250061469.a] []

end A192908

/-! ## A192908.P8146788685767990806

`3*a(n-1)-(1+a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A192908.P8146788685767990806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  3 * a (n - 1) - (1 + a (n - 2))

end

end A192908.P8146788685767990806

namespace A192908

/-- `3*a(n-1)-(1+a(n-2))` -/
def P8146788685767990806.Spec : Prop :=
  ∀ n, P8146788685767990806.a n = A192908 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8146788685767990806.correct : P8146788685767990806.Spec := by
  sequence_tactic Tactics.keepers_merged [A192908] [A192908.P8146788685767990806.a, A192908.P4007311795250061469.a] []

end A192908

/-! ## A192908.P6111738867828661619

`3*a(n-1)-1-a(n-2)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A192908.P6111738867828661619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  3 * a (n - 1) - 1 - a (n - 2)

end

end A192908.P6111738867828661619

namespace A192908

/-- `3*a(n-1)-1-a(n-2)` -/
def P6111738867828661619.Spec : Prop :=
  ∀ n, P6111738867828661619.a n = A192908 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6111738867828661619.correct : P6111738867828661619.Spec := by
  sequence_tactic Tactics.keepers_merged [A192908] [A192908.P6111738867828661619.a, A192908.P4007311795250061469.a] []

end A192908

/-! ## A192908.P14411990409622699098

`2*Δ[A293064(n)]+1`
-/

namespace A192908.P14411990409622699098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) + 1

end

end A192908.P14411990409622699098

namespace A192908

/-- `2*Δ[A293064(n)]+1` -/
def P14411990409622699098.Spec : Prop :=
  ∀ n, P14411990409622699098.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14411990409622699098.correct : P14411990409622699098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P14411990409622699098.f1, A192908.P14411990409622699098.a, A192908.P4007311795250061469.a] [A293064, A293064.P2457053488063224355.a]

end A192908

/-! ## A192908.P5112951078351029377

`∑[A006355(comp[2*n+3])]`
-/

namespace A192908.P5112951078351029377
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192908.P5112951078351029377

namespace A192908

/-- `∑[A006355(comp[2*n+3])]` -/
def P5112951078351029377.Spec : Prop :=
  ∀ n, P5112951078351029377.a n = A192908 n

end A192908

/-! ## A192908.P7411050352030484114

`A066983(round(acot(n)+n)+n)`
-/

namespace A192908.P7411050352030484114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066983 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) + (n : ℤ)).toNat

end

end A192908.P7411050352030484114

namespace A192908

/-- `A066983(round(acot(n)+n)+n)` -/
def P7411050352030484114.Spec : Prop :=
  ∀ n, P7411050352030484114.a n = A192908 n

end A192908

/-! ## A192908.P5160823526596902319

`A118658(abs(1-2*n))+1`
-/

namespace A192908.P5160823526596902319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 |1 - (2 * n : ℤ)|.toNat + 1

end

end A192908.P5160823526596902319

namespace A192908

/-- `A118658(abs(1-2*n))+1` -/
def P5160823526596902319.Spec : Prop :=
  ∀ n, P5160823526596902319.a n = A192908 n

end A192908

/-! ## A192908.P14129712609422813083

`a(n-1)+A052995(n-1)` with `a(0)=1`
-/

namespace A192908.P14129712609422813083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A052995 (n - 1)

end

end A192908.P14129712609422813083

namespace A192908

/-- `a(n-1)+A052995(n-1)` -/
def P14129712609422813083.Spec : Prop :=
  ∀ n, P14129712609422813083.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14129712609422813083.correct : P14129712609422813083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P14129712609422813083.a, A192908.P4007311795250061469.a] [A052995, A052995.P10505697446290579928.a]

end A192908

/-! ## A192908.P16471406690597557234

`A055819(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A192908.P16471406690597557234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A055819 (n - 1) + a (n - 1)

end

end A192908.P16471406690597557234

namespace A192908

/-- `A055819(n-1)+a(n-1)` -/
def P16471406690597557234.Spec : Prop :=
  ∀ n, P16471406690597557234.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16471406690597557234.correct : P16471406690597557234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P16471406690597557234.a, A192908.P4007311795250061469.a] [A055819, A055819.P12981652433304694164.a]

end A192908

/-! ## A192908.P1201087463658587845

`2*A000045(abs(1-n)+n-1)+1`
-/

namespace A192908.P1201087463658587845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (|1 - (n : ℤ)| + ((n : ℤ) - 1)).toNat + 1

end

end A192908.P1201087463658587845

namespace A192908

/-- `2*A000045(abs(1-n)+n-1)+1` -/
def P1201087463658587845.Spec : Prop :=
  ∀ n, P1201087463658587845.a n = A192908 n

end A192908

/-! ## A192908.P3637108537827585083

`A088305(n)-A293064(n)`
-/

namespace A192908.P3637108537827585083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n - A293064 n

end

end A192908.P3637108537827585083

namespace A192908

/-- `A088305(n)-A293064(n)` -/
def P3637108537827585083.Spec : Prop :=
  ∀ n, P3637108537827585083.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3637108537827585083.correct : P3637108537827585083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P3637108537827585083.a, A192908.P4007311795250061469.a] [A088305, A088305.P15158109030213123408.a, A293064, A293064.P2457053488063224355.a]

end A192908

/-! ## A192908.P3883916875780393637

`A293065(n+1)+A001519(n)-A293065(n)`
-/

namespace A192908.P3883916875780393637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293065 (n + 1) + A001519 n - A293065 n

end

end A192908.P3883916875780393637

namespace A192908

/-- `A293065(n+1)+A001519(n)-A293065(n)` -/
def P3883916875780393637.Spec : Prop :=
  ∀ n, P3883916875780393637.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3883916875780393637.correct : P3883916875780393637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P3883916875780393637.a, A192908.P4007311795250061469.a] [A001519, A001519.P3024448327137573148.a, A293065, A293065.P12601897613863676820.a]

end A192908

/-! ## A192908.P17819147545596939046

`A192872(n+1)+A192872(n)-A052995(n)`
-/

namespace A192908.P17819147545596939046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192872 (n + 1) + A192872 n - A052995 n

end

end A192908.P17819147545596939046

namespace A192908

/-- `A192872(n+1)+A192872(n)-A052995(n)` -/
def P17819147545596939046.Spec : Prop :=
  ∀ n, P17819147545596939046.a n = A192908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17819147545596939046.correct : P17819147545596939046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192908] [A192908.P17819147545596939046.a, A192908.P4007311795250061469.a] [A052995, A052995.P10505697446290579928.a, A192872, A192872.P3830109272780654336.a]

end A192908

/-! ## A192908.P13430560482894498053

`A097136(n)%A005248(n)`
-/

namespace A192908.P13430560482894498053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097136 n) (A005248 n)

end

end A192908.P13430560482894498053

namespace A192908

/-- `A097136(n)%A005248(n)` -/
def P13430560482894498053.Spec : Prop :=
  ∀ n, P13430560482894498053.a n = A192908 n

end A192908

/-!
# A192909: Constant term in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192909, the canonical program `A192909.P17709941719691582096` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192909 has offset 0).

The definition of A192909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192909.P17472906823103784333

`ogf((1-3x+2x^2-x^3-x^4)/(1-4x+3x^2-x^3+x^5))`
-/

namespace A192909.P17472906823103784333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2, -1, -1] [1, -4, 3, -1, 0, 1] n

end

end A192909.P17472906823103784333

namespace A192909

/-- `ogf((1-3x+2x^2-x^3-x^4)/(1-4x+3x^2-x^3+x^5))` -/
def P17472906823103784333.Spec : Prop :=
  ∀ n, P17472906823103784333.a n = A192909 n

/-- Found by the tactic `generating_function`. -/
theorem P17472906823103784333.correct : P17472906823103784333.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192909, Nat.add_sub_cancel, A192909.P17472906823103784333.a, A192909.P17709941719691582096.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192909

/-! ## A192909.P17709941719691582096

`4*a(n-1)-3*a(n-2)+a(n-3)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=9, a(4)=27`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192909

/-- `4*a(n-1)-3*a(n-2)+a(n-3)-a(n-5)` -/
def P17709941719691582096.Spec : Prop :=
  ∀ n, P17709941719691582096.a n = A192909 n

theorem P17709941719691582096.correct : P17709941719691582096.Spec := by
  intro n
  simp only [A192909]

end A192909

/-! ## A192909.P17915270338186487274

`ceil((A192907(n)+A192904(n))/2)`
-/

namespace A192909.P17915270338186487274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A192907 n + A192904 n : ℚ) / 2⌉

end

end A192909.P17915270338186487274

namespace A192909

/-- `ceil((A192907(n)+A192904(n))/2)` -/
def P17915270338186487274.Spec : Prop :=
  ∀ n, P17915270338186487274.a n = A192909 n

end A192909

/-! ## A192909.P9506670560435373076

`A192906(n)+∑[A192905(n)%A192906(n)]`
-/

namespace A192909.P9506670560435373076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A192905 n) (A192906 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192906 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192909.P9506670560435373076

namespace A192909

/-- `A192906(n)+∑[A192905(n)%A192906(n)]` -/
def P9506670560435373076.Spec : Prop :=
  ∀ n, P9506670560435373076.a n = A192909 n

end A192909

/-! ## A192909.P6296348747684119845

`A005206(A192910(n)+1)`
-/

namespace A192909.P6296348747684119845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A192910 n + 1).toNat

end

end A192909.P6296348747684119845

namespace A192909

/-- `A005206(A192910(n)+1)` -/
def P6296348747684119845.Spec : Prop :=
  ∀ n, P6296348747684119845.a n = A192909 n

end A192909

/-!
# A192910: Coefficient of x in the reduction by (x^2 -> x + 1) of the polynomial p(n,x) defined below at Comments.

The programs for A192910, the canonical program `A192910.P2408440867341000545` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192910 has offset 0).

The definition of A192910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192910.P4115369640578647539

`ogf((x+x^4)/(1-4x+3x^2-x^3+x^5))`
-/

namespace A192910.P4115369640578647539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, 1] [1, -4, 3, -1, 0, 1] n

end

end A192910.P4115369640578647539

namespace A192910

/-- `ogf((x+x^4)/(1-4x+3x^2-x^3+x^5))` -/
def P4115369640578647539.Spec : Prop :=
  ∀ n, P4115369640578647539.a n = A192910 n

/-- Found by the tactic `generating_function`. -/
theorem P4115369640578647539.correct : P4115369640578647539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192910, Nat.add_sub_cancel, A192910.P4115369640578647539.a, A192910.P2408440867341000545.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192910

/-! ## A192910.P2408440867341000545

`4*a(n-1)-3*a(n-2)+a(n-3)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=13, a(4)=42`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192910

/-- `4*a(n-1)-3*a(n-2)+a(n-3)-a(n-5)` -/
def P2408440867341000545.Spec : Prop :=
  ∀ n, P2408440867341000545.a n = A192910 n

theorem P2408440867341000545.correct : P2408440867341000545.Spec := by
  intro n
  simp only [A192910]

end A192910

/-! ## A192910.P7733836585277327677

`A192907(n)+∑[A192907(A289207(n))]`
-/

namespace A192910.P7733836585277327677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192910.P7733836585277327677

namespace A192910

/-- `A192907(n)+∑[A192907(A289207(n))]` -/
def P7733836585277327677.Spec : Prop :=
  ∀ n, P7733836585277327677.a n = A192910 n

end A192910

/-! ## A192910.P9273710953316345788

`∑[A192907(n+1)]-Δ[A208481(n)]`
-/

namespace A192910.P9273710953316345788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192907 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208481 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A192910.P9273710953316345788

namespace A192910

/-- `∑[A192907(n+1)]-Δ[A208481(n)]` -/
def P9273710953316345788.Spec : Prop :=
  ∀ n, P9273710953316345788.a n = A192910 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9273710953316345788.correct : P9273710953316345788.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192910] [A192910.P9273710953316345788.f1, A192910.P9273710953316345788.f2, A192910.P9273710953316345788.a, A192910.P2408440867341000545.a] [A192907, A192907.P7254948515185080444.a, A208481, A208481.P15168360570091873687.a]

end A192910

/-! ## A192910.P8884112411102772801

`A275857(n)-A001057(A192909(n))`
-/

namespace A192910.P8884112411102772801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275857 n - A001057 (A192909 n).toNat

end

end A192910.P8884112411102772801

namespace A192910

/-- `A275857(n)-A001057(A192909(n))` -/
def P8884112411102772801.Spec : Prop :=
  ∀ n, P8884112411102772801.a n = A192910 n

end A192910

/-!
# A192911: Constant term in the reduction by (x^3 -> x + 1) of the polynomial F(n+1)*x^n, where F(n)=A000045 (Fibonacci sequence).

The programs for A192911, the canonical program `A192911.P336165358140138268` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192911 has offset 0).

The definition of A192911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192911.P336165358140138268

`ogf((1-x-4x^2-2x^3)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192911

/-- `ogf((1-x-4x^2-2x^3)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))` -/
def P336165358140138268.Spec : Prop :=
  ∀ n, P336165358140138268.a n = A192911 n

theorem P336165358140138268.correct : P336165358140138268.Spec := by
  intro n
  simp only [A192911]

end A192911

/-! ## A192911.P3795806156725299792

`(A081172(n)-A001590(n))*A000045(n+1)`
-/

namespace A192911.P3795806156725299792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081172 n - A001590 n) * A000045 (n + 1)

end

end A192911.P3795806156725299792

namespace A192911

/-- `(A081172(n)-A001590(n))*A000045(n+1)` -/
def P3795806156725299792.Spec : Prop :=
  ∀ n, P3795806156725299792.a n = A192911 n

end A192911

/-! ## A192911.P15402028643550415501

`(A141036(n)-A000213(n))*A000045(n+1)`
-/

namespace A192911.P15402028643550415501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A141036 n - A000213 n) * A000045 (n + 1)

end

end A192911.P15402028643550415501

namespace A192911

/-- `(A141036(n)-A000213(n))*A000045(n+1)` -/
def P15402028643550415501.Spec : Prop :=
  ∀ n, P15402028643550415501.a n = A192911 n

end A192911

/-! ## A192911.P11801128781015798168

`(A000213(n)-A000073(n+1))*A000045(n+1)`
-/

namespace A192911.P11801128781015798168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000213 n - A000073 (n + 1)) * A000045 (n + 1)

end

end A192911.P11801128781015798168

namespace A192911

/-- `(A000213(n)-A000073(n+1))*A000045(n+1)` -/
def P11801128781015798168.Spec : Prop :=
  ∀ n, P11801128781015798168.a n = A192911 n

end A192911

/-! ## A192911.P3056110076897055480

`(A001590(n+1)-A000073(n))*A000045(n+1)`
-/

namespace A192911.P3056110076897055480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001590 (n + 1) - A000073 n) * A000045 (n + 1)

end

end A192911.P3056110076897055480

namespace A192911

/-- `(A001590(n+1)-A000073(n))*A000045(n+1)` -/
def P3056110076897055480.Spec : Prop :=
  ∀ n, P3056110076897055480.a n = A192911 n

end A192911

/-! ## A192911.P2150438076434233282

`(A020992(n+1)-A000213(n+1))*A000045(n+1)`
-/

namespace A192911.P2150438076434233282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020992 (n + 1) - A000213 (n + 1)) * A000045 (n + 1)

end

end A192911.P2150438076434233282

namespace A192911

/-- `(A020992(n+1)-A000213(n+1))*A000045(n+1)` -/
def P2150438076434233282.Spec : Prop :=
  ∀ n, P2150438076434233282.a n = A192911 n

end A192911

/-!
# A192912: Coefficient of x in the reduction by (x^3 -> x + 1) of the polynomial F(n+1)*x^n, where F(n)=A000045 (Fibonacci sequence).

The programs for A192912, the canonical program `A192912.P5383921280508598954` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192912 has offset 0).

The definition of A192912 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192912.P5383921280508598954

`ogf((x-x^2-x^3+2x^4)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192912

/-- `ogf((x-x^2-x^3+2x^4)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))` -/
def P5383921280508598954.Spec : Prop :=
  ∀ n, P5383921280508598954.a n = A192912 n

theorem P5383921280508598954.correct : P5383921280508598954.Spec := by
  intro n
  simp only [A192912]

end A192912

/-! ## A192912.P17201404206372758090

`∑[A212804(n)]*A001590(n)`
-/

namespace A192912.P17201404206372758090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A001590 n

end

end A192912.P17201404206372758090

namespace A192912

/-- `∑[A212804(n)]*A001590(n)` -/
def P17201404206372758090.Spec : Prop :=
  ∀ n, P17201404206372758090.a n = A192912 n

end A192912

/-! ## A192912.P5930320970347211971

`A000045(1+n)*A001590(n)`
-/

namespace A192912.P5930320970347211971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (1 + n) * A001590 n

end

end A192912.P5930320970347211971

namespace A192912

/-- `A000045(1+n)*A001590(n)` -/
def P5930320970347211971.Spec : Prop :=
  ∀ n, P5930320970347211971.a n = A192912 n

end A192912

/-! ## A192912.P2757486610802689087

`A001590(n)*A212804(n+2)`
-/

namespace A192912.P2757486610802689087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n * A212804 (n + 2)

end

end A192912.P2757486610802689087

namespace A192912

/-- `A001590(n)*A212804(n+2)` -/
def P2757486610802689087.Spec : Prop :=
  ∀ n, P2757486610802689087.a n = A192912 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2757486610802689087.correct : P2757486610802689087.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192912] [A192912.P2757486610802689087.a, A192912.P5383921280508598954.a] [A001590, A001590.P10373931554695472874.a, A212804, A212804.P11720252403142705008.a]

end A192912

/-! ## A192912.P1045443685798719900

`A001590(n)*A327035(3*n)`
-/

namespace A192912.P1045443685798719900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n * A327035 (3 * n)

end

end A192912.P1045443685798719900

namespace A192912

/-- `A001590(n)*A327035(3*n)` -/
def P1045443685798719900.Spec : Prop :=
  ∀ n, P1045443685798719900.a n = A192912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1045443685798719900.correct : P1045443685798719900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192912] [A192912.P1045443685798719900.a, A192912.P5383921280508598954.a] [A001590, A001590.P10373931554695472874.a, A327035, A327035.P16069004739960620247.a]

end A192912

/-! ## A192912.P11447960057995005558

`∑[A212804(n)]*Δ[A000073(n)]`
-/

namespace A192912.P11447960057995005558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A192912.P11447960057995005558

namespace A192912

/-- `∑[A212804(n)]*Δ[A000073(n)]` -/
def P11447960057995005558.Spec : Prop :=
  ∀ n, P11447960057995005558.a n = A192912 n

end A192912

/-! ## A192912.P13026727138094587875

`A000045(n+1)*Δ[A000073(n)]`
-/

namespace A192912.P13026727138094587875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (f1 (n + 1) - f1 n)

end

end A192912.P13026727138094587875

namespace A192912

/-- `A000045(n+1)*Δ[A000073(n)]` -/
def P13026727138094587875.Spec : Prop :=
  ∀ n, P13026727138094587875.a n = A192912 n

end A192912

/-! ## A192912.P12277918594737744743

`A212804(n+2)*Δ[A000073(n)]`
-/

namespace A192912.P12277918594737744743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) * (f1 (n + 1) - f1 n)

end

end A192912.P12277918594737744743

namespace A192912

/-- `A212804(n+2)*Δ[A000073(n)]` -/
def P12277918594737744743.Spec : Prop :=
  ∀ n, P12277918594737744743.a n = A192912 n

end A192912

/-! ## A192912.P11973685234844602131

`(A000071(n+1)+1)*A001590(n)`
-/

namespace A192912.P11973685234844602131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 1) + 1) * A001590 n

end

end A192912.P11973685234844602131

namespace A192912

/-- `(A000071(n+1)+1)*A001590(n)` -/
def P11973685234844602131.Spec : Prop :=
  ∀ n, P11973685234844602131.a n = A192912 n

end A192912

/-! ## A192912.P5046186195742846720

`A001590(n)*A053602(2*(n+1))`
-/

namespace A192912.P5046186195742846720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n * A053602 (2 * (n + 1))

end

end A192912.P5046186195742846720

namespace A192912

/-- `A001590(n)*A053602(2*(n+1))` -/
def P5046186195742846720.Spec : Prop :=
  ∀ n, P5046186195742846720.a n = A192912 n

end A192912

/-! ## A192912.P6592395204452703983

`A001590(n)*A123231(2*n+1)`
-/

namespace A192912.P6592395204452703983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n * A123231 (2 * n + 1)

end

end A192912.P6592395204452703983

namespace A192912

/-- `A001590(n)*A123231(2*n+1)` -/
def P6592395204452703983.Spec : Prop :=
  ∀ n, P6592395204452703983.a n = A192912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6592395204452703983.correct : P6592395204452703983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192912] [A192912.P6592395204452703983.a, A192912.P5383921280508598954.a] [A001590, A001590.P10373931554695472874.a, A123231, A123231.P9037956020649098209.a]

end A192912

/-! ## A192912.P17127328541259100927

`A001590(n)*A272912(2*n+1)`
-/

namespace A192912.P17127328541259100927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n * A272912 (2 * n + 1)

end

end A192912.P17127328541259100927

namespace A192912

/-- `A001590(n)*A272912(2*n+1)` -/
def P17127328541259100927.Spec : Prop :=
  ∀ n, P17127328541259100927.a n = A192912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17127328541259100927.correct : P17127328541259100927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192912] [A192912.P17127328541259100927.a, A192912.P5383921280508598954.a] [A001590, A001590.P10373931554695472874.a, A272912, A272912.P10942650761914702579.a]

end A192912

/-! ## A192912.P17920210692202006923

`(A000071(n+1)+1)*Δ[A000073(n)]`
-/

namespace A192912.P17920210692202006923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 1) + 1) * (f1 (n + 1) - f1 n)

end

end A192912.P17920210692202006923

namespace A192912

/-- `(A000071(n+1)+1)*Δ[A000073(n)]` -/
def P17920210692202006923.Spec : Prop :=
  ∀ n, P17920210692202006923.a n = A192912 n

end A192912

/-! ## A192912.P3698252323028052403

`(A275778(n)-A000213(n))*A000045(n+1)`
-/

namespace A192912.P3698252323028052403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A275778 n - A000213 n) * A000045 (n + 1)

end

end A192912.P3698252323028052403

namespace A192912

/-- `(A275778(n)-A000213(n))*A000045(n+1)` -/
def P3698252323028052403.Spec : Prop :=
  ∀ n, P3698252323028052403.a n = A192912 n

end A192912

/-! ## A192912.P4258384858974505060

`(A000073(n+1)-A000073(n))*A000045(n+1)`
-/

namespace A192912.P4258384858974505060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000073 (n + 1) - A000073 n) * A000045 (n + 1)

end

end A192912.P4258384858974505060

namespace A192912

/-- `(A000073(n+1)-A000073(n))*A000045(n+1)` -/
def P4258384858974505060.Spec : Prop :=
  ∀ n, P4258384858974505060.a n = A192912 n

end A192912

/-! ## A192912.P17818728963254901296

`(A338192(n+1)-A000073(n+1))*A001590(n)`
-/

namespace A192912.P17818728963254901296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A338192 (n + 1) - A000073 (n + 1)) * A001590 n

end

end A192912.P17818728963254901296

namespace A192912

/-- `(A338192(n+1)-A000073(n+1))*A001590(n)` -/
def P17818728963254901296.Spec : Prop :=
  ∀ n, P17818728963254901296.a n = A192912 n

end A192912

/-! ## A192912.P6558053880835307476

`(A100683(n+1)-A020992(n+1))*A000045(n+1)`
-/

namespace A192912.P6558053880835307476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A100683 (n + 1) - A020992 (n + 1)) * A000045 (n + 1)

end

end A192912.P6558053880835307476

namespace A192912

/-- `(A100683(n+1)-A020992(n+1))*A000045(n+1)` -/
def P6558053880835307476.Spec : Prop :=
  ∀ n, P6558053880835307476.a n = A192912 n

end A192912

/-!
# A192913: Coefficient of x^2 in the reduction by (x^3 -> x + 1) of the polynomial F(n+1)*x^n, where F(n)=A000045 (Fibonacci sequence).

The programs for A192913, the canonical program `A192913.P7527572360683224615` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192913 has offset 0).

The definition of A192913 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192913.P7527572360683224615

`ogf((2x^2+x^3-x^4)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192913

/-- `ogf((2x^2+x^3-x^4)/(1-x-4x^2-5x^3-2x^4+x^5-x^6))` -/
def P7527572360683224615.Spec : Prop :=
  ∀ n, P7527572360683224615.a n = A192913 n

theorem P7527572360683224615.correct : P7527572360683224615.Spec := by
  intro n
  simp only [A192913]

end A192913

/-! ## A192913.P11867082609947746002

`A000073(n)*∑[A212804(n)]`
-/

namespace A192913.P11867082609947746002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192913.P11867082609947746002

namespace A192913

/-- `A000073(n)*∑[A212804(n)]` -/
def P11867082609947746002.Spec : Prop :=
  ∀ n, P11867082609947746002.a n = A192913 n

end A192913

/-! ## A192913.P624377410006801110

`record[A053602(n)]*A000073(n)`
-/

namespace A192913.P624377410006801110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000073 n

end

end A192913.P624377410006801110

namespace A192913

/-- `record[A053602(n)]*A000073(n)` -/
def P624377410006801110.Spec : Prop :=
  ∀ n, P624377410006801110.a n = A192913 n

end A192913

/-! ## A192913.P12278660372429281975

`A000045(1+n)*A000073(n)`
-/

namespace A192913.P12278660372429281975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (1 + n) * A000073 n

end

end A192913.P12278660372429281975

namespace A192913

/-- `A000045(1+n)*A000073(n)` -/
def P12278660372429281975.Spec : Prop :=
  ∀ n, P12278660372429281975.a n = A192913 n

end A192913

/-! ## A192913.P12846872622604478968

`A000073(n)*A212804(n+2)`
-/

namespace A192913.P12846872622604478968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n * A212804 (n + 2)

end

end A192913.P12846872622604478968

namespace A192913

/-- `A000073(n)*A212804(n+2)` -/
def P12846872622604478968.Spec : Prop :=
  ∀ n, P12846872622604478968.a n = A192913 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12846872622604478968.correct : P12846872622604478968.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192913] [A192913.P12846872622604478968.a, A192913.P7527572360683224615.a] [A000073, A000073.P7141908421961241923.a, A212804, A212804.P11720252403142705008.a]

end A192913

/-! ## A192913.P3059187114965027138

`A000073(n)*A324969(n+2)`
-/

namespace A192913.P3059187114965027138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n * A324969 (n + 2)

end

end A192913.P3059187114965027138

namespace A192913

/-- `A000073(n)*A324969(n+2)` -/
def P3059187114965027138.Spec : Prop :=
  ∀ n, P3059187114965027138.a n = A192913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3059187114965027138.correct : P3059187114965027138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192913] [A192913.P3059187114965027138.a, A192913.P7527572360683224615.a] [A000073, A000073.P7141908421961241923.a, A324969, A324969.P8796886275033153302.a]

end A192913

/-! ## A192913.P4968537346193084544

`sqrt(Δ[A001654(n)])*A000073(n)`
-/

namespace A192913.P4968537346193084544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (n + 1) - f1 n : ℝ) * (A000073 n : ℝ)

end

end A192913.P4968537346193084544

namespace A192913

/-- `sqrt(Δ[A001654(n)])*A000073(n)` -/
def P4968537346193084544.Spec : Prop :=
  ∀ n, P4968537346193084544.a n = (A192913 n : ℝ)

end A192913

/-! ## A192913.P14844091910677903414

`abs(A236191(n+1))*A000073(n)`
-/

namespace A192913.P14844091910677903414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 (n + 1)| * A000073 n

end

end A192913.P14844091910677903414

namespace A192913

/-- `abs(A236191(n+1))*A000073(n)` -/
def P14844091910677903414.Spec : Prop :=
  ∀ n, P14844091910677903414.a n = A192913 n

end A192913

/-! ## A192913.P3418723062469713057

`sqrt(A007598(n+1))*A000073(n)`
-/

namespace A192913.P3418723062469713057
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007598 (n + 1) : ℝ) * (A000073 n : ℝ)

end

end A192913.P3418723062469713057

namespace A192913

/-- `sqrt(A007598(n+1))*A000073(n)` -/
def P3418723062469713057.Spec : Prop :=
  ∀ n, P3418723062469713057.a n = (A192913 n : ℝ)

end A192913

/-! ## A192913.P16923181922859142318

`A000045(n+1)*Δ[A192804(n)]`
-/

namespace A192913.P16923181922859142318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (f1 (n + 1) - f1 n)

end

end A192913.P16923181922859142318

namespace A192913

/-- `A000045(n+1)*Δ[A192804(n)]` -/
def P16923181922859142318.Spec : Prop :=
  ∀ n, P16923181922859142318.a n = A192913 n

end A192913

/-! ## A192913.P14764041592029193899

`Δ[A000071(n+2)]*A000073(n)`
-/

namespace A192913.P14764041592029193899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000073 n

end

end A192913.P14764041592029193899

namespace A192913

/-- `Δ[A000071(n+2)]*A000073(n)` -/
def P14764041592029193899.Spec : Prop :=
  ∀ n, P14764041592029193899.a n = A192913 n

end A192913

/-! ## A192913.P13045345415553310511

`A000073(n)/2*record[A006355(n)]`
-/

namespace A192913.P13045345415553310511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000073 n : ℚ) / 2 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A192913.P13045345415553310511

namespace A192913

/-- `A000073(n)/2*record[A006355(n)]` -/
def P13045345415553310511.Spec : Prop :=
  ∀ n, P13045345415553310511.a n = (A192913 n : ℚ)

end A192913

/-! ## A192913.P1031748709197698197

`(A000071(n+1)+1)*A000073(n)`
-/

namespace A192913.P1031748709197698197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 1) + 1) * A000073 n

end

end A192913.P1031748709197698197

namespace A192913

/-- `(A000071(n+1)+1)*A000073(n)` -/
def P1031748709197698197.Spec : Prop :=
  ∀ n, P1031748709197698197.a n = A192913 n

end A192913

/-! ## A192913.P7804908977538777712

`A000073(n)*A123231(2*n+1)`
-/

namespace A192913.P7804908977538777712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n * A123231 (2 * n + 1)

end

end A192913.P7804908977538777712

namespace A192913

/-- `A000073(n)*A123231(2*n+1)` -/
def P7804908977538777712.Spec : Prop :=
  ∀ n, P7804908977538777712.a n = A192913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7804908977538777712.correct : P7804908977538777712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192913] [A192913.P7804908977538777712.a, A192913.P7527572360683224615.a] [A000073, A000073.P7141908421961241923.a, A123231, A123231.P9037956020649098209.a]

end A192913

/-! ## A192913.P17884078222471793281

`A128588(n+1)/2*A000073(n)`
-/

namespace A192913.P17884078222471793281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128588 (n + 1) : ℚ) / 2 * (A000073 n : ℚ)

end

end A192913.P17884078222471793281

namespace A192913

/-- `A128588(n+1)/2*A000073(n)` -/
def P17884078222471793281.Spec : Prop :=
  ∀ n, P17884078222471793281.a n = (A192913 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17884078222471793281.correct : P17884078222471793281.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192913] [A192913.P17884078222471793281.a, A192913.P7527572360683224615.a] [A000073, A000073.P7141908421961241923.a, A128588, A128588.P3651552534347073619.a]

end A192913

/-! ## A192913.P705980888979636581

`A000045(n+1)*Δ[A000213(n)/2]`
-/

namespace A192913.P705980888979636581
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000213 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) * (f1 (n + 1) - f1 n)

end

end A192913.P705980888979636581

namespace A192913

/-- `A000045(n+1)*Δ[A000213(n)/2]` -/
def P705980888979636581.Spec : Prop :=
  ∀ n, P705980888979636581.a n = (A192913 n : ℚ)

end A192913

/-! ## A192913.P12772493520138024275

`(A074662(n)-A056594(n))*A000073(n)`
-/

namespace A192913.P12772493520138024275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A074662 n - A056594 n) * A000073 n

end

end A192913.P12772493520138024275

namespace A192913

/-- `(A074662(n)-A056594(n))*A000073(n)` -/
def P12772493520138024275.Spec : Prop :=
  ∀ n, P12772493520138024275.a n = A192913 n

end A192913

/-! ## A192913.P9535584218789685503

`(A000213(n)-A081172(n))*A000045(n+1)`
-/

namespace A192913.P9535584218789685503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000213 n - A081172 n) * A000045 (n + 1)

end

end A192913.P9535584218789685503

namespace A192913

/-- `(A000213(n)-A081172(n))*A000045(n+1)` -/
def P9535584218789685503.Spec : Prop :=
  ∀ n, P9535584218789685503.a n = A192913 n

end A192913

/-! ## A192913.P4977198181566709759

`(A338192(n)-A000045(n))*A000045(n+1)`
-/

namespace A192913.P4977198181566709759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A338192 n - A000045 n) * A000045 (n + 1)

end

end A192913.P4977198181566709759

namespace A192913

/-- `(A338192(n)-A000045(n))*A000045(n+1)` -/
def P4977198181566709759.Spec : Prop :=
  ∀ n, P4977198181566709759.a n = A192913 n

end A192913

/-!
# A192914: Constant term in the reduction by (x^2 -> x + 1) of the polynomial C(n)*x^n, where C=A000285.

The programs for A192914, the canonical program `A192914.P7675048250764723682` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192914 has offset 0).

The definition of A192914 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192914.P9647887688796607356

`ogf((1-2x+3x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192914.P9647887688796607356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -2, -2, 1] n

end

end A192914.P9647887688796607356

namespace A192914

/-- `ogf((1-2x+3x^2)/(1-2x-2x^2+x^3))` -/
def P9647887688796607356.Spec : Prop :=
  ∀ n, P9647887688796607356.a n = A192914 n

/-- Found by the tactic `generating_function`. -/
theorem P9647887688796607356.correct : P9647887688796607356.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192914, Nat.add_sub_cancel, A192914.P9647887688796607356.a, A192914.P7675048250764723682.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192914

/-! ## A192914.P7675048250764723682

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192914

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P7675048250764723682.Spec : Prop :=
  ∀ n, P7675048250764723682.a n = A192914 n

theorem P7675048250764723682.correct : P7675048250764723682.Spec := by
  intro n
  simp only [A192914]

end A192914

/-! ## A192914.P11812935545255700829

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=1, a(1)=0, a(2)=5`
-/

namespace A192914.P11812935545255700829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 5] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192914.P11812935545255700829

namespace A192914

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P11812935545255700829.Spec : Prop :=
  ∀ n, P11812935545255700829.a n = A192914 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11812935545255700829.correct : P11812935545255700829.Spec := by
  intro n
  simp only [A192914, Nat.add_sub_cancel, A192914.P11812935545255700829.a, A192914.P7675048250764723682.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192914

/-! ## A192914.P10208508332027830483

`Δ[A192921(n)]`
-/

namespace A192914.P10208508332027830483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192921 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192914.P10208508332027830483

namespace A192914

/-- `Δ[A192921(n)]` -/
def P10208508332027830483.Spec : Prop :=
  ∀ n, P10208508332027830483.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10208508332027830483.correct : P10208508332027830483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P10208508332027830483.f1, A192914.P10208508332027830483.a, A192914.P7675048250764723682.a] [A192921, A192921.P15778030975407703346.a]

end A192914

/-! ## A192914.P17875678943657238035

`A192879(n)+(-1)^n`
-/

namespace A192914.P17875678943657238035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192879 n + (-1) ^ n

end

end A192914.P17875678943657238035

namespace A192914

/-- `A192879(n)+(-1)^n` -/
def P17875678943657238035.Spec : Prop :=
  ∀ n, P17875678943657238035.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17875678943657238035.correct : P17875678943657238035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P17875678943657238035.a, A192914.P7675048250764723682.a] [A192879, A192879.P12433509315677372158.a]

end A192914

/-! ## A192914.P8702145761208398534

`A054486(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A192914.P8702145761208398534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054486 (n - 1) - a (n - 1)

end

end A192914.P8702145761208398534

namespace A192914

/-- `A054486(n-1)-a(n-1)` -/
def P8702145761208398534.Spec : Prop :=
  ∀ n, P8702145761208398534.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8702145761208398534.correct : P8702145761208398534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P8702145761208398534.a, A192914.P7675048250764723682.a] [A054486, A054486.P3700426217166027429.a]

end A192914

/-! ## A192914.P2004573075710420611

`A014742(n)-A175395(n)`
-/

namespace A192914.P2004573075710420611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014742 n - A175395 n

end

end A192914.P2004573075710420611

namespace A192914

/-- `A014742(n)-A175395(n)` -/
def P2004573075710420611.Spec : Prop :=
  ∀ n, P2004573075710420611.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2004573075710420611.correct : P2004573075710420611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P2004573075710420611.a, A192914.P7675048250764723682.a] [A014742, A014742.P2145781323708842398.a, A175395, A175395.P1994188799197197583.a, A000045, A000045.P11838749114346432762.a]

end A192914

/-! ## A192914.P9443633243441321704

`A000285(n)*A212804(n)`
-/

namespace A192914.P9443633243441321704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n * A212804 n

end

end A192914.P9443633243441321704

namespace A192914

/-- `A000285(n)*A212804(n)` -/
def P9443633243441321704.Spec : Prop :=
  ∀ n, P9443633243441321704.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9443633243441321704.correct : P9443633243441321704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P9443633243441321704.a, A192914.P7675048250764723682.a] [A000285, A000285.P4375140302630972773.a, A212804, A212804.P11720252403142705008.a]

end A192914

/-! ## A192914.P5040769320696779418

`Δ[A000045(n)]*A000285(n)`
-/

namespace A192914.P5040769320696779418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000285 n

end

end A192914.P5040769320696779418

namespace A192914

/-- `Δ[A000045(n)]*A000285(n)` -/
def P5040769320696779418.Spec : Prop :=
  ∀ n, P5040769320696779418.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5040769320696779418.correct : P5040769320696779418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P5040769320696779418.f1, A192914.P5040769320696779418.a, A192914.P7675048250764723682.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a]

end A192914

/-! ## A192914.P653429427294064499

`Δ[A001611(n)]*A000285(n)`
-/

namespace A192914.P653429427294064499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000285 n

end

end A192914.P653429427294064499

namespace A192914

/-- `Δ[A001611(n)]*A000285(n)` -/
def P653429427294064499.Spec : Prop :=
  ∀ n, P653429427294064499.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P653429427294064499.correct : P653429427294064499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P653429427294064499.f1, A192914.P653429427294064499.a, A192914.P7675048250764723682.a] [A000285, A000285.P4375140302630972773.a, A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A192914

/-! ## A192914.P3432469795626911332

`Δ[A157726(n)]*A000285(n)`
-/

namespace A192914.P3432469795626911332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000285 n

end

end A192914.P3432469795626911332

namespace A192914

/-- `Δ[A157726(n)]*A000285(n)` -/
def P3432469795626911332.Spec : Prop :=
  ∀ n, P3432469795626911332.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3432469795626911332.correct : P3432469795626911332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P3432469795626911332.f1, A192914.P3432469795626911332.a, A192914.P7675048250764723682.a] [A000285, A000285.P4375140302630972773.a, A157726, A157726.P7037374530455403318.a, A000045, A000045.P11838749114346432762.a]

end A192914

/-! ## A192914.P2854506659020409553

`A192872(n)+A059840(n+1)`
-/

namespace A192914.P2854506659020409553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192872 n + A059840 (n + 1)

end

end A192914.P2854506659020409553

namespace A192914

/-- `A192872(n)+A059840(n+1)` -/
def P2854506659020409553.Spec : Prop :=
  ∀ n, P2854506659020409553.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2854506659020409553.correct : P2854506659020409553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P2854506659020409553.a, A192914.P7675048250764723682.a] [A059840, A059840.P6850656294531445308.a, A192872, A192872.P3830109272780654336.a]

end A192914

/-! ## A192914.P17326397528302214418

`A260259(n+1)-A001519(n)`
-/

namespace A192914.P17326397528302214418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260259 (n + 1) - A001519 n

end

end A192914.P17326397528302214418

namespace A192914

/-- `A260259(n+1)-A001519(n)` -/
def P17326397528302214418.Spec : Prop :=
  ∀ n, P17326397528302214418.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17326397528302214418.correct : P17326397528302214418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P17326397528302214418.a, A192914.P7675048250764723682.a] [A001519, A001519.P3024448327137573148.a, A260259, A260259.P6252358067135330401.a, A000045, A000045.P11838749114346432762.a]

end A192914

/-! ## A192914.P7837020980554656557

`A192921(n+1)-A192921(n)`
-/

namespace A192914.P7837020980554656557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192921 (n + 1) - A192921 n

end

end A192914.P7837020980554656557

namespace A192914

/-- `A192921(n+1)-A192921(n)` -/
def P7837020980554656557.Spec : Prop :=
  ∀ n, P7837020980554656557.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7837020980554656557.correct : P7837020980554656557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P7837020980554656557.a, A192914.P7675048250764723682.a] [A192921, A192921.P15778030975407703346.a]

end A192914

/-! ## A192914.P3520555004256618920

`(A022308(n)+1)*A212804(n)`
-/

namespace A192914.P3520555004256618920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022308 n + 1) * A212804 n

end

end A192914.P3520555004256618920

namespace A192914

/-- `(A022308(n)+1)*A212804(n)` -/
def P3520555004256618920.Spec : Prop :=
  ∀ n, P3520555004256618920.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3520555004256618920.correct : P3520555004256618920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P3520555004256618920.a, A192914.P7675048250764723682.a] [A022308, A022308.P3901341239502445022.a, A212804, A212804.P11720252403142705008.a]

end A192914

/-! ## A192914.P13346361933485204983

`A104449(n+1)*A212804(n)`
-/

namespace A192914.P13346361933485204983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 (n + 1) * A212804 n

end

end A192914.P13346361933485204983

namespace A192914

/-- `A104449(n+1)*A212804(n)` -/
def P13346361933485204983.Spec : Prop :=
  ∀ n, P13346361933485204983.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13346361933485204983.correct : P13346361933485204983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P13346361933485204983.a, A192914.P7675048250764723682.a] [A104449, A104449.P3916126840219185072.a, A212804, A212804.P11720252403142705008.a]

end A192914

/-! ## A192914.P2636249664083055802

`A212804(n)/2*A294157(n)`
-/

namespace A192914.P2636249664083055802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212804 n : ℚ) / 2 * (A294157 n : ℚ)

end

end A192914.P2636249664083055802

namespace A192914

/-- `A212804(n)/2*A294157(n)` -/
def P2636249664083055802.Spec : Prop :=
  ∀ n, P2636249664083055802.a n = (A192914 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2636249664083055802.correct : P2636249664083055802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P2636249664083055802.a, A192914.P7675048250764723682.a] [A212804, A212804.P11720252403142705008.a, A294157, A294157.P6468335115368043153.a]

end A192914

/-! ## A192914.P9324194008316395087

`A014742(n)-2*A000045(n)²`
-/

namespace A192914.P9324194008316395087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014742 n - 2 * A000045 n ^ 2

end

end A192914.P9324194008316395087

namespace A192914

/-- `A014742(n)-2*A000045(n)²` -/
def P9324194008316395087.Spec : Prop :=
  ∀ n, P9324194008316395087.a n = A192914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9324194008316395087.correct : P9324194008316395087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192914] [A192914.P9324194008316395087.a, A192914.P7675048250764723682.a] [A000045, A000045.P11838749114346432762.a, A014742, A014742.P2145781323708842398.a]

end A192914

/-! ## A192914.P12421120278894909042

`A295678(2*n)-A000045(n)²`
-/

namespace A192914.P12421120278894909042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295678 (2 * n) - A000045 n ^ 2

end

end A192914.P12421120278894909042

namespace A192914

/-- `A295678(2*n)-A000045(n)²` -/
def P12421120278894909042.Spec : Prop :=
  ∀ n, P12421120278894909042.a n = A192914 n

end A192914

/-!
# A192915: Triangle read by rows: T(n,k) = Sum_{j=0..3} binomial(n+3, k+j), 0 <= k <= n.

The programs for A192915, the canonical program `A192915.P2301657282967391573` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192915 has offset 0).

The definition of A192915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192915.P2301657282967391573

`C(row(n)+4, col(n)+1)+C(row(n)+4, col(n)+3)`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192915

/-- `C(row(n)+4, col(n)+1)+C(row(n)+4, col(n)+3)` -/
def P2301657282967391573.Spec : Prop :=
  ∀ n, (P2301657282967391573.a n : ℤ) = A192915 n

theorem P2301657282967391573.correct : P2301657282967391573.Spec := by
  intro n
  simp only [A192915]

end A192915

/-! ## A192915.P10668235161976645605

`A194119(n)+C(row(n)+4, col(n)+2)`
-/

namespace A192915.P10668235161976645605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194119 n + (Nat.choose (SequenceMachineLib.triRow n + 4) (SequenceMachineLib.triCol n + 2) : ℤ)

end

end A192915.P10668235161976645605

namespace A192915

/-- `A194119(n)+C(row(n)+4, col(n)+2)` -/
def P10668235161976645605.Spec : Prop :=
  ∀ n, P10668235161976645605.a n = A192915 n

end A192915

/-! ## A192915.P4883164644234692802

`A051601(lt[A003056(n), A014473(n)])`
-/

namespace A192915.P4883164644234692802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051601 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A192915.P4883164644234692802

namespace A192915

/-- `A051601(lt[A003056(n), A014473(n)])` -/
def P4883164644234692802.Spec : Prop :=
  ∀ n, P4883164644234692802.a n = A192915 n

end A192915

/-! ## A192915.P16716241877050145145

`A194119(n)+A144394(n+4)`
-/

namespace A192915.P16716241877050145145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194119 n + A144394 (n + 4)

end

end A192915.P16716241877050145145

namespace A192915

/-- `A194119(n)+A144394(n+4)` -/
def P16716241877050145145.Spec : Prop :=
  ∀ n, P16716241877050145145.a n = A192915 n

end A192915

/-! ## A192915.P3308397525945771470

`A051601(eq[8, abs(A156609(n))])`
-/

namespace A192915.P3308397525945771470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A156609 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051601 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A192915.P3308397525945771470

namespace A192915

/-- `A051601(eq[8, abs(A156609(n))])` -/
def P3308397525945771470.Spec : Prop :=
  ∀ n, P3308397525945771470.a n = A192915 n

end A192915

/-! ## A192915.P864322258096635511

`A051601(eq[0, A172090(n)])`
-/

namespace A192915.P864322258096635511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051601 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A192915.P864322258096635511

namespace A192915

/-- `A051601(eq[0, A172090(n)])` -/
def P864322258096635511.Spec : Prop :=
  ∀ n, P864322258096635511.a n = A192915 n

end A192915

/-! ## A192915.P6793796169418703605

`filter[A401870(n), A066247(#)]`
-/

namespace A192915.P6793796169418703605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A192915.P6793796169418703605

namespace A192915

/-- `filter[A401870(n), A066247(#)]` -/
def P6793796169418703605.Spec : Prop :=
  ∀ n, P6793796169418703605.a n = A192915 n

end A192915

/-! ## A192915.P1808292684123809631

`filter[A401870(n), A267704(#)]`
-/

namespace A192915.P1808292684123809631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267704 (f1 j).toNat = 1) n)

end

end A192915.P1808292684123809631

namespace A192915

/-- `filter[A401870(n), A267704(#)]` -/
def P1808292684123809631.Spec : Prop :=
  ∀ n, P1808292684123809631.a n = A192915 n

end A192915

/-! ## A192915.P13768269113626338351

`filter[A401870(n), A267800(#)]`
-/

namespace A192915.P13768269113626338351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267800 (f1 j).toNat = 1) n)

end

end A192915.P13768269113626338351

namespace A192915

/-- `filter[A401870(n), A267800(#)]` -/
def P13768269113626338351.Spec : Prop :=
  ∀ n, P13768269113626338351.a n = A192915 n

end A192915

/-! ## A192915.P17402858292476506719

`filter[A401870(n), A267814(#)]`
-/

namespace A192915.P17402858292476506719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267814 (f1 j).toNat = 1) n)

end

end A192915.P17402858292476506719

namespace A192915

/-- `filter[A401870(n), A267814(#)]` -/
def P17402858292476506719.Spec : Prop :=
  ∀ n, P17402858292476506719.a n = A192915 n

end A192915

/-!
# A192916: Constant term in the reduction by (x^2 -> x+1) of the polynomial C(n)*x^n, where C=A022095.

The programs for A192916, the canonical program `A192916.P588688956545358147` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192916 has offset 0).

The definition of A192916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192916.P10675694580533756999

`ogf((1-2x+4x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192916.P10675694580533756999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4] [1, -2, -2, 1] n

end

end A192916.P10675694580533756999

namespace A192916

/-- `ogf((1-2x+4x^2)/(1-2x-2x^2+x^3))` -/
def P10675694580533756999.Spec : Prop :=
  ∀ n, P10675694580533756999.a n = A192916 n

/-- Found by the tactic `generating_function`. -/
theorem P10675694580533756999.correct : P10675694580533756999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192916, Nat.add_sub_cancel, A192916.P10675694580533756999.a, A192916.P588688956545358147.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192916

/-! ## A192916.P588688956545358147

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=6`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192916

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P588688956545358147.Spec : Prop :=
  ∀ n, P588688956545358147.a n = A192916 n

theorem P588688956545358147.correct : P588688956545358147.Spec := by
  intro n
  simp only [A192916]

end A192916

/-! ## A192916.P1194336014932285212

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=1, a(1)=0, a(2)=6`
-/

namespace A192916.P1194336014932285212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 6] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192916.P1194336014932285212

namespace A192916

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P1194336014932285212.Spec : Prop :=
  ∀ n, P1194336014932285212.a n = A192916 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1194336014932285212.correct : P1194336014932285212.Spec := by
  intro n
  simp only [A192916, Nat.add_sub_cancel, A192916.P1194336014932285212.a, A192916.P588688956545358147.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192916

/-! ## A192916.P14830055019629253416

`A054492(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A192916.P14830055019629253416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054492 (n - 1) - a (n - 1)

end

end A192916.P14830055019629253416

namespace A192916

/-- `A054492(n-1)-a(n-1)` -/
def P14830055019629253416.Spec : Prop :=
  ∀ n, P14830055019629253416.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14830055019629253416.correct : P14830055019629253416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P14830055019629253416.a, A192916.P588688956545358147.a] [A054492, A054492.P1600116613554382852.a]

end A192916

/-! ## A192916.P36093150599279915

`A014742(n)-A128534(n)`
-/

namespace A192916.P36093150599279915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014742 n - A128534 n

end

end A192916.P36093150599279915

namespace A192916

/-- `A014742(n)-A128534(n)` -/
def P36093150599279915.Spec : Prop :=
  ∀ n, P36093150599279915.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P36093150599279915.correct : P36093150599279915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P36093150599279915.a, A192916.P588688956545358147.a] [A014742, A014742.P2145781323708842398.a, A128534, A128534.P16204297167918983794.a]

end A192916

/-! ## A192916.P5885552232803982386

`A022095(n)*A212804(n)`
-/

namespace A192916.P5885552232803982386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n * A212804 n

end

end A192916.P5885552232803982386

namespace A192916

/-- `A022095(n)*A212804(n)` -/
def P5885552232803982386.Spec : Prop :=
  ∀ n, P5885552232803982386.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5885552232803982386.correct : P5885552232803982386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P5885552232803982386.a, A192916.P588688956545358147.a] [A022095, A022095.P17672997871501638119.a, A212804, A212804.P11720252403142705008.a]

end A192916

/-! ## A192916.P8495466931188596026

`Δ[A000045(n)]*A022095(n)`
-/

namespace A192916.P8495466931188596026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022095 n

end

end A192916.P8495466931188596026

namespace A192916

/-- `Δ[A000045(n)]*A022095(n)` -/
def P8495466931188596026.Spec : Prop :=
  ∀ n, P8495466931188596026.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8495466931188596026.correct : P8495466931188596026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P8495466931188596026.f1, A192916.P8495466931188596026.a, A192916.P588688956545358147.a] [A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a]

end A192916

/-! ## A192916.P216904847707548732

`Δ[A001611(n)]*A022095(n)`
-/

namespace A192916.P216904847707548732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022095 n

end

end A192916.P216904847707548732

namespace A192916

/-- `Δ[A001611(n)]*A022095(n)` -/
def P216904847707548732.Spec : Prop :=
  ∀ n, P216904847707548732.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P216904847707548732.correct : P216904847707548732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P216904847707548732.f1, A192916.P216904847707548732.a, A192916.P588688956545358147.a] [A001611, A001611.P16593652898942925329.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A192916

/-! ## A192916.P1944956371897738712

`Δ[A182415(n)]*A212804(n)`
-/

namespace A192916.P1944956371897738712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A212804 n

end

end A192916.P1944956371897738712

namespace A192916

/-- `Δ[A182415(n)]*A212804(n)` -/
def P1944956371897738712.Spec : Prop :=
  ∀ n, P1944956371897738712.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1944956371897738712.correct : P1944956371897738712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P1944956371897738712.f1, A192916.P1944956371897738712.a, A192916.P588688956545358147.a] [A182415, A182415.P17969464901256259987.a, A212804, A212804.P11720252403142705008.a]

end A192916

/-! ## A192916.P10918447346848321576

`A128535(n)+A007598(n+1)`
-/

namespace A192916.P10918447346848321576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128535 n + A007598 (n + 1)

end

end A192916.P10918447346848321576

namespace A192916

/-- `A128535(n)+A007598(n+1)` -/
def P10918447346848321576.Spec : Prop :=
  ∀ n, P10918447346848321576.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10918447346848321576.correct : P10918447346848321576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P10918447346848321576.a, A192916.P588688956545358147.a] [A007598, A007598.P12226372241189459830.a, A128535, A128535.P16286000846977753610.a, A000045, A000045.P11838749114346432762.a]

end A192916

/-! ## A192916.P17340817914556695499

`(A022309(n)+1)*A212804(n)`
-/

namespace A192916.P17340817914556695499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022309 n + 1) * A212804 n

end

end A192916.P17340817914556695499

namespace A192916

/-- `(A022309(n)+1)*A212804(n)` -/
def P17340817914556695499.Spec : Prop :=
  ∀ n, P17340817914556695499.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17340817914556695499.correct : P17340817914556695499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P17340817914556695499.a, A192916.P588688956545358147.a] [A022309, A022309.P16069793036239963023.a, A212804, A212804.P11720252403142705008.a]

end A192916

/-! ## A192916.P11542721981693020692

`A128535(n)+A006498(2*n)`
-/

namespace A192916.P11542721981693020692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128535 n + A006498 (2 * n)

end

end A192916.P11542721981693020692

namespace A192916

/-- `A128535(n)+A006498(2*n)` -/
def P11542721981693020692.Spec : Prop :=
  ∀ n, P11542721981693020692.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11542721981693020692.correct : P11542721981693020692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P11542721981693020692.a, A192916.P588688956545358147.a] [A006498, A006498.P9116683713513709684.a, A128535, A128535.P16286000846977753610.a]

end A192916

/-! ## A192916.P8455976085747902123

`A022367(n)/2*A212804(n)`
-/

namespace A192916.P8455976085747902123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022367 n : ℚ) / 2 * (A212804 n : ℚ)

end

end A192916.P8455976085747902123

namespace A192916

/-- `A022367(n)/2*A212804(n)` -/
def P8455976085747902123.Spec : Prop :=
  ∀ n, P8455976085747902123.a n = (A192916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8455976085747902123.correct : P8455976085747902123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P8455976085747902123.a, A192916.P588688956545358147.a] [A022367, A022367.P15141266762109396165.a, A212804, A212804.P11720252403142705008.a, A022095, A022095.P17672997871501638119.a]

end A192916

/-! ## A192916.P13749449758351081288

`Δ[A000045(n)]*Δ[A171237(n)]`
-/

namespace A192916.P13749449758351081288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A192916.P13749449758351081288

namespace A192916

/-- `Δ[A000045(n)]*Δ[A171237(n)]` -/
def P13749449758351081288.Spec : Prop :=
  ∀ n, P13749449758351081288.a n = A192916 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13749449758351081288.correct : P13749449758351081288.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192916] [A192916.P13749449758351081288.f1, A192916.P13749449758351081288.f2, A192916.P13749449758351081288.a, A192916.P588688956545358147.a] [A000045, A000045.P11838749114346432762.a, A171237, A171237.P626281817406296960.a]

end A192916

/-! ## A192916.P6447435723679986462

`Δ[A000045(n)]*Δ[A182415(n)]`
-/

namespace A192916.P6447435723679986462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A192916.P6447435723679986462

namespace A192916

/-- `Δ[A000045(n)]*Δ[A182415(n)]` -/
def P6447435723679986462.Spec : Prop :=
  ∀ n, P6447435723679986462.a n = A192916 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6447435723679986462.correct : P6447435723679986462.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192916] [A192916.P6447435723679986462.f1, A192916.P6447435723679986462.f2, A192916.P6447435723679986462.a, A192916.P588688956545358147.a] [A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192916

/-! ## A192916.P7588856601061811400

`A128535(n)+A000045(n+1)²`
-/

namespace A192916.P7588856601061811400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128535 n + A000045 (n + 1) ^ 2

end

end A192916.P7588856601061811400

namespace A192916

/-- `A128535(n)+A000045(n+1)²` -/
def P7588856601061811400.Spec : Prop :=
  ∀ n, P7588856601061811400.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7588856601061811400.correct : P7588856601061811400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P7588856601061811400.a, A192916.P588688956545358147.a] [A000045, A000045.P11838749114346432762.a, A128535, A128535.P16286000846977753610.a]

end A192916

/-! ## A192916.P673186109311317875

`A295686(2*n+1)-A000045(n)²`
-/

namespace A192916.P673186109311317875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295686 (2 * n + 1) - A000045 n ^ 2

end

end A192916.P673186109311317875

namespace A192916

/-- `A295686(2*n+1)-A000045(n)²` -/
def P673186109311317875.Spec : Prop :=
  ∀ n, P673186109311317875.a n = A192916 n

end A192916

/-! ## A192916.P9008969471953964993

`A295671(2*n+1)+A000045(2*n)`
-/

namespace A192916.P9008969471953964993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295671 (2 * n + 1) + A000045 (2 * n)

end

end A192916.P9008969471953964993

namespace A192916

/-- `A295671(2*n+1)+A000045(2*n)` -/
def P9008969471953964993.Spec : Prop :=
  ∀ n, P9008969471953964993.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9008969471953964993.correct : P9008969471953964993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P9008969471953964993.a, A192916.P588688956545358147.a] [A000045, A000045.P11838749114346432762.a, A295671, A295671.P5336275724757938247.a]

end A192916

/-! ## A192916.P11111006722242375183

`A295691(2*n+1)-A126116(2*n)`
-/

namespace A192916.P11111006722242375183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295691 (2 * n + 1) - A126116 (2 * n)

end

end A192916.P11111006722242375183

namespace A192916

/-- `A295691(2*n+1)-A126116(2*n)` -/
def P11111006722242375183.Spec : Prop :=
  ∀ n, P11111006722242375183.a n = A192916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11111006722242375183.correct : P11111006722242375183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192916] [A192916.P11111006722242375183.a, A192916.P588688956545358147.a] [A126116, A126116.P16397020324868769401.a, A295691, A295691.P5693066324386341107.a]

end A192916

/-!
# A192917: Coefficient of x in the reduction by (x^2 -> x+1) of the polynomial C(n)*x^n, where C=A022095.

The programs for A192917, the canonical program `A192917.P10175225447109802282` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192917 has offset 0).

The definition of A192917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192917.P13384344741295575096

`ogf((5x-4x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192917.P13384344741295575096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -4] [1, -2, -2, 1] n

end

end A192917.P13384344741295575096

namespace A192917

/-- `ogf((5x-4x^2)/(1-2x-2x^2+x^3))` -/
def P13384344741295575096.Spec : Prop :=
  ∀ n, P13384344741295575096.a n = A192917 n

/-- Found by the tactic `generating_function`. -/
theorem P13384344741295575096.correct : P13384344741295575096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192917, Nat.add_sub_cancel, A192917.P13384344741295575096.a, A192917.P10175225447109802282.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192917

/-! ## A192917.P10175225447109802282

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=0, a(1)=5, a(2)=6`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192917

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P10175225447109802282.Spec : Prop :=
  ∀ n, P10175225447109802282.a n = A192917 n

theorem P10175225447109802282.correct : P10175225447109802282.Spec := by
  intro n
  simp only [A192917]

end A192917

/-! ## A192917.P4120247170937497111

`A000045(2*n+1)+2*A000045(n)²-(-1)^n`
-/

namespace A192917.P4120247170937497111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 1) + 2 * A000045 n ^ 2 - (-1) ^ n

end

end A192917.P4120247170937497111

namespace A192917

/-- `A000045(2*n+1)+2*A000045(n)²-(-1)^n` -/
def P4120247170937497111.Spec : Prop :=
  ∀ n, P4120247170937497111.a n = A192917 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4120247170937497111.correct : P4120247170937497111.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192917] [A192917.P4120247170937497111.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a]

end A192917

/-! ## A192917.P16922074724738733545

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=0, a(1)=5, a(2)=6`
-/

namespace A192917.P16922074724738733545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 6] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192917.P16922074724738733545

namespace A192917

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P16922074724738733545.Spec : Prop :=
  ∀ n, P16922074724738733545.a n = A192917 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16922074724738733545.correct : P16922074724738733545.Spec := by
  intro n
  simp only [A192917, Nat.add_sub_cancel, A192917.P16922074724738733545.a, A192917.P10175225447109802282.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192917

/-! ## A192917.P4184878291502331889

`∑[A266699(n)]-4`
-/

namespace A192917.P4184878291502331889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 4

end

end A192917.P4184878291502331889

namespace A192917

/-- `∑[A266699(n)]-4` -/
def P4184878291502331889.Spec : Prop :=
  ∀ n, P4184878291502331889.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4184878291502331889.correct : P4184878291502331889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P4184878291502331889.f1, A192917.P4184878291502331889.a, A192917.P10175225447109802282.a] [A266699, A266699.P16299817660967360788.a]

end A192917

/-! ## A192917.P16315110331408678940

`A175395(n)+A081714(n)`
-/

namespace A192917.P16315110331408678940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175395 n + A081714 n

end

end A192917.P16315110331408678940

namespace A192917

/-- `A175395(n)+A081714(n)` -/
def P16315110331408678940.Spec : Prop :=
  ∀ n, P16315110331408678940.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16315110331408678940.correct : P16315110331408678940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P16315110331408678940.a, A192917.P10175225447109802282.a] [A081714, A081714.P7362606135924003935.a, A175395, A175395.P1994188799197197583.a, A000045, A000045.P11838749114346432762.a, A122367, A122367.P7867433205098725434.a]

end A192917

/-! ## A192917.P2949576679656872319

`A000045(n)*A022095(n)`
-/

namespace A192917.P2949576679656872319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A022095 n

end

end A192917.P2949576679656872319

namespace A192917

/-- `A000045(n)*A022095(n)` -/
def P2949576679656872319.Spec : Prop :=
  ∀ n, P2949576679656872319.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2949576679656872319.correct : P2949576679656872319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P2949576679656872319.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a]

end A192917

/-! ## A192917.P13270546020449809204

`A000045(n)*Δ[A171237(n)]`
-/

namespace A192917.P13270546020449809204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * (f1 (n + 1) - f1 n)

end

end A192917.P13270546020449809204

namespace A192917

/-- `A000045(n)*Δ[A171237(n)]` -/
def P13270546020449809204.Spec : Prop :=
  ∀ n, P13270546020449809204.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13270546020449809204.correct : P13270546020449809204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P13270546020449809204.f1, A192917.P13270546020449809204.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A171237, A171237.P626281817406296960.a]

end A192917

/-! ## A192917.P11944383340361542067

`A000045(n)*Δ[A182415(n)]`
-/

namespace A192917.P11944383340361542067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * (f1 (n + 1) - f1 n)

end

end A192917.P11944383340361542067

namespace A192917

/-- `A000045(n)*Δ[A182415(n)]` -/
def P11944383340361542067.Spec : Prop :=
  ∀ n, P11944383340361542067.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11944383340361542067.correct : P11944383340361542067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P11944383340361542067.f1, A192917.P11944383340361542067.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192917

/-! ## A192917.P15311941232540412928

`A226205(n+2)+A128534(n)`
-/

namespace A192917.P15311941232540412928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226205 (n + 2) + A128534 n

end

end A192917.P15311941232540412928

namespace A192917

/-- `A226205(n+2)+A128534(n)` -/
def P15311941232540412928.Spec : Prop :=
  ∀ n, P15311941232540412928.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15311941232540412928.correct : P15311941232540412928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P15311941232540412928.a, A192917.P10175225447109802282.a] [A128534, A128534.P16204297167918983794.a, A226205, A226205.P5545349201664832376.a, A000045, A000045.P11838749114346432762.a]

end A192917

/-! ## A192917.P10186467652205987280

`(A022309(n)+1)*A000045(n)`
-/

namespace A192917.P10186467652205987280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022309 n + 1) * A000045 n

end

end A192917.P10186467652205987280

namespace A192917

/-- `(A022309(n)+1)*A000045(n)` -/
def P10186467652205987280.Spec : Prop :=
  ∀ n, P10186467652205987280.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10186467652205987280.correct : P10186467652205987280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P10186467652205987280.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A022309, A022309.P16069793036239963023.a]

end A192917

/-! ## A192917.P17925616847035460233

`A022095(n)*A212804(n+1)`
-/

namespace A192917.P17925616847035460233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n * A212804 (n + 1)

end

end A192917.P17925616847035460233

namespace A192917

/-- `A022095(n)*A212804(n+1)` -/
def P17925616847035460233.Spec : Prop :=
  ∀ n, P17925616847035460233.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17925616847035460233.correct : P17925616847035460233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P17925616847035460233.a, A192917.P10175225447109802282.a] [A022095, A022095.P17672997871501638119.a, A212804, A212804.P11720252403142705008.a]

end A192917

/-! ## A192917.P11041366466416421686

`A128534(n)-A121646(n+2)`
-/

namespace A192917.P11041366466416421686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128534 n - A121646 (n + 2)

end

end A192917.P11041366466416421686

namespace A192917

/-- `A128534(n)-A121646(n+2)` -/
def P11041366466416421686.Spec : Prop :=
  ∀ n, P11041366466416421686.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11041366466416421686.correct : P11041366466416421686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P11041366466416421686.a, A192917.P10175225447109802282.a] [A121646, A121646.P11148844596988784088.a, A128534, A128534.P16204297167918983794.a, A000045, A000045.P11838749114346432762.a]

end A192917

/-! ## A192917.P186540210527279321

`(A001611(n)-1)*A022095(n)`
-/

namespace A192917.P186540210527279321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 n - 1) * A022095 n

end

end A192917.P186540210527279321

namespace A192917

/-- `(A001611(n)-1)*A022095(n)` -/
def P186540210527279321.Spec : Prop :=
  ∀ n, P186540210527279321.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P186540210527279321.correct : P186540210527279321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P186540210527279321.a, A192917.P10175225447109802282.a] [A001611, A001611.P16593652898942925329.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A192917

/-! ## A192917.P3269049091830507721

`A081714(n)+2*A007598(n)`
-/

namespace A192917.P3269049091830507721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081714 n + 2 * A007598 n

end

end A192917.P3269049091830507721

namespace A192917

/-- `A081714(n)+2*A007598(n)` -/
def P3269049091830507721.Spec : Prop :=
  ∀ n, P3269049091830507721.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3269049091830507721.correct : P3269049091830507721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P3269049091830507721.a, A192917.P10175225447109802282.a] [A007598, A007598.P12226372241189459830.a, A081714, A081714.P7362606135924003935.a, A000045, A000045.P11838749114346432762.a, A122367, A122367.P7867433205098725434.a]

end A192917

/-! ## A192917.P5907349230299247179

`A001654(n)+2*A175395(n)`
-/

namespace A192917.P5907349230299247179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + 2 * A175395 n

end

end A192917.P5907349230299247179

namespace A192917

/-- `A001654(n)+2*A175395(n)` -/
def P5907349230299247179.Spec : Prop :=
  ∀ n, P5907349230299247179.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5907349230299247179.correct : P5907349230299247179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P5907349230299247179.a, A192917.P10175225447109802282.a] [A001654, A001654.P2587154079132953885.a, A175395, A175395.P1994188799197197583.a, A000045, A000045.P11838749114346432762.a]

end A192917

/-! ## A192917.P13208332265579360191

`A000045(n)/2*A022367(n)`
-/

namespace A192917.P13208332265579360191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) / 2 * (A022367 n : ℚ)

end

end A192917.P13208332265579360191

namespace A192917

/-- `A000045(n)/2*A022367(n)` -/
def P13208332265579360191.Spec : Prop :=
  ∀ n, P13208332265579360191.a n = (A192917 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13208332265579360191.correct : P13208332265579360191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P13208332265579360191.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A192917

/-! ## A192917.P11191104899425146613

`A001654(n)+Δ[A001595(n)]²`
-/

namespace A192917.P11191104899425146613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + (f1 (n + 1) - f1 n) ^ 2

end

end A192917.P11191104899425146613

namespace A192917

/-- `A001654(n)+Δ[A001595(n)]²` -/
def P11191104899425146613.Spec : Prop :=
  ∀ n, P11191104899425146613.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11191104899425146613.correct : P11191104899425146613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P11191104899425146613.f1, A192917.P11191104899425146613.a, A192917.P10175225447109802282.a] [A001595, A001595.P7415644279485961533.a, A001654, A001654.P2587154079132953885.a]

end A192917

/-! ## A192917.P12134867219333130999

`A192878(n+1)+A000045(n)²`
-/

namespace A192917.P12134867219333130999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192878 (n + 1) + A000045 n ^ 2

end

end A192917.P12134867219333130999

namespace A192917

/-- `A192878(n+1)+A000045(n)²` -/
def P12134867219333130999.Spec : Prop :=
  ∀ n, P12134867219333130999.a n = A192917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12134867219333130999.correct : P12134867219333130999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192917] [A192917.P12134867219333130999.a, A192917.P10175225447109802282.a] [A000045, A000045.P11838749114346432762.a, A192878, A192878.P15318273520193299525.a]

end A192917

/-!
# A192918: Decimal expansion of the real root of r^3 + r^2 + r - 1.

The programs for A192918, there is no canonical definition to state claims against.
-/

/-! ## A192918.P14703536544041785

`A256099(n+1)`
-/

namespace A192918.P14703536544041785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256099 (n + 1 + 1)

end

end A192918.P14703536544041785

/-!
# A192919: Constant term in the reduction by (x^2 -> x+1) of the polynomial F(n+4)*x^n, where F=A000045 (Fibonacci sequence).

The programs for A192919, the canonical program `A192919.P6244895272220573237` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192919 has offset 0).

The definition of A192919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192919.P13668934420047101435

`ogf((3-6x+2x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192919.P13668934420047101435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, 2] [1, -2, -2, 1] n

end

end A192919.P13668934420047101435

namespace A192919

/-- `ogf((3-6x+2x^2)/(1-2x-2x^2+x^3))` -/
def P13668934420047101435.Spec : Prop :=
  ∀ n, P13668934420047101435.a n = A192919 n

/-- Found by the tactic `generating_function`. -/
theorem P13668934420047101435.correct : P13668934420047101435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192919, Nat.add_sub_cancel, A192919.P13668934420047101435.a, A192919.P6244895272220573237.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192919

/-! ## A192919.P6244895272220573237

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=3, a(1)=0, a(2)=8`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192919

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P6244895272220573237.Spec : Prop :=
  ∀ n, P6244895272220573237.a n = A192919 n

theorem P6244895272220573237.correct : P6244895272220573237.Spec := by
  intro n
  simp only [A192919]

end A192919

/-! ## A192919.P4741495394176931330

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=3, a(1)=0, a(2)=8`
-/

namespace A192919.P4741495394176931330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 0, 8] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192919.P4741495394176931330

namespace A192919

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P4741495394176931330.Spec : Prop :=
  ∀ n, P4741495394176931330.a n = A192919 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4741495394176931330.correct : P4741495394176931330.Spec := by
  intro n
  simp only [A192919, Nat.add_sub_cancel, A192919.P4741495394176931330.a, A192919.P6244895272220573237.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192919

/-! ## A192919.P3998555762570606677

`round(ϕ*A192883(n))`
-/

namespace A192919.P3998555762570606677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (A192883 n : ℝ))

end

end A192919.P3998555762570606677

namespace A192919

/-- `round(ϕ*A192883(n))` -/
def P3998555762570606677.Spec : Prop :=
  ∀ n, P3998555762570606677.a n = A192919 n

end A192919

/-! ## A192919.P11586662420936770038

`∑[A122367(n)]-a(n-1)` with `a(0)=3`
-/

namespace A192919.P11586662420936770038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A192919.P11586662420936770038

namespace A192919

/-- `∑[A122367(n)]-a(n-1)` -/
def P11586662420936770038.Spec : Prop :=
  ∀ n, P11586662420936770038.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11586662420936770038.correct : P11586662420936770038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P11586662420936770038.f1, A192919.P11586662420936770038.a, A192919.P6244895272220573237.a] [A122367, A122367.P7867433205098725434.a]

end A192919

/-! ## A192919.P17285280154287574839

`A001906(1+n)-a(n-1)` with `a(0)=3`
-/

namespace A192919.P17285280154287574839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A001906 (1 + n) - a (n - 1)

end

end A192919.P17285280154287574839

namespace A192919

/-- `A001906(1+n)-a(n-1)` -/
def P17285280154287574839.Spec : Prop :=
  ∀ n, P17285280154287574839.a n = A192919 n

end A192919

/-! ## A192919.P12776781486633943382

`A088305(n+1)-a(n-1)` with `a(0)=3`
-/

namespace A192919.P12776781486633943382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A088305 (n + 1) - a (n - 1)

end

end A192919.P12776781486633943382

namespace A192919

/-- `A088305(n+1)-a(n-1)` -/
def P12776781486633943382.Spec : Prop :=
  ∀ n, P12776781486633943382.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12776781486633943382.correct : P12776781486633943382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P12776781486633943382.a, A192919.P6244895272220573237.a] [A088305, A088305.P15158109030213123408.a]

end A192919

/-! ## A192919.P11728026875693218850

`A052952(2*n)-a(n-1)` with `a(0)=3`
-/

namespace A192919.P11728026875693218850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A052952 (2 * n) - a (n - 1)

end

end A192919.P11728026875693218850

namespace A192919

/-- `A052952(2*n)-a(n-1)` -/
def P11728026875693218850.Spec : Prop :=
  ∀ n, P11728026875693218850.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11728026875693218850.correct : P11728026875693218850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P11728026875693218850.a, A192919.P6244895272220573237.a] [A052952, A052952.P14817173793348127008.a]

end A192919

/-! ## A192919.P18425034678035321141

`A071679(2*n)-a(n-1)` with `a(0)=3`
-/

namespace A192919.P18425034678035321141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A071679 (2 * n) - a (n - 1)

end

end A192919.P18425034678035321141

namespace A192919

/-- `A071679(2*n)-a(n-1)` -/
def P18425034678035321141.Spec : Prop :=
  ∀ n, P18425034678035321141.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18425034678035321141.correct : P18425034678035321141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P18425034678035321141.a, A192919.P6244895272220573237.a] [A071679, A071679.P9681515211929280395.a]

end A192919

/-! ## A192919.P17853128759331322961

`A109794(2*n)-a(n-1)` with `a(0)=3`
-/

namespace A192919.P17853128759331322961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A109794 (2 * n) - a (n - 1)

end

end A192919.P17853128759331322961

namespace A192919

/-- `A109794(2*n)-a(n-1)` -/
def P17853128759331322961.Spec : Prop :=
  ∀ n, P17853128759331322961.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17853128759331322961.correct : P17853128759331322961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P17853128759331322961.a, A192919.P6244895272220573237.a] [A109794, A109794.P17973997916341309881.a]

end A192919

/-! ## A192919.P16050061515473445197

`∑[A000045(Δ[n²])]-a(n-1)` with `a(0)=3`
-/

namespace A192919.P16050061515473445197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A192919.P16050061515473445197

namespace A192919

/-- `∑[A000045(Δ[n²])]-a(n-1)` -/
def P16050061515473445197.Spec : Prop :=
  ∀ n, P16050061515473445197.a n = A192919 n

end A192919

/-! ## A192919.P701020448600566808

`A000045(2*(n+1))-a(n-1)` with `a(0)=3`
-/

namespace A192919.P701020448600566808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A000045 (2 * (n + 1)) - a (n - 1)

end

end A192919.P701020448600566808

namespace A192919

/-- `A000045(2*(n+1))-a(n-1)` -/
def P701020448600566808.Spec : Prop :=
  ∀ n, P701020448600566808.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P701020448600566808.correct : P701020448600566808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P701020448600566808.a, A192919.P6244895272220573237.a] [A000045, A000045.P11838749114346432762.a]

end A192919

/-! ## A192919.P5012006811996001926

`abs(A000045(Δ[(n-1)²]+3)-a(n-1))` with `a(0)=3`
-/

namespace A192919.P5012006811996001926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  |A000045 (f1 (n + 1) - f1 n + 3).toNat - a (n - 1)|

end

end A192919.P5012006811996001926

namespace A192919

/-- `abs(A000045(Δ[(n-1)²]+3)-a(n-1))` -/
def P5012006811996001926.Spec : Prop :=
  ∀ n, P5012006811996001926.a n = A192919 n

end A192919

/-! ## A192919.P15333699486297142750

`A020701(n)*A212804(n)`
-/

namespace A192919.P15333699486297142750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n * A212804 n

end

end A192919.P15333699486297142750

namespace A192919

/-- `A020701(n)*A212804(n)` -/
def P15333699486297142750.Spec : Prop :=
  ∀ n, P15333699486297142750.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15333699486297142750.correct : P15333699486297142750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P15333699486297142750.a, A192919.P6244895272220573237.a] [A020701, A020701.P3023773977330208485.a, A212804, A212804.P11720252403142705008.a]

end A192919

/-! ## A192919.P13154803541888586696

`Δ[A000045(n)]*A020701(n)`
-/

namespace A192919.P13154803541888586696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A020701 n

end

end A192919.P13154803541888586696

namespace A192919

/-- `Δ[A000045(n)]*A020701(n)` -/
def P13154803541888586696.Spec : Prop :=
  ∀ n, P13154803541888586696.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13154803541888586696.correct : P13154803541888586696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P13154803541888586696.f1, A192919.P13154803541888586696.a, A192919.P6244895272220573237.a] [A000045, A000045.P11838749114346432762.a, A020701, A020701.P3023773977330208485.a]

end A192919

/-! ## A192919.P13805018738969185489

`A260259(n+1)+A033999(n)`
-/

namespace A192919.P13805018738969185489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260259 (n + 1) + A033999 n

end

end A192919.P13805018738969185489

namespace A192919

/-- `A260259(n+1)+A033999(n)` -/
def P13805018738969185489.Spec : Prop :=
  ∀ n, P13805018738969185489.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13805018738969185489.correct : P13805018738969185489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P13805018738969185489.a, A192919.P6244895272220573237.a] [A033999, A033999.P17703899380244199787.a, A260259, A260259.P6252358067135330401.a, A000045, A000045.P11838749114346432762.a]

end A192919

/-! ## A192919.P6458531150486824032

`A226205(n+1)+A192883(n)`
-/

namespace A192919.P6458531150486824032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226205 (n + 1) + A192883 n

end

end A192919.P6458531150486824032

namespace A192919

/-- `A226205(n+1)+A192883(n)` -/
def P6458531150486824032.Spec : Prop :=
  ∀ n, P6458531150486824032.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6458531150486824032.correct : P6458531150486824032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P6458531150486824032.a, A192919.P6244895272220573237.a] [A192883, A192883.P12087581954126736129.a, A226205, A226205.P5545349201664832376.a, A000045, A000045.P11838749114346432762.a]

end A192919

/-! ## A192919.P4044252357981360779

`A192883(n)-A121646(n+1)`
-/

namespace A192919.P4044252357981360779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192883 n - A121646 (n + 1)

end

end A192919.P4044252357981360779

namespace A192919

/-- `A192883(n)-A121646(n+1)` -/
def P4044252357981360779.Spec : Prop :=
  ∀ n, P4044252357981360779.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4044252357981360779.correct : P4044252357981360779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P4044252357981360779.a, A192919.P6244895272220573237.a] [A121646, A121646.P11148844596988784088.a, A192883, A192883.P12087581954126736129.a, A000045, A000045.P11838749114346432762.a]

end A192919

/-! ## A192919.P3847370756928312623

`A020695(n+1)*A212804(n)`
-/

namespace A192919.P3847370756928312623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (n + 1) * A212804 n

end

end A192919.P3847370756928312623

namespace A192919

/-- `A020695(n+1)*A212804(n)` -/
def P3847370756928312623.Spec : Prop :=
  ∀ n, P3847370756928312623.a n = A192919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3847370756928312623.correct : P3847370756928312623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192919] [A192919.P3847370756928312623.a, A192919.P6244895272220573237.a] [A020695, A020695.P5292720263086745780.a, A212804, A212804.P11720252403142705008.a]

end A192919

/-!
# A192920: Coefficient of x in the reduction by (x^2 -> x+1) of the polynomial F(n+4)*x^n, where F = A000045 (Fibonacci sequence).

The programs for A192920, the canonical program `A192920.P16136077864245532056` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192920 has offset 0).

The definition of A192920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192920.P4563118052173422597

`ogf((5x-2x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192920.P4563118052173422597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -2] [1, -2, -2, 1] n

end

end A192920.P4563118052173422597

namespace A192920

/-- `ogf((5x-2x^2)/(1-2x-2x^2+x^3))` -/
def P4563118052173422597.Spec : Prop :=
  ∀ n, P4563118052173422597.a n = A192920 n

/-- Found by the tactic `generating_function`. -/
theorem P4563118052173422597.correct : P4563118052173422597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192920, Nat.add_sub_cancel, A192920.P4563118052173422597.a, A192920.P16136077864245532056.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192920

/-! ## A192920.P16136077864245532056

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=0, a(1)=5, a(2)=8`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192920

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P16136077864245532056.Spec : Prop :=
  ∀ n, P16136077864245532056.a n = A192920 n

theorem P16136077864245532056.correct : P16136077864245532056.Spec := by
  intro n
  simp only [A192920]

end A192920

/-! ## A192920.P1688758580716274918

`A192883(n+1)`
-/

namespace A192920.P1688758580716274918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192883 (n + 1)

end

end A192920.P1688758580716274918

namespace A192920

/-- `A192883(n+1)` -/
def P1688758580716274918.Spec : Prop :=
  ∀ n, P1688758580716274918.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1688758580716274918.correct : P1688758580716274918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P1688758580716274918.a, A192920.P16136077864245532056.a] [A192883, A192883.P12087581954126736129.a]

end A192920

/-! ## A192920.P1381923277204253629

`A000045(n+2)²-(-1)^n`
-/

namespace A192920.P1381923277204253629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) ^ 2 - (-1) ^ n

end

end A192920.P1381923277204253629

namespace A192920

/-- `A000045(n+2)²-(-1)^n` -/
def P1381923277204253629.Spec : Prop :=
  ∀ n, P1381923277204253629.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1381923277204253629.correct : P1381923277204253629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P1381923277204253629.a, A192920.P16136077864245532056.a] [A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P11437149947888682895

`(A005248(n+2)-7*(-1)^n)/5`
-/

namespace A192920.P11437149947888682895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005248 (n + 2) - 7 * (-1) ^ n : ℚ) / 5

end

end A192920.P11437149947888682895

namespace A192920

/-- `(A005248(n+2)-7*(-1)^n)/5` -/
def P11437149947888682895.Spec : Prop :=
  ∀ n, P11437149947888682895.a n = (A192920 n : ℚ)

end A192920

/-! ## A192920.P2712923352296141978

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=0, a(1)=5, a(2)=8`
-/

namespace A192920.P2712923352296141978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 8] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192920.P2712923352296141978

namespace A192920

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P2712923352296141978.Spec : Prop :=
  ∀ n, P2712923352296141978.a n = A192920 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2712923352296141978.correct : P2712923352296141978.Spec := by
  intro n
  simp only [A192920, Nat.add_sub_cancel, A192920.P2712923352296141978.a, A192920.P16136077864245532056.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192920

/-! ## A192920.P17159916604223831567

`A295688(2*(n+1))`
-/

namespace A192920.P17159916604223831567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295688 (2 * (n + 1))

end

end A192920.P17159916604223831567

namespace A192920

/-- `A295688(2*(n+1))` -/
def P17159916604223831567.Spec : Prop :=
  ∀ n, P17159916604223831567.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17159916604223831567.correct : P17159916604223831567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P17159916604223831567.a, A192920.P16136077864245532056.a] [A295688, A295688.P841708712634053802.a]

end A192920

/-! ## A192920.P18301749635149191378

`Δ[floor(A000045(n+1)²/(ϕ-1))]`
-/

namespace A192920.P18301749635149191378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000045 (n + 1) ^ 2 : ℝ) / (Real.goldenRatio - 1)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192920.P18301749635149191378

namespace A192920

/-- `Δ[floor(A000045(n+1)²/(ϕ-1))]` -/
def P18301749635149191378.Spec : Prop :=
  ∀ n, P18301749635149191378.a n = A192920 n

end A192920

/-! ## A192920.P12324904668168970266

`A000045(2*n+3)-a(n-1)` with `a(0)=0`
-/

namespace A192920.P12324904668168970266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000045 (2 * n + 3) - a (n - 1)

end

end A192920.P12324904668168970266

namespace A192920

/-- `A000045(2*n+3)-a(n-1)` -/
def P12324904668168970266.Spec : Prop :=
  ∀ n, P12324904668168970266.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12324904668168970266.correct : P12324904668168970266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P12324904668168970266.a, A192920.P16136077864245532056.a] [A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P11297962634551141406

`record[A000045(2*n-1)-a(n-1)]` with `a(0)=0, a(1)=5, a(2)=0`
-/

namespace A192920.P11297962634551141406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 0] fun n f1 =>
  A000045 (2 * n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192920.P11297962634551141406

namespace A192920

/-- `record[A000045(2*n-1)-a(n-1)]` -/
def P11297962634551141406.Spec : Prop :=
  ∀ n, P11297962634551141406.a n = A192920 n

end A192920

/-! ## A192920.P14117021269693347539

`A080097(n)+A010673(n)`
-/

namespace A192920.P14117021269693347539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080097 n + A010673 n

end

end A192920.P14117021269693347539

namespace A192920

/-- `A080097(n)+A010673(n)` -/
def P14117021269693347539.Spec : Prop :=
  ∀ n, P14117021269693347539.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14117021269693347539.correct : P14117021269693347539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P14117021269693347539.a, A192920.P16136077864245532056.a] [A010673, A010673.P315411129155871031.a, A080097, A080097.P7305383874101975080.a, A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P11709399929616379640

`A128533(n)+A007598(n)`
-/

namespace A192920.P11709399929616379640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128533 n + A007598 n

end

end A192920.P11709399929616379640

namespace A192920

/-- `A128533(n)+A007598(n)` -/
def P11709399929616379640.Spec : Prop :=
  ∀ n, P11709399929616379640.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11709399929616379640.correct : P11709399929616379640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P11709399929616379640.a, A192920.P16136077864245532056.a] [A007598, A007598.P12226372241189459830.a, A128533, A128533.P13755038042375775184.a, A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P441336510274592749

`A180664(n)+A010674(n)`
-/

namespace A192920.P441336510274592749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180664 n + A010674 n

end

end A192920.P441336510274592749

namespace A192920

/-- `A180664(n)+A010674(n)` -/
def P441336510274592749.Spec : Prop :=
  ∀ n, P441336510274592749.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P441336510274592749.correct : P441336510274592749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P441336510274592749.a, A192920.P16136077864245532056.a] [A010674, A010674.P10505680542551797590.a, A180664, A180664.P1517700304713585636.a, A001654, A001654.P2587154079132953885.a]

end A192920

/-! ## A192920.P2961782427573946578

`A175395(n)+A120718(n)`
-/

namespace A192920.P2961782427573946578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175395 n + A120718 n

end

end A192920.P2961782427573946578

namespace A192920

/-- `A175395(n)+A120718(n)` -/
def P2961782427573946578.Spec : Prop :=
  ∀ n, P2961782427573946578.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2961782427573946578.correct : P2961782427573946578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P2961782427573946578.a, A192920.P16136077864245532056.a] [A120718, A120718.P8362234274176936085.a, A175395, A175395.P1994188799197197583.a, A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P8974568722942796745

`A048575(n)-A192883(n)`
-/

namespace A192920.P8974568722942796745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - A192883 n

end

end A192920.P8974568722942796745

namespace A192920

/-- `A048575(n)-A192883(n)` -/
def P8974568722942796745.Spec : Prop :=
  ∀ n, P8974568722942796745.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8974568722942796745.correct : P8974568722942796745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P8974568722942796745.a, A192920.P16136077864245532056.a] [A048575, A048575.P12938457523830492032.a, A192883, A192883.P12087581954126736129.a]

end A192920

/-! ## A192920.P12271079437479064885

`A054486(n)-A192916(n)`
-/

namespace A192920.P12271079437479064885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054486 n - A192916 n

end

end A192920.P12271079437479064885

namespace A192920

/-- `A054486(n)-A192916(n)` -/
def P12271079437479064885.Spec : Prop :=
  ∀ n, P12271079437479064885.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12271079437479064885.correct : P12271079437479064885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P12271079437479064885.a, A192920.P16136077864245532056.a] [A054486, A054486.P3700426217166027429.a, A192916, A192916.P588688956545358147.a]

end A192920

/-! ## A192920.P16927311085497806713

`A264080(n)-A192914(n)`
-/

namespace A192920.P16927311085497806713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264080 n - A192914 n

end

end A192920.P16927311085497806713

namespace A192920

/-- `A264080(n)-A192914(n)` -/
def P16927311085497806713.Spec : Prop :=
  ∀ n, P16927311085497806713.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16927311085497806713.correct : P16927311085497806713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P16927311085497806713.a, A192920.P16136077864245532056.a] [A192914, A192914.P7675048250764723682.a, A264080, A264080.P9586046863053544487.a, A000045, A000045.P11838749114346432762.a]

end A192920

/-! ## A192920.P16802720652212848408

`A000045(n)*A020701(n)`
-/

namespace A192920.P16802720652212848408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A020701 n

end

end A192920.P16802720652212848408

namespace A192920

/-- `A000045(n)*A020701(n)` -/
def P16802720652212848408.Spec : Prop :=
  ∀ n, P16802720652212848408.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16802720652212848408.correct : P16802720652212848408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P16802720652212848408.a, A192920.P16136077864245532056.a] [A000045, A000045.P11838749114346432762.a, A020701, A020701.P3023773977330208485.a]

end A192920

/-! ## A192920.P2070410153243230239

`A128533(n)+A000045(n)²`
-/

namespace A192920.P2070410153243230239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128533 n + A000045 n ^ 2

end

end A192920.P2070410153243230239

namespace A192920

/-- `A128533(n)+A000045(n)²` -/
def P2070410153243230239.Spec : Prop :=
  ∀ n, P2070410153243230239.a n = A192920 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2070410153243230239.correct : P2070410153243230239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192920] [A192920.P2070410153243230239.a, A192920.P16136077864245532056.a] [A000045, A000045.P11838749114346432762.a, A128533, A128533.P13755038042375775184.a]

end A192920

/-! ## A192920.P2717252029938599772

`A000045(n)*Δ[A020717(n)]`
-/

namespace A192920.P2717252029938599772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * (f1 (n + 1) - f1 n)

end

end A192920.P2717252029938599772

namespace A192920

/-- `A000045(n)*Δ[A020717(n)]` -/
def P2717252029938599772.Spec : Prop :=
  ∀ n, P2717252029938599772.a n = A192920 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2717252029938599772.correct : P2717252029938599772.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192920] [A192920.P2717252029938599772.f1, A192920.P2717252029938599772.a, A192920.P16136077864245532056.a] [A000045, A000045.P11838749114346432762.a, A020717, A020717.P17284353324538551803.a, A020706, A020706.P17542088062975438782.a]

end A192920

/-!
# A192921: Constant term in the reduction by (x^2->x+1) of the polynomial p(n,x) defined below at Comments.

The programs for A192921, the canonical program `A192921.P15778030975407703346` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192921 has offset 0).

The definition of A192921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192921.P6730318706208260077

`ogf((1-4x^2)/(1-2x-2x^2+x^3))`
-/

namespace A192921.P6730318706208260077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4] [1, -2, -2, 1] n

end

end A192921.P6730318706208260077

namespace A192921

/-- `ogf((1-4x^2)/(1-2x-2x^2+x^3))` -/
def P6730318706208260077.Spec : Prop :=
  ∀ n, P6730318706208260077.a n = A192921 n

/-- Found by the tactic `generating_function`. -/
theorem P6730318706208260077.correct : P6730318706208260077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192921, Nat.add_sub_cancel, A192921.P6730318706208260077.a, A192921.P15778030975407703346.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192921

/-! ## A192921.P15778030975407703346

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192921

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P15778030975407703346.Spec : Prop :=
  ∀ n, P15778030975407703346.a n = A192921 n

theorem P15778030975407703346.correct : P15778030975407703346.Spec := by
  intro n
  simp only [A192921]

end A192921

/-! ## A192921.P7016251873821009405

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A192921.P7016251873821009405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A192921.P7016251873821009405

namespace A192921

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P7016251873821009405.Spec : Prop :=
  ∀ n, P7016251873821009405.a n = A192921 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7016251873821009405.correct : P7016251873821009405.Spec := by
  intro n
  simp only [A192921, Nat.add_sub_cancel, A192921.P7016251873821009405.a, A192921.P15778030975407703346.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192921

/-! ## A192921.P9270668832343542578

`∑[A192914(abs(1-n))]+1`
-/

namespace A192921.P9270668832343542578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192921.P9270668832343542578

namespace A192921

/-- `∑[A192914(abs(1-n))]+1` -/
def P9270668832343542578.Spec : Prop :=
  ∀ n, P9270668832343542578.a n = A192921 n

end A192921

/-! ## A192921.P5843205128838368121

`A192914(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A192921.P5843205128838368121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A192914 (n - 1) + a (n - 1)

end

end A192921.P5843205128838368121

namespace A192921

/-- `A192914(n-1)+a(n-1)` -/
def P5843205128838368121.Spec : Prop :=
  ∀ n, P5843205128838368121.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5843205128838368121.correct : P5843205128838368121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P5843205128838368121.a, A192921.P15778030975407703346.a] [A192914, A192914.P7675048250764723682.a]

end A192921

/-! ## A192921.P13129027223362330714

`A001654(n)+A152163(n)²`
-/

namespace A192921.P13129027223362330714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + A152163 n ^ 2

end

end A192921.P13129027223362330714

namespace A192921

/-- `A001654(n)+A152163(n)²` -/
def P13129027223362330714.Spec : Prop :=
  ∀ n, P13129027223362330714.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13129027223362330714.correct : P13129027223362330714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P13129027223362330714.a, A192921.P15778030975407703346.a] [A001654, A001654.P2587154079132953885.a, A152163, A152163.P15912959983015136417.a]

end A192921

/-! ## A192921.P6152481609859915960

`A128534(n)+A212804(n)²`
-/

namespace A192921.P6152481609859915960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128534 n + A212804 n ^ 2

end

end A192921.P6152481609859915960

namespace A192921

/-- `A128534(n)+A212804(n)²` -/
def P6152481609859915960.Spec : Prop :=
  ∀ n, P6152481609859915960.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6152481609859915960.correct : P6152481609859915960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P6152481609859915960.a, A192921.P15778030975407703346.a] [A128534, A128534.P16204297167918983794.a, A212804, A212804.P11720252403142705008.a]

end A192921

/-! ## A192921.P5472969529231578569

`A392415(n+1)-A107387(n)`
-/

namespace A192921.P5472969529231578569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392415 (n + 1) - A107387 n

end

end A192921.P5472969529231578569

namespace A192921

/-- `A392415(n+1)-A107387(n)` -/
def P5472969529231578569.Spec : Prop :=
  ∀ n, P5472969529231578569.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5472969529231578569.correct : P5472969529231578569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P5472969529231578569.a, A192921.P15778030975407703346.a] [A107387, A107387.P1656422882121895073.a, A392415, A392415.P712935102460050653.a]

end A192921

/-! ## A192921.P15352411248194011155

`A295672(2*n)+A001654(n)`
-/

namespace A192921.P15352411248194011155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295672 (2 * n) + A001654 n

end

end A192921.P15352411248194011155

namespace A192921

/-- `A295672(2*n)+A001654(n)` -/
def P15352411248194011155.Spec : Prop :=
  ∀ n, P15352411248194011155.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15352411248194011155.correct : P15352411248194011155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P15352411248194011155.a, A192921.P15778030975407703346.a] [A001654, A001654.P2587154079132953885.a, A295672, A295672.P15413690860780717966.a]

end A192921

/-! ## A192921.P11624847678037911163

`∑[A007598(n)]+A152163(n)²`
-/

namespace A192921.P11624847678037911163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A152163 n ^ 2

end

end A192921.P11624847678037911163

namespace A192921

/-- `∑[A007598(n)]+A152163(n)²` -/
def P11624847678037911163.Spec : Prop :=
  ∀ n, P11624847678037911163.a n = A192921 n

end A192921

/-! ## A192921.P11150932780668492628

`A001654(n)+Δ[A212804(n)]²`
-/

namespace A192921.P11150932780668492628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + (f1 (n + 1) - f1 n) ^ 2

end

end A192921.P11150932780668492628

namespace A192921

/-- `A001654(n)+Δ[A212804(n)]²` -/
def P11150932780668492628.Spec : Prop :=
  ∀ n, P11150932780668492628.a n = A192921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11150932780668492628.correct : P11150932780668492628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192921] [A192921.P11150932780668492628.f1, A192921.P11150932780668492628.a, A192921.P15778030975407703346.a] [A001654, A001654.P2587154079132953885.a, A212804, A212804.P11720252403142705008.a]

end A192921

/-! ## A192921.P9384211363174682297

`A295671(2*n)+A000045(n)²`
-/

namespace A192921.P9384211363174682297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295671 (2 * n) + A000045 n ^ 2

end

end A192921.P9384211363174682297

namespace A192921

/-- `A295671(2*n)+A000045(n)²` -/
def P9384211363174682297.Spec : Prop :=
  ∀ n, P9384211363174682297.a n = A192921 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9384211363174682297.correct : P9384211363174682297.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192921] [A192921.P9384211363174682297.a, A192921.P15778030975407703346.a] [A000045, A000045.P11838749114346432762.a, A295671, A295671.P5336275724757938247.a]

end A192921

/-! ## A192921.P12413571961301035173

`∑[A000045(n)²]+A152163(n)²`
-/

namespace A192921.P12413571961301035173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A152163 n ^ 2

end

end A192921.P12413571961301035173

namespace A192921

/-- `∑[A000045(n)²]+A152163(n)²` -/
def P12413571961301035173.Spec : Prop :=
  ∀ n, P12413571961301035173.a n = A192921 n

end A192921

/-! ## A192921.P3169333330440507286

`A001654(n)+Δ[Δ[A000045(n)]]²`
-/

namespace A192921.P3169333330440507286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + (f1 (n + 1) - f1 n) ^ 2

end

end A192921.P3169333330440507286

namespace A192921

/-- `A001654(n)+Δ[Δ[A000045(n)]]²` -/
def P3169333330440507286.Spec : Prop :=
  ∀ n, P3169333330440507286.a n = A192921 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3169333330440507286.correct : P3169333330440507286.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192921] [A192921.P3169333330440507286.f2, A192921.P3169333330440507286.f1, A192921.P3169333330440507286.a, A192921.P15778030975407703346.a] [A000045, A000045.P11838749114346432762.a, A001654, A001654.P2587154079132953885.a]

end A192921

/-! ## A192921.P11207668711031952198

`A001654(n)+Δ[Δ[A001611(n)]]²`
-/

namespace A192921.P11207668711031952198
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n + (f1 (n + 1) - f1 n) ^ 2

end

end A192921.P11207668711031952198

namespace A192921

/-- `A001654(n)+Δ[Δ[A001611(n)]]²` -/
def P11207668711031952198.Spec : Prop :=
  ∀ n, P11207668711031952198.a n = A192921 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11207668711031952198.correct : P11207668711031952198.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192921] [A192921.P11207668711031952198.f2, A192921.P11207668711031952198.f1, A192921.P11207668711031952198.a, A192921.P15778030975407703346.a] [A001611, A001611.P16593652898942925329.a, A001654, A001654.P2587154079132953885.a, A000045, A000045.P11838749114346432762.a]

end A192921

/-!
# A192922: Constant term in the reduction by (x^2->x+1) of the polynomial p(n,x) defined below at Comments.

The programs for A192922, the canonical program `A192922.P3453312115600971179` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192922 has offset 0).

The definition of A192922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192922.P17529070369290910278

`ogf((1-2x-x^2+3x^3)/(1-2x-2x^2+3x^3+x^4))`
-/

namespace A192922.P17529070369290910278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1, 3] [1, -2, -2, 3, 1] n

end

end A192922.P17529070369290910278

namespace A192922

/-- `ogf((1-2x-x^2+3x^3)/(1-2x-2x^2+3x^3+x^4))` -/
def P17529070369290910278.Spec : Prop :=
  ∀ n, P17529070369290910278.a n = A192922 n

/-- Found by the tactic `generating_function`. -/
theorem P17529070369290910278.correct : P17529070369290910278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192922, Nat.add_sub_cancel, A192922.P17529070369290910278.a, A192922.P3453312115600971179.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192922

/-! ## A192922.P3453312115600971179

`2*a(n-1)+2*a(n-2)-3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192922

/-- `2*a(n-1)+2*a(n-2)-3*a(n-3)-a(n-4)` -/
def P3453312115600971179.Spec : Prop :=
  ∀ n, P3453312115600971179.a n = A192922 n

theorem P3453312115600971179.correct : P3453312115600971179.Spec := by
  intro n
  simp only [A192922]

end A192922

/-! ## A192922.P16032843708425763444

`Δ[A192923(n+1)]-2*A192923(n)`
-/

namespace A192922.P16032843708425763444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192923 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A192923 n

end

end A192922.P16032843708425763444

namespace A192922

/-- `Δ[A192923(n+1)]-2*A192923(n)` -/
def P16032843708425763444.Spec : Prop :=
  ∀ n, P16032843708425763444.a n = A192922 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16032843708425763444.correct : P16032843708425763444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192922] [A192922.P16032843708425763444.f1, A192922.P16032843708425763444.a, A192922.P3453312115600971179.a] [A192923, A192923.P4166665379602491665.a]

end A192922

/-! ## A192922.P4504707326107410970

`A100196(A054392(n)-A000035(n))`
-/

namespace A192922.P4504707326107410970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A054392 n - A000035 n).toNat

end

end A192922.P4504707326107410970

namespace A192922

/-- `A100196(A054392(n)-A000035(n))` -/
def P4504707326107410970.Spec : Prop :=
  ∀ n, P4504707326107410970.a n = A192922 n

end A192922

/-!
# A192923: Coefficient of x in the reduction by (x^2->x+1) of the polynomial p(n,x) defined below at Comments.

The programs for A192923, the canonical program `A192923.P4166665379602491665` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192923 has offset 0).

The definition of A192923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192923.P782782495287346435

`ogf((x-2x^3)/(1-2x-2x^2+3x^3+x^4))`
-/

namespace A192923.P782782495287346435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -2] [1, -2, -2, 3, 1] n

end

end A192923.P782782495287346435

namespace A192923

/-- `ogf((x-2x^3)/(1-2x-2x^2+3x^3+x^4))` -/
def P782782495287346435.Spec : Prop :=
  ∀ n, P782782495287346435.a n = A192923 n

/-- Found by the tactic `generating_function`. -/
theorem P782782495287346435.correct : P782782495287346435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192923, Nat.add_sub_cancel, A192923.P782782495287346435.a, A192923.P4166665379602491665.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192923

/-! ## A192923.P4166665379602491665

`2*a(n-1)+2*a(n-2)-3*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192923

/-- `2*a(n-1)+2*a(n-2)-3*a(n-3)-a(n-4)` -/
def P4166665379602491665.Spec : Prop :=
  ∀ n, P4166665379602491665.a n = A192923 n

theorem P4166665379602491665.correct : P4166665379602491665.Spec := by
  intro n
  simp only [A192923]

end A192923

/-! ## A192923.P16524267665346621712

`Δ[A192922(n+1)]-A192922(n)`
-/

namespace A192923.P16524267665346621712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A192922 n

end

end A192923.P16524267665346621712

namespace A192923

/-- `Δ[A192922(n+1)]-A192922(n)` -/
def P16524267665346621712.Spec : Prop :=
  ∀ n, P16524267665346621712.a n = A192923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16524267665346621712.correct : P16524267665346621712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192923] [A192923.P16524267665346621712.f1, A192923.P16524267665346621712.a, A192923.P4166665379602491665.a] [A192922, A192922.P3453312115600971179.a]

end A192923

/-! ## A192923.P13099310113312230706

`A071840(A166868(n))`
-/

namespace A192923.P13099310113312230706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071840 (A166868 n).toNat

end

end A192923.P13099310113312230706

namespace A192923

/-- `A071840(A166868(n))` -/
def P13099310113312230706.Spec : Prop :=
  ∀ n, P13099310113312230706.a n = A192923 n

end A192923

/-!
# A192924: Constant term in the reduction by (x^2->x+1) of the polynomial p(n,x) defined below at Comments.

The programs for A192924, there is no canonical definition to state claims against.
-/

/-! ## A192924.P3494180344631592265

`xor(A004525(A185621(n)), A249576(n))`
-/

namespace A192924.P3494180344631592265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004525 (A185621 n).toNat) (A249576 n)

end

end A192924.P3494180344631592265

/-! ## A192924.P13973216147486142800

`A358848(a(n-1))` with `a(0)=1, a(1)=0, a(2)=1, a(3)=4`
-/

namespace A192924.P13973216147486142800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 4] fun n a =>
  A358848 (a (n - 1)).toNat

end

end A192924.P13973216147486142800

/-!
# A192925: Coefficient of x in the reduction by (x^2->x+1) of the polynomial p(n,x) defined below at Comments.

The programs for A192925, there is no canonical definition to state claims against.
-/

/-! ## A192925.P15731858146144420040

`record[A350354(n)-A305857(n)%3]`
-/

namespace A192925.P15731858146144420040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350354 n - Int.tmod (A305857 n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192925.P15731858146144420040

/-! ## A192925.P16179473286506694055

`A289618(A121555(n+1))+(n-1)!+n*a(n-1)` with `a(0)=0`
-/

namespace A192925.P16179473286506694055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A289618 (A121555 (n + 1)).toNat + ((Nat.factorial ((n : ℤ) - 1).toNat : ℤ) + (n : ℤ) * a (n - 1))

end

end A192925.P16179473286506694055

/-!
# A192926: Sums of two or more distinct prime cubes.

The programs for A192926, there is no canonical definition to state claims against.
-/

/-! ## A192926.P14663547514869950432

`A213519(A057716(n+1)+1)`
-/

namespace A192926.P14663547514869950432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213519 (A057716 (n + 1) + 1).toNat

end

end A192926.P14663547514869950432

/-! ## A192926.P3442368544188287599

`filter[A213519(n+2), A132350(#)]`
-/

namespace A192926.P3442368544188287599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213519 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A132350 (f1 j).toNat = 1) n)

end

end A192926.P3442368544188287599

/-! ## A192926.P11848046919857739780

`∩[A213519(n+1), A278638(n+1)]`
-/

namespace A192926.P11848046919857739780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192926.P11848046919857739780

/-!
# A192927: Number of meanders of order n, with 1-1 cut.

The programs for A192927, there is no canonical definition to state claims against.
-/

/-! ## A192927.P3015197766819575811

`A008828(A000124(n))-A208358(n+1)`
-/

namespace A192927.P3015197766819575811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008828 (A000124 n).toNat - A208358 (n + 1)

end

end A192927.P3015197766819575811

/-! ## A192927.P17017391728004837676

`A308007(A059231(n))-A066201(n)`
-/

namespace A192927.P17017391728004837676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308007 (A059231 n).toNat - A066201 n

end

end A192927.P17017391728004837676

/-!
# A192928: The Gi1 and Gi2 sums of Losanitsch's triangle A034851.

The programs for A192928, the canonical program `A192928.P10350887023625927921` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192928 has offset 0).

The definition of A192928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192928.P10350887023625927921

`ogf((1-x^2-x^5-x^8)/(1-x-x^2+x^3-x^4+x^6-x^8+x^9+x^12))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192928

/-- `ogf((1-x^2-x^5-x^8)/(1-x-x^2+x^3-x^4+x^6-x^8+x^9+x^12))` -/
def P10350887023625927921.Spec : Prop :=
  ∀ n, P10350887023625927921.a n = A192928 n

theorem P10350887023625927921.correct : P10350887023625927921.Spec := by
  intro n
  simp only [A192928]

end A192928

/-! ## A192928.P9273184201635999481

`∑{#}[floor(n/4), A034851(C(n-3*#+1, 2)+#)]`
-/

namespace A192928.P9273184201635999481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A034851 (Nat.choose ((n : ℤ) - (3 * k : ℤ) + 1).toNat 2 + k)

end

end A192928.P9273184201635999481

namespace A192928

/-- `∑{#}[floor(n/4), A034851(C(n-3*#+1, 2)+#)]` -/
def P9273184201635999481.Spec : Prop :=
  ∀ n, P9273184201635999481.a n = A192928 n

end A192928

/-! ## A192928.P18011379214345011484

`A137735(2*floor(C(n+1, floor(n/2))/(n+1))+1)`
-/

namespace A192928.P18011379214345011484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (2 * ⌊(Nat.choose (n + 1) ⌊(n : ℚ) / 2⌋.toNat : ℚ) / (n + 1 : ℚ)⌋ + 1).toNat

end

end A192928.P18011379214345011484

namespace A192928

/-- `A137735(2*floor(C(n+1, floor(n/2))/(n+1))+1)` -/
def P18011379214345011484.Spec : Prop :=
  ∀ n, P18011379214345011484.a n = A192928 n

end A192928

/-! ## A192928.P16490193985113637497

`A000196(A089408(2+n))`
-/

namespace A192928.P16490193985113637497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A089408 (2 + n)).toNat

end

end A192928.P16490193985113637497

namespace A192928

/-- `A000196(A089408(2+n))` -/
def P16490193985113637497.Spec : Prop :=
  ∀ n, P16490193985113637497.a n = A192928 n

end A192928

/-!
# A192929: Least highly abundant number with n distinct prime factors.

The programs for A192929, there is no canonical definition to state claims against.
-/

/-! ## A192929.P8489784983850355287

`A001227(A054962(n))*A002110(n)`
-/

namespace A192929.P8489784983850355287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A054962 n).toNat * A002110 n

end

end A192929.P8489784983850355287

/-! ## A192929.P416555559116335948

`A002110(n)*A216321(A333680(n)/(n+1))`
-/

namespace A192929.P416555559116335948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A216321 (SequenceMachineLib.roundAway ((A333680 n : ℚ) / (n + 1 : ℚ))).toNat

end

end A192929.P416555559116335948

/-! ## A192929.P1653347004952791840

`A168264(A095233(n+1))`
-/

namespace A192929.P1653347004952791840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168264 (A095233 (n + 1)).toNat

end

end A192929.P1653347004952791840

/-!
# A192931: Numbers n for which A193262(n)=0.

The programs for A192931, there is no canonical definition to state claims against.
-/

/-! ## A192931.P12721710777059379787

`lt[A193262(n+1), 1]+1`
-/

namespace A192931.P12721710777059379787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193262 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A192931.P12721710777059379787

/-! ## A192931.P15890451708218183322

`eq[0, A193262(A028310(n))]`
-/

namespace A192931.P15890451708218183322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193262 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A192931.P15890451708218183322

/-! ## A192931.P1812837181460701001

`A153152(eq[0, A193262(n+1)])`
-/

namespace A192931.P1812837181460701001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A192931.P1812837181460701001

/-! ## A192931.P16740663201118001698

`eq[0, A193262(A233583(n+1))]`
-/

namespace A192931.P16740663201118001698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193262 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A192931.P16740663201118001698

/-!
# A192932: Squares of numbers in Perrin sequence.

The programs for A192932, the canonical program `A192932.P17271397866938834624` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192932 has offset 0).

The definition of A192932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192932.P17271397866938834624

`A001608(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192932

/-- `A001608(n)²` -/
def P17271397866938834624.Spec : Prop :=
  ∀ n, P17271397866938834624.a n = A192932 n

theorem P17271397866938834624.correct : P17271397866938834624.Spec := by
  intro n
  simp only [A192932]

end A192932

/-! ## A192932.P16330941458577586880

`Δ[a(n-2)+a(n-3)]²` with `a(0)=2, a(1)=5, a(2)=5`
-/

namespace A192932.P16330941458577586880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 5] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A192932.P16330941458577586880

namespace A192932

/-- `Δ[a(n-2)+a(n-3)]²` -/
def P16330941458577586880.Spec : Prop :=
  ∀ n, P16330941458577586880.a n = A192932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16330941458577586880.correct : P16330941458577586880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192932] [A192932.P16330941458577586880.f1, A192932.P16330941458577586880.a, A192932.P17271397866938834624.a] [A001608, A001608.P2790496269249641655.a]

end A192932

/-! ## A192932.P16380380165672933153

`Δ[a(n-3)+a(n-2)]^2` with `a(0)=2, a(1)=5, a(2)=5`
-/

namespace A192932.P16380380165672933153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 5] fun n f1 =>
  f1 (n - 3) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A192932.P16380380165672933153

namespace A192932

/-- `Δ[a(n-3)+a(n-2)]^2` -/
def P16380380165672933153.Spec : Prop :=
  ∀ n, P16380380165672933153.a n = A192932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16380380165672933153.correct : P16380380165672933153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192932] [A192932.P16380380165672933153.f1, A192932.P16380380165672933153.a, A192932.P17271397866938834624.a] [A001608, A001608.P2790496269249641655.a]

end A192932

/-! ## A192932.P180890123401079870

`∑[a(n-2)+a(n-3)]²` with `a(0)=3, a(1)=-3, a(2)=2, a(3)=1`
-/

namespace A192932.P180890123401079870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, -3, 2, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A192932.P180890123401079870

namespace A192932

/-- `∑[a(n-2)+a(n-3)]²` -/
def P180890123401079870.Spec : Prop :=
  ∀ n, P180890123401079870.a n = A192932 n

end A192932

/-! ## A192932.P6322846958701423317

`(1-∑[a(n-2)-a(n-3)])²` with `a(0)=-2, a(1)=3, a(2)=-2`
-/

namespace A192932.P6322846958701423317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, 3, -2] fun n f1 =>
  f1 (n - 2) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A192932.P6322846958701423317

namespace A192932

/-- `(1-∑[a(n-2)-a(n-3)])²` -/
def P6322846958701423317.Spec : Prop :=
  ∀ n, P6322846958701423317.a n = A192932 n

end A192932

/-! ## A192932.P16627425495318555184

`Δ[A290612(n+5)]²`
-/

namespace A192932.P16627425495318555184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290612 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A192932.P16627425495318555184

namespace A192932

/-- `Δ[A290612(n+5)]²` -/
def P16627425495318555184.Spec : Prop :=
  ∀ n, P16627425495318555184.a n = A192932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16627425495318555184.correct : P16627425495318555184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192932] [A192932.P16627425495318555184.f1, A192932.P16627425495318555184.a, A192932.P17271397866938834624.a] [A001608, A001608.P2790496269249641655.a, A290612, A290612.P15556737993705798272.a]

end A192932

/-! ## A192932.P3948377429103856720

`(A141038(n)+A078027(n))²`
-/

namespace A192932.P3948377429103856720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A141038 n + A078027 n) ^ 2

end

end A192932.P3948377429103856720

namespace A192932

/-- `(A141038(n)+A078027(n))²` -/
def P3948377429103856720.Spec : Prop :=
  ∀ n, P3948377429103856720.a n = A192932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3948377429103856720.correct : P3948377429103856720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192932] [A192932.P3948377429103856720.a, A192932.P17271397866938834624.a] [A001608, A001608.P2790496269249641655.a, A078027, A078027.P18304454840992456444.a, A141038, A141038.P8561844892133511011.a]

end A192932

/-! ## A192932.P10553827597810044292

`(A001945(n)-A078712(n))²`
-/

namespace A192932.P10553827597810044292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001945 n - A078712 n) ^ 2

end

end A192932.P10553827597810044292

namespace A192932

/-- `(A001945(n)-A078712(n))²` -/
def P10553827597810044292.Spec : Prop :=
  ∀ n, P10553827597810044292.a n = A192932 n

/-- Found by the tactic `unfold_references`. -/
theorem P10553827597810044292.correct : P10553827597810044292.Spec := by
  intro n
  simp only [A192932, Nat.add_sub_cancel, A192932.P10553827597810044292.a, A192932.P17271397866938834624.a, A001608, A001608.P2790496269249641655.a, A001945, A001945.P17638672492670160984.a, A078712, A078712.P12805588641227863902.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192932

/-! ## A192932.P16553619773949181110

`(A000931(n)+2*A182097(n))²`
-/

namespace A192932.P16553619773949181110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000931 n + 2 * A182097 n) ^ 2

end

end A192932.P16553619773949181110

namespace A192932

/-- `(A000931(n)+2*A182097(n))²` -/
def P16553619773949181110.Spec : Prop :=
  ∀ n, P16553619773949181110.a n = A192932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16553619773949181110.correct : P16553619773949181110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192932] [A192932.P16553619773949181110.a, A192932.P17271397866938834624.a] [A000931, A000931.P8773435820604439870.a, A001608, A001608.P2790496269249641655.a, A182097, A182097.P4426029162727447789.a]

end A192932

/-! ## A192932.P8393911510948052460

`(A127682(2*(n+1))+Δ[A078027(n+1)])²`
-/

namespace A192932.P8393911510948052460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A127682 (2 * (n + 1)) + (f1 (n + 1) - f1 n)) ^ 2

end

end A192932.P8393911510948052460

namespace A192932

/-- `(A127682(2*(n+1))+Δ[A078027(n+1)])²` -/
def P8393911510948052460.Spec : Prop :=
  ∀ n, P8393911510948052460.a n = A192932 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8393911510948052460.correct : P8393911510948052460.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192932] [A192932.P8393911510948052460.f1, A192932.P8393911510948052460.a, A192932.P17271397866938834624.a] [A001608, A001608.P2790496269249641655.a, A078027, A078027.P18304454840992456444.a, A127682, A127682.P2283335698202892744.a]

end A192932

/-! ## A192932.P3196933720284588204

`(A134816(n+1)+A078027(n)+A000931(n))²`
-/

namespace A192932.P3196933720284588204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A134816 (n + 1) + (A078027 n + A000931 n)) ^ 2

end

end A192932.P3196933720284588204

namespace A192932

/-- `(A134816(n+1)+A078027(n)+A000931(n))²` -/
def P3196933720284588204.Spec : Prop :=
  ∀ n, P3196933720284588204.a n = A192932 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3196933720284588204.correct : P3196933720284588204.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192932] [A192932.P3196933720284588204.a, A192932.P17271397866938834624.a] [A000931, A000931.P8773435820604439870.a, A001608, A001608.P2790496269249641655.a, A078027, A078027.P18304454840992456444.a, A134816, A134816.P8825365697420007670.a]

end A192932

/-! ## A192932.P9886814904943234878

`A306646(∑[n+2]-1)²`
-/

namespace A192932.P9886814904943234878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306646 (∑ j ∈ Finset.range (n + 1), f1 j - 1) ^ 2

end

end A192932.P9886814904943234878

namespace A192932

/-- `A306646(∑[n+2]-1)²` -/
def P9886814904943234878.Spec : Prop :=
  ∀ n, P9886814904943234878.a n = A192932 n

end A192932

/-!
# A192933: Triangle read by rows: T(n,k) = Sum_{i <= n, j <= k, (i,j) <> (n,k)} T(i,j), starting with T(1,1) = 1, for n >= 1 and 1 <= k <= n.

The programs for A192933, there is no canonical definition to state claims against.
-/

/-! ## A192933.P17686863477046346951

`2^col(n)*A130743(n)`
-/

namespace A192933.P17686863477046346951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A130743 n

end

end A192933.P17686863477046346951

/-! ## A192933.P9344628449539252289

`A059268(n)*A130743(n)`
-/

namespace A192933.P9344628449539252289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A130743 n

end

end A192933.P9344628449539252289

/-! ## A192933.P11230089487984089195

`2^A002262(n)*A130743(n)`
-/

namespace A192933.P11230089487984089195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A130743 n : ℚ)

end

end A192933.P11230089487984089195

/-! ## A192933.P10452982927425633996

`A000079(A002262(n))*A130743(n)`
-/

namespace A192933.P10452982927425633996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A130743 n

end

end A192933.P10452982927425633996

/-! ## A192933.P14467664418515173984

`A013620(A112367(n))*A130743(n)`
-/

namespace A192933.P14467664418515173984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013620 (A112367 n).toNat * A130743 n

end

end A192933.P14467664418515173984

/-! ## A192933.P11832896562103241145

`A048896(A089633(n))*A130743(n)`
-/

namespace A192933.P11832896562103241145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (A089633 n).toNat * A130743 n

end

end A192933.P11832896562103241145

/-! ## A192933.P16564061342246198298

`A130321(A061579(n))*A130743(n)`
-/

namespace A192933.P16564061342246198298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A061579 n).toNat * A130743 n

end

end A192933.P16564061342246198298

/-! ## A192933.P4621577189880381749

`A130321(A286147(n))*A130743(n)`
-/

namespace A192933.P4621577189880381749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A286147 n).toNat * A130743 n

end

end A192933.P4621577189880381749

/-! ## A192933.P9341642072110235431

`A011782(A002260(n+1))*A130743(n)`
-/

namespace A192933.P9341642072110235431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002260 (n + 1)).toNat * A130743 n

end

end A192933.P9341642072110235431

/-!
# A192934: Smallest square number starting with (at least) n identical digits.

The programs for A192934, there is no canonical definition to state claims against.
-/

/-! ## A192934.P12356059678331073186

`A119998(n+1)²`
-/

namespace A192934.P12356059678331073186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119998 (n + 1) ^ 2

end

end A192934.P12356059678331073186

/-! ## A192934.P13514675464519512301

`A119998(1+n)^A014963(A001316(n))`
-/

namespace A192934.P13514675464519512301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119998 (1 + n) : ℚ) ^ (A014963 (A001316 n).toNat : ℤ)

end

end A192934.P13514675464519512301

/-! ## A192934.P6165782541938829112

`A119998(n+1)^A020639(A008458(n))`
-/

namespace A192934.P6165782541938829112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119998 (n + 1) : ℚ) ^ (A020639 (A008458 n).toNat : ℤ)

end

end A192934.P6165782541938829112

/-!
# A192935: E.g.f.: Sum_{n>=0} ((1+x)^n - 1)^n / n!.

The programs for A192935, there is no canonical definition to state claims against.
-/

/-! ## A192935.P304758700745455849

`A183302(n!²)`
-/

namespace A192935.P304758700745455849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183302 (Nat.factorial n ^ 2)

end

end A192935.P304758700745455849

/-!
# A192936: Constant term of the reduction by x^2 -> x + 1 of the polynomial p(n,x) = Product_{k=1..n} (x+k).

The programs for A192936, there is no canonical definition to state claims against.
-/

/-! ## A192936.P44553702594469584

`or(1, A192239(1+n))`
-/

namespace A192936.P44553702594469584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A192239 (1 + n))

end

end A192936.P44553702594469584

/-! ## A192936.P9698734445253045049

`A192239(floor(acot(n)+n)+1)`
-/

namespace A192936.P9698734445253045049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192239 (⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋ + 1).toNat

end

end A192936.P9698734445253045049

/-! ## A192936.P16883864490803037542

`A192239(n+1)+A000007(n)`
-/

namespace A192936.P16883864490803037542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192239 (n + 1) + A000007 n

end

end A192936.P16883864490803037542

/-! ## A192936.P1736239172239985789

`A265165(n+2)-A306183(n)`
-/

namespace A192936.P1736239172239985789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265165 (n + 2) - A306183 n

end

end A192936.P1736239172239985789

/-! ## A192936.P9443237253968672166

`A225569(n²)+A192239(n+1)`
-/

namespace A192936.P9443237253968672166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225569 (n ^ 2) + A192239 (n + 1)

end

end A192936.P9443237253968672166

/-! ## A192936.P650215288748034748

`A209229(n²+2)+A192239(n+1)`
-/

namespace A192936.P650215288748034748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (n ^ 2 + 2) + A192239 (n + 1)

end

end A192936.P650215288748034748

/-!
# A192937: a(n) = 100*a(n-1) - (n-1) with a(1)=100.

The programs for A192937, the canonical program `A192937.P7487697486038222837` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192937 has offset 1).

The definition of A192937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*a(n-1)-n` (program `A192937.P7487697486038222837`, by `A192937.P7487697486038222837.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A192937.P7487697486038222837

`100*a(n-1)-n` with `a(0)=100`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192937

/-- `100*a(n-1)-n` -/
def P7487697486038222837.Spec : Prop :=
  ∀ n, P7487697486038222837.a n = A192937 (n + 1)

theorem P7487697486038222837.correct : P7487697486038222837.Spec := by
  intro n
  simp only [A192937, Nat.add_sub_cancel]

end A192937

/-! ## A192937.P17805939322628892316

`ogf((100-201x+100x^2)/(1-102x+201x^2-100x^3))`
-/

namespace A192937.P17805939322628892316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [100, -201, 100] [1, -102, 201, -100] n

end

end A192937.P17805939322628892316

namespace A192937

/-- `ogf((100-201x+100x^2)/(1-102x+201x^2-100x^3))` -/
def P17805939322628892316.Spec : Prop :=
  ∀ n, P17805939322628892316.a n = A192937 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17805939322628892316.correct : P17805939322628892316.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192937, Nat.add_sub_cancel, A192937.P17805939322628892316.a, A192937.P7487697486038222837.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192937

/-! ## A192937.P3733335623256173515

`A094028(n+1)-∑[A094028(n)]`
-/

namespace A192937.P3733335623256173515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094028 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094028 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192937.P3733335623256173515

namespace A192937

/-- `A094028(n+1)-∑[A094028(n)]` -/
def P3733335623256173515.Spec : Prop :=
  ∀ n, P3733335623256173515.a n = A192937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3733335623256173515.correct : P3733335623256173515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192937] [A192937.P3733335623256173515.f1, A192937.P3733335623256173515.a, A192937.P7487697486038222837.a] [A094028, A094028.P8051889793332933671.a]

end A192937

/-! ## A192937.P3187423439679134444

`A094028(n+1)-A030512(n+1)`
-/

namespace A192937.P3187423439679134444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094028 (n + 1) - A030512 (n + 1)

end

end A192937.P3187423439679134444

namespace A192937

/-- `A094028(n+1)-A030512(n+1)` -/
def P3187423439679134444.Spec : Prop :=
  ∀ n, P3187423439679134444.a n = A192937 (n + 1)

end A192937

/-! ## A192937.P10516361218513422924

`A056830(2*n+3)-A030512(n+1)`
-/

namespace A192937.P10516361218513422924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056830 (2 * n + 3) - A030512 (n + 1)

end

end A192937.P10516361218513422924

namespace A192937

/-- `A056830(2*n+3)-A030512(n+1)` -/
def P10516361218513422924.Spec : Prop :=
  ∀ n, P10516361218513422924.a n = A192937 (n + 1)

end A192937

/-!
# A192939: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)=(x+2)(x+4)...(x+2n).

The programs for A192939, there is no canonical definition to state claims against.
-/

/-! ## A192939.P15880238748202916237

`A004726(record[A053871(n)])`
-/

namespace A192939.P15880238748202916237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004726 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A192939.P15880238748202916237

/-! ## A192939.P3508844957897500512

`A004727(record[A055140(n)])`
-/

namespace A192939.P3508844957897500512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055140 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004727 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A192939.P3508844957897500512

/-!
# A192940: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x)=(x+2)(x+4)...(x+2n).

The programs for A192940, there is no canonical definition to state claims against.
-/

/-! ## A192940.P14258991487975662611

`A192939(n+1)%A004277(A192939(n))`
-/

namespace A192940.P14258991487975662611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A192939 (n + 1)) (A004277 (A192939 n).toNat)

end

end A192940.P14258991487975662611

/-!
# A192941: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x)=(2x+1)(2x+2)...(2x+n).

The programs for A192941, there is no canonical definition to state claims against.
-/

/-! ## A192941.P10936164751154008917

`A199877(n)+A057366(A167018(n))`
-/

namespace A192941.P10936164751154008917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199877 n + A057366 (A167018 n).toNat

end

end A192941.P10936164751154008917

/-!
# A192942: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x)=(2x+1)(2x+2)...(2x+n).

The programs for A192942, there is no canonical definition to state claims against.
-/

/-! ## A192942.P11158863320562897623

`2*A192950(n)`
-/

namespace A192942.P11158863320562897623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192950 n

end

end A192942.P11158863320562897623

/-! ## A192942.P10322115439299660082

`A192950(n)+A192950(n%(n+1))`
-/

namespace A192942.P10322115439299660082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192950 n + A192950 (n % (n + 1))

end

end A192942.P10322115439299660082

/-! ## A192942.P1606271760093638906

`A192950(A118759(n))+A192950(n)`
-/

namespace A192942.P1606271760093638906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192950 (A118759 n).toNat + A192950 n

end

end A192942.P1606271760093638906

/-! ## A192942.P1120157331811300916

`A192950(sqrt(A000290(n)))+A192950(n)`
-/

namespace A192942.P1120157331811300916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192950 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat + A192950 n

end

end A192942.P1120157331811300916

/-! ## A192942.P7106632141998714329

`A192950(A023443(n+1))+A192950(n)`
-/

namespace A192942.P7106632141998714329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192950 (A023443 (n + 1)).toNat + A192950 n

end

end A192942.P7106632141998714329

/-!
# A192943: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x)=(x+1)(x+2)...(x+F(n+1)), where F=A000045, the Fibonacci sequence.

The programs for A192943, there is no canonical definition to state claims against.
-/

/-! ## A192943.P3052258393263511636

`A005378(Δ[A141713(n)])`
-/

namespace A192943.P3052258393263511636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (f1 (n + 1) - f1 n).toNat

end

end A192943.P3052258393263511636

/-! ## A192943.P4028004207151907861

`A035528(∑[A001055(5^n)])`
-/

namespace A192943.P4028004207151907861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (5 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035528 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192943.P4028004207151907861

/-!
# A192944: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x)=(x+1)(x+2)...(x+F(n+1)), where F=A000045, the Fibonacci sequence.

The programs for A192944, there is no canonical definition to state claims against.
-/

/-! ## A192944.P9285843792931712248

`A246552(or(n, A167144(n)))`
-/

namespace A192944.P9285843792931712248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246552 (Int.lor (n : ℤ) (A167144 n)).toNat

end

end A192944.P9285843792931712248

/-! ## A192944.P9078065891011254131

`A002265(A167144(n)+2*n)`
-/

namespace A192944.P9078065891011254131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A167144 n + (2 * n : ℤ)).toNat

end

end A192944.P9078065891011254131

/-!
# A192945: G.f. A(x) satisfies A(x) = 1 + x*Sum_{n>=0} (A(x)^2 - 1)^n.

The programs for A192945, there is no canonical definition to state claims against.
-/

/-! ## A192945.P5014999382719421043

`A049820(A013999(n))+A000111(n+1)`
-/

namespace A192945.P5014999382719421043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (A013999 n).toNat + A000111 (n + 1)

end

end A192945.P5014999382719421043

/-! ## A192945.P13010866377054045855

`A233583(A004765(5*(a(n-1)-1)+5))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A192945.P13010866377054045855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A233583 (A004765 (5 * (a (n - 1) - 1) + 5).toNat).toNat

end

end A192945.P13010866377054045855

/-!
# A192946: G.f. satisfies: A(x) = 1 + x*Sum_{n>=0} (A(x)^3 - 1)^n.

The programs for A192946, there is no canonical definition to state claims against.
-/

/-! ## A192946.P13911222952581294548

`A065033(A052814(n)+A052798(n))`
-/

namespace A192946.P13911222952581294548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A052814 n + A052798 n).toNat

end

end A192946.P13911222952581294548

/-! ## A192946.P5912900648025460990

`A004525(A148034(n)+A052798(n))`
-/

namespace A192946.P5912900648025460990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A148034 n + A052798 n).toNat

end

end A192946.P5912900648025460990

/-!
# A192947: G.f. satisfies: A(x) = 1 + x*Sum_{n>=0} (A(x)^4 - 1)^n.

The programs for A192947, there is no canonical definition to state claims against.
-/

/-! ## A192947.P7746443349168511410

`A265640(A064063(n))+A201025(n+1)`
-/

namespace A192947.P7746443349168511410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (A064063 n).toNat + A201025 (n + 1)

end

end A192947.P7746443349168511410

/-!
# A192948: G.f. satisfies: A(x) = 1 + x*Sum_{n>=0} (A(x)^5 - 1)^n.

The programs for A192948, there is no canonical definition to state claims against.
-/

/-! ## A192948.P5115690771189812754

`A014682(A120597(n))-A247223(n)`
-/

namespace A192948.P5115690771189812754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A120597 n).toNat - A247223 n

end

end A192948.P5115690771189812754

/-!
# A192949: E.g.f. A(x) satisfies A(x) = 1 + x*Sum_{n>=0} (A(x)^2 - 1)^n/n!.

The programs for A192949, there is no canonical definition to state claims against.
-/

/-! ## A192949.P5584097480472979569

`A088462(∏[n²+1])`
-/

namespace A192949.P5584097480472979569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088462 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A192949.P5584097480472979569

/-!
# A192950: a(n) = A192942(n)/2.

The programs for A192950, there is no canonical definition to state claims against.
-/

/-! ## A192950.P10098918453730832300

`A192942(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A192950.P10098918453730832300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192942 n : ℚ) / 2

end

end A192950.P10098918453730832300

/-! ## A192950.P72011119205171050

`A014682(A192942(n))`
-/

namespace A192950.P72011119205171050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A192942 n).toNat

end

end A192950.P72011119205171050

/-! ## A192950.P11421103715562011234

`A273943(A000034(2*(n+1))*A192942(n))`
-/

namespace A192950.P11421103715562011234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A000034 (2 * (n + 1)) * A192942 n).toNat

end

end A192950.P11421103715562011234

/-!
# A192951: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192951, the canonical program `A192951.P17679009694418664798` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192951 has offset 0).

The definition of A192951 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192951.P6315493567582509463

`ogf((x+2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192951.P6315493567582509463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 2] [1, -3, 2, 1, -1] n

end

end A192951.P6315493567582509463

namespace A192951

/-- `ogf((x+2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P6315493567582509463.Spec : Prop :=
  ∀ n, P6315493567582509463.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6315493567582509463.correct : P6315493567582509463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P6315493567582509463.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P17679009694418664798

`A000285(n+2)-3*n-5`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192951

/-- `A000285(n+2)-3*n-5` -/
def P17679009694418664798.Spec : Prop :=
  ∀ n, P17679009694418664798.a n = A192951 n

theorem P17679009694418664798.correct : P17679009694418664798.Spec := by
  intro n
  simp only [A192951]

end A192951

/-! ## A192951.P16529204141110484750

`A000045(n+4)+2*A000045(n+2)-(3*n+5)`
-/

namespace A192951.P16529204141110484750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 2 * A000045 (n + 2) - (3 * n + 5 : ℤ)

end

end A192951.P16529204141110484750

namespace A192951

/-- `A000045(n+4)+2*A000045(n+2)-(3*n+5)` -/
def P16529204141110484750.Spec : Prop :=
  ∀ n, P16529204141110484750.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16529204141110484750.correct : P16529204141110484750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P16529204141110484750.a, A192951.P17679009694418664798.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P8513977007785532319

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=9`
-/

namespace A192951.P8513977007785532319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 9] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - a (n - 3) + a (n - 4)

end

end A192951.P8513977007785532319

namespace A192951

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P8513977007785532319.Spec : Prop :=
  ∀ n, P8513977007785532319.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8513977007785532319.correct : P8513977007785532319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P8513977007785532319.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P3904833184635752178

`∑[ogf((x+2x^3)/(1-2x+x^3))]`
-/

namespace A192951.P3904833184635752178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 2] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192951.P3904833184635752178

namespace A192951

/-- `∑[ogf((x+2x^3)/(1-2x+x^3))]` -/
def P3904833184635752178.Spec : Prop :=
  ∀ n, P3904833184635752178.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3904833184635752178.correct : P3904833184635752178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P3904833184635752178.f1, A192951.P3904833184635752178.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P2906739650511600482

`∑[a(n-1)+a(n-2)+3]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192951.P2906739650511600482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192951.P2906739650511600482

namespace A192951

/-- `∑[a(n-1)+a(n-2)+3]` -/
def P2906739650511600482.Spec : Prop :=
  ∀ n, (P2906739650511600482.a n : ℤ) = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2906739650511600482.correct : P2906739650511600482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P2906739650511600482.f1, A192951.P2906739650511600482.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P261530410276409880

`2*a(n-1)+3-a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192951.P261530410276409880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  2 * a (n - 1) + (3 - a (n - 3))

end

end A192951.P261530410276409880

namespace A192951

/-- `2*a(n-1)+3-a(n-3)` -/
def P261530410276409880.Spec : Prop :=
  ∀ n, P261530410276409880.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P261530410276409880.correct : P261530410276409880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P261530410276409880.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P18163975502340626837

`2*a(n-1)-(a(n-3)-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192951.P18163975502340626837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 3)

end

end A192951.P18163975502340626837

namespace A192951

/-- `2*a(n-1)-(a(n-3)-3)` -/
def P18163975502340626837.Spec : Prop :=
  ∀ n, P18163975502340626837.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18163975502340626837.correct : P18163975502340626837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P18163975502340626837.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P4213243020424241658

`2-∑[a(n-1)-(3-a(n-2))]` with `a(0)=2, a(1)=-1`
-/

namespace A192951.P4213243020424241658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -1] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192951.P4213243020424241658

namespace A192951

/-- `2-∑[a(n-1)-(3-a(n-2))]` -/
def P4213243020424241658.Spec : Prop :=
  ∀ n, P4213243020424241658.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213243020424241658.correct : P4213243020424241658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P4213243020424241658.f1, A192951.P4213243020424241658.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P16859208618609875431

`a(n-1)+a(n-1)+3-a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192951.P16859208618609875431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  a (n - 1) + (a (n - 1) + (3 - a (n - 3)))

end

end A192951.P16859208618609875431

namespace A192951

/-- `a(n-1)+a(n-1)+3-a(n-3)` -/
def P16859208618609875431.Spec : Prop :=
  ∀ n, P16859208618609875431.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16859208618609875431.correct : P16859208618609875431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P16859208618609875431.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P12317292713850682436

`3-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192951.P12317292713850682436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  3 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192951.P12317292713850682436

namespace A192951

/-- `3-(a(n-3)-a(n-1)-a(n-1))` -/
def P12317292713850682436.Spec : Prop :=
  ∀ n, P12317292713850682436.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12317292713850682436.correct : P12317292713850682436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P12317292713850682436.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P17967915810030687592

`A192981(n+1)-n`
-/

namespace A192951.P17967915810030687592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 (n + 1) - (n : ℤ)

end

end A192951.P17967915810030687592

namespace A192951

/-- `A192981(n+1)-n` -/
def P17967915810030687592.Spec : Prop :=
  ∀ n, P17967915810030687592.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17967915810030687592.correct : P17967915810030687592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P17967915810030687592.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A192981, A192981.P17637406634458714216.a]

end A192951

/-! ## A192951.P12982235081191586978

`∑[A022308(n)-2]+2`
-/

namespace A192951.P12982235081191586978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A192951.P12982235081191586978

namespace A192951

/-- `∑[A022308(n)-2]+2` -/
def P12982235081191586978.Spec : Prop :=
  ∀ n, P12982235081191586978.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12982235081191586978.correct : P12982235081191586978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P12982235081191586978.f1, A192951.P12982235081191586978.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A022308, A022308.P3901341239502445022.a]

end A192951

/-! ## A192951.P5526508539079293411

`∑[A000285(n)-3]+2`
-/

namespace A192951.P5526508539079293411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A192951.P5526508539079293411

namespace A192951

/-- `∑[A000285(n)-3]+2` -/
def P5526508539079293411.Spec : Prop :=
  ∀ n, P5526508539079293411.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5526508539079293411.correct : P5526508539079293411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P5526508539079293411.f1, A192951.P5526508539079293411.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a]

end A192951

/-! ## A192951.P15140977306523085768

`n²-n+A192982(n)`
-/

namespace A192951.P15140977306523085768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ) + A192982 n

end

end A192951.P15140977306523085768

namespace A192951

/-- `n²-n+A192982(n)` -/
def P15140977306523085768.Spec : Prop :=
  ∀ n, P15140977306523085768.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15140977306523085768.correct : P15140977306523085768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P15140977306523085768.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A192982, A192982.P12608139304124315547.a]

end A192951

/-! ## A192951.P14154149750900226324

`∑[n]+A192966(n)-n`
-/

namespace A192951.P14154149750900226324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A192966 n - (n : ℤ))

end

end A192951.P14154149750900226324

namespace A192951

/-- `∑[n]+A192966(n)-n` -/
def P14154149750900226324.Spec : Prop :=
  ∀ n, P14154149750900226324.a n = A192951 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14154149750900226324.correct : P14154149750900226324.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192951] [A192951.P14154149750900226324.f1, A192951.P14154149750900226324.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A192966, A192966.P5720599041917744151.a]

end A192951

/-! ## A192951.P10185686009289722127

`A030119(n+1)-Δ[n²]`
-/

namespace A192951.P10185686009289722127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A192951.P10185686009289722127

namespace A192951

/-- `A030119(n+1)-Δ[n²]` -/
def P10185686009289722127.Spec : Prop :=
  ∀ n, P10185686009289722127.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10185686009289722127.correct : P10185686009289722127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P10185686009289722127.f1, A192951.P10185686009289722127.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A030119, A030119.P11249973913337593535.a]

end A192951

/-! ## A192951.P16895326626296429551

`A171516(n+1)-(3*n+2)`
-/

namespace A192951.P16895326626296429551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 (n + 1) - (3 * n + 2 : ℤ)

end

end A192951.P16895326626296429551

namespace A192951

/-- `A171516(n+1)-(3*n+2)` -/
def P16895326626296429551.Spec : Prop :=
  ∀ n, P16895326626296429551.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16895326626296429551.correct : P16895326626296429551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P16895326626296429551.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A171516, A171516.P3433251004724366765.a]

end A192951

/-! ## A192951.P12164343245218494530

`A065220(n)+A001891(n)`
-/

namespace A192951.P12164343245218494530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 n + A001891 n

end

end A192951.P12164343245218494530

namespace A192951

/-- `A065220(n)+A001891(n)` -/
def P12164343245218494530.Spec : Prop :=
  ∀ n, P12164343245218494530.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12164343245218494530.correct : P12164343245218494530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P12164343245218494530.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A001891, A001891.P1203612219658713837.a, A065220, A065220.P6653459094866898540.a, A000045, A000045.P11838749114346432762.a]

end A192951

/-! ## A192951.P9442741647687081496

`A192966(n)+A161680(n)`
-/

namespace A192951.P9442741647687081496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192966 n + A161680 n

end

end A192951.P9442741647687081496

namespace A192951

/-- `A192966(n)+A161680(n)` -/
def P9442741647687081496.Spec : Prop :=
  ∀ n, P9442741647687081496.a n = A192951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9442741647687081496.correct : P9442741647687081496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192951] [A192951.P9442741647687081496.a, A192951.P17679009694418664798.a] [A000285, A000285.P4375140302630972773.a, A161680, A161680.P17206074215489759881.a, A192966, A192966.P5720599041917744151.a]

end A192951

/-!
# A192952: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192952, the canonical program `A192952.P9322582250482871052` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192952 has offset 0).

The definition of A192952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192952.P123479455698275595

`ogf((x-x^2+3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192952.P123479455698275595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 3] [1, -3, 2, 1, -1] n

end

end A192952.P123479455698275595

namespace A192952

/-- `ogf((x-x^2+3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P123479455698275595.Spec : Prop :=
  ∀ n, P123479455698275595.a n = A192952 n

/-- Found by the tactic `generating_function`. -/
theorem P123479455698275595.correct : P123479455698275595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192952, Nat.add_sub_cancel, A192952.P123479455698275595.a, A192952.P9322582250482871052.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192952

/-! ## A192952.P10552621183261548771

`4*A000045(n+2)-(3*n+4)`
-/

namespace A192952.P10552621183261548771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 2) - (3 * n + 4 : ℤ)

end

end A192952.P10552621183261548771

namespace A192952

/-- `4*A000045(n+2)-(3*n+4)` -/
def P10552621183261548771.Spec : Prop :=
  ∀ n, P10552621183261548771.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10552621183261548771.correct : P10552621183261548771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P10552621183261548771.a, A192952.P9322582250482871052.a] [A000045, A000045.P11838749114346432762.a]

end A192952

/-! ## A192952.P9322582250482871052

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192952

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P9322582250482871052.Spec : Prop :=
  ∀ n, P9322582250482871052.a n = A192952 n

theorem P9322582250482871052.correct : P9322582250482871052.Spec := by
  intro n
  simp only [A192952]

end A192952

/-! ## A192952.P6376421682046046230

`∑[3+a(n-2)+a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A192952.P6376421682046046230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  3 + (f1 (n - 2) + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192952.P6376421682046046230

namespace A192952

/-- `∑[3+a(n-2)+a(n-1)]` -/
def P6376421682046046230.Spec : Prop :=
  ∀ n, (P6376421682046046230.a n : ℤ) = A192952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6376421682046046230.correct : P6376421682046046230.Spec := by
  sequence_tactic Tactics.keepers_merged [A192952] [A192952.P6376421682046046230.f1, A192952.P6376421682046046230.a, A192952.P9322582250482871052.a] []

end A192952

/-! ## A192952.P11153837193428720019

`∑[2*a(n-1)-a(n-3)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=5`
-/

namespace A192952.P11153837193428720019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 5] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192952.P11153837193428720019

namespace A192952

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P11153837193428720019.Spec : Prop :=
  ∀ n, P11153837193428720019.a n = A192952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11153837193428720019.correct : P11153837193428720019.Spec := by
  sequence_tactic Tactics.keepers_merged [A192952] [A192952.P11153837193428720019.f1, A192952.P11153837193428720019.a, A192952.P9322582250482871052.a] []

end A192952

/-! ## A192952.P6896325574659490698

`3-∑[a(n-1)-(3-a(n-2))]` with `a(0)=3, a(1)=-1`
-/

namespace A192952.P6896325574659490698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, -1] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192952.P6896325574659490698

namespace A192952

/-- `3-∑[a(n-1)-(3-a(n-2))]` -/
def P6896325574659490698.Spec : Prop :=
  ∀ n, P6896325574659490698.a n = A192952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6896325574659490698.correct : P6896325574659490698.Spec := by
  sequence_tactic Tactics.keepers_merged [A192952] [A192952.P6896325574659490698.f1, A192952.P6896325574659490698.a, A192952.P9322582250482871052.a] []

end A192952

/-! ## A192952.P13956309542664253567

`a(n-1)+a(n-1)+3-a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192952.P13956309542664253567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (3 - a (n - 3)))

end

end A192952.P13956309542664253567

namespace A192952

/-- `a(n-1)+a(n-1)+3-a(n-3)` -/
def P13956309542664253567.Spec : Prop :=
  ∀ n, P13956309542664253567.a n = A192952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13956309542664253567.correct : P13956309542664253567.Spec := by
  sequence_tactic Tactics.keepers_merged [A192952] [A192952.P13956309542664253567.a, A192952.P9322582250482871052.a] []

end A192952

/-! ## A192952.P14392288499631008867

`3-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192952.P14392288499631008867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  3 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192952.P14392288499631008867

namespace A192952

/-- `3-(a(n-3)-a(n-1)-a(n-1))` -/
def P14392288499631008867.Spec : Prop :=
  ∀ n, P14392288499631008867.a n = A192952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14392288499631008867.correct : P14392288499631008867.Spec := by
  sequence_tactic Tactics.keepers_merged [A192952] [A192952.P14392288499631008867.a, A192952.P9322582250482871052.a] []

end A192952

/-! ## A192952.P4627378804800258250

`2*A104161(n)-n`
-/

namespace A192952.P4627378804800258250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104161 n - (n : ℤ)

end

end A192952.P4627378804800258250

namespace A192952

/-- `2*A104161(n)-n` -/
def P4627378804800258250.Spec : Prop :=
  ∀ n, P4627378804800258250.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4627378804800258250.correct : P4627378804800258250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P4627378804800258250.a, A192952.P9322582250482871052.a] [A104161, A104161.P5632195011433953415.a]

end A192952

/-! ## A192952.P12504168647761396809

`A022406(n)-3*(n+1)`
-/

namespace A192952.P12504168647761396809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022406 n - (3 * (n + 1) : ℤ)

end

end A192952.P12504168647761396809

namespace A192952

/-- `A022406(n)-3*(n+1)` -/
def P12504168647761396809.Spec : Prop :=
  ∀ n, P12504168647761396809.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12504168647761396809.correct : P12504168647761396809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P12504168647761396809.a, A192952.P9322582250482871052.a] [A022406, A022406.P2105456868625626518.a]

end A192952

/-! ## A192952.P10957053777310265690

`2*A131269(n)-(n+2)`
-/

namespace A192952.P10957053777310265690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131269 n - (n + 2 : ℤ)

end

end A192952.P10957053777310265690

namespace A192952

/-- `2*A131269(n)-(n+2)` -/
def P10957053777310265690.Spec : Prop :=
  ∀ n, P10957053777310265690.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10957053777310265690.correct : P10957053777310265690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P10957053777310265690.a, A192952.P9322582250482871052.a] [A131269, A131269.P8359004647041134044.a]

end A192952

/-! ## A192952.P15674382793118186047

`A192746(n)-(3*n+1)`
-/

namespace A192952.P15674382793118186047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192746 n - (3 * n + 1 : ℤ)

end

end A192952.P15674382793118186047

namespace A192952

/-- `A192746(n)-(3*n+1)` -/
def P15674382793118186047.Spec : Prop :=
  ∀ n, P15674382793118186047.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15674382793118186047.correct : P15674382793118186047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P15674382793118186047.a, A192952.P9322582250482871052.a] [A192746, A192746.P8587307315356507195.a]

end A192952

/-! ## A192952.P308641815976142495

`∑[4*A000045(n)]-3*n`
-/

namespace A192952.P308641815976142495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (3 * n : ℤ)

end

end A192952.P308641815976142495

namespace A192952

/-- `∑[4*A000045(n)]-3*n` -/
def P308641815976142495.Spec : Prop :=
  ∀ n, P308641815976142495.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P308641815976142495.correct : P308641815976142495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P308641815976142495.f1, A192952.P308641815976142495.a, A192952.P9322582250482871052.a] [A000045, A000045.P11838749114346432762.a]

end A192952

/-! ## A192952.P10752589965952764866

`A022403(n+1)-3*(n+1)`
-/

namespace A192952.P10752589965952764866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022403 (n + 1) - (3 * (n + 1) : ℤ)

end

end A192952.P10752589965952764866

namespace A192952

/-- `A022403(n+1)-3*(n+1)` -/
def P10752589965952764866.Spec : Prop :=
  ∀ n, P10752589965952764866.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10752589965952764866.correct : P10752589965952764866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P10752589965952764866.a, A192952.P9322582250482871052.a] [A022403, A022403.P9976567656786197575.a]

end A192952

/-! ## A192952.P12757609221488478015

`A355288(n+1)-3*(n+1)`
-/

namespace A192952.P12757609221488478015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355288 (n + 1) - (3 * (n + 1) : ℤ)

end

end A192952.P12757609221488478015

namespace A192952

/-- `A355288(n+1)-3*(n+1)` -/
def P12757609221488478015.Spec : Prop :=
  ∀ n, P12757609221488478015.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12757609221488478015.correct : P12757609221488478015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P12757609221488478015.a, A192952.P9322582250482871052.a] [A355288, A355288.P3029370886923641980.a]

end A192952

/-! ## A192952.P6906726538235163294

`4*∑[A001611(n)-1]+1-Δ[n²]-n`
-/

namespace A192952.P6906726538235163294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) - (n : ℤ)

end

end A192952.P6906726538235163294

namespace A192952

/-- `4*∑[A001611(n)-1]+1-Δ[n²]-n` -/
def P6906726538235163294.Spec : Prop :=
  ∀ n, P6906726538235163294.a n = A192952 n

end A192952

/-! ## A192952.P230981724595651188

`A020712(n)-A037141(n)`
-/

namespace A192952.P230981724595651188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 n - A037141 n

end

end A192952.P230981724595651188

namespace A192952

/-- `A020712(n)-A037141(n)` -/
def P230981724595651188.Spec : Prop :=
  ∀ n, P230981724595651188.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P230981724595651188.correct : P230981724595651188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P230981724595651188.a, A192952.P9322582250482871052.a] [A020712, A020712.P17792486667251270204.a, A037141, A037141.P16849334896881435502.a]

end A192952

/-! ## A192952.P1617327314942861138

`A020732(n)+1-A037141(n)`
-/

namespace A192952.P1617327314942861138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020732 n + (1 - A037141 n)

end

end A192952.P1617327314942861138

namespace A192952

/-- `A020732(n)+1-A037141(n)` -/
def P1617327314942861138.Spec : Prop :=
  ∀ n, P1617327314942861138.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1617327314942861138.correct : P1617327314942861138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P1617327314942861138.a, A192952.P9322582250482871052.a] [A020732, A020732.P12035922063334694078.a, A037141, A037141.P16849334896881435502.a]

end A192952

/-! ## A192952.P8526795991012178999

`A131300(n)+A065220(n+2)`
-/

namespace A192952.P8526795991012178999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131300 n + A065220 (n + 2)

end

end A192952.P8526795991012178999

namespace A192952

/-- `A131300(n)+A065220(n+2)` -/
def P8526795991012178999.Spec : Prop :=
  ∀ n, P8526795991012178999.a n = A192952 n

end A192952

/-! ## A192952.P4077336891195117548

`A192761(n)+A210673(n)-n`
-/

namespace A192952.P4077336891195117548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + (A210673 n - (n : ℤ))

end

end A192952.P4077336891195117548

namespace A192952

/-- `A192761(n)+A210673(n)-n` -/
def P4077336891195117548.Spec : Prop :=
  ∀ n, P4077336891195117548.a n = A192952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4077336891195117548.correct : P4077336891195117548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192952] [A192952.P4077336891195117548.a, A192952.P9322582250482871052.a] [A192761, A192761.P3688288370924065045.a, A210673, A210673.P16713211653767744176.a]

end A192952

/-!
# A192953: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192953, the canonical program `A192953.P17417309066290700007` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192953 has offset 0).

The definition of A192953 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192953.P17469140060572413213

`ogf((x-x^2+2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192953.P17469140060572413213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 2] [1, -3, 2, 1, -1] n

end

end A192953.P17469140060572413213

namespace A192953

/-- `ogf((x-x^2+2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P17469140060572413213.Spec : Prop :=
  ∀ n, P17469140060572413213.a n = A192953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17469140060572413213.correct : P17469140060572413213.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192953, Nat.add_sub_cancel, A192953.P17469140060572413213.a, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -1, 2] [1, -3, 2, 1, -1] [1] [1, -3, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192953

/-! ## A192953.P17417309066290700007

`A131300(n)-1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192953

/-- `A131300(n)-1` -/
def P17417309066290700007.Spec : Prop :=
  ∀ n, P17417309066290700007.a n = A192953 n

theorem P17417309066290700007.correct : P17417309066290700007.Spec := by
  intro n
  simp only [A192953]

end A192953

/-! ## A192953.P5413476724048036265

`3*A000045(n+2)-(2*n+3)`
-/

namespace A192953.P5413476724048036265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 (n + 2) - (2 * n + 3 : ℤ)

end

end A192953.P5413476724048036265

namespace A192953

/-- `3*A000045(n+2)-(2*n+3)` -/
def P5413476724048036265.Spec : Prop :=
  ∀ n, P5413476724048036265.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5413476724048036265.correct : P5413476724048036265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P5413476724048036265.a, A192953.P17417309066290700007.a] [A000045, A000045.P11838749114346432762.a, A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P3170865189854318015

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6`
-/

namespace A192953.P3170865189854318015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 6] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - a (n - 3) + a (n - 4)

end

end A192953.P3170865189854318015

namespace A192953

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P3170865189854318015.Spec : Prop :=
  ∀ n, P3170865189854318015.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3170865189854318015.correct : P3170865189854318015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P3170865189854318015.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P16375790856720513722

`∑[2+a(n-1)+a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A192953.P16375790856720513722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  2 + f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192953.P16375790856720513722

namespace A192953

/-- `∑[2+a(n-1)+a(n-2)]` -/
def P16375790856720513722.Spec : Prop :=
  ∀ n, (P16375790856720513722.a n : ℤ) = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16375790856720513722.correct : P16375790856720513722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P16375790856720513722.f1, A192953.P16375790856720513722.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P11812698498215639864

`2*(a(n-1)+1)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192953.P11812698498215639864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  2 * (a (n - 1) + 1) - a (n - 3)

end

end A192953.P11812698498215639864

namespace A192953

/-- `2*(a(n-1)+1)-a(n-3)` -/
def P11812698498215639864.Spec : Prop :=
  ∀ n, P11812698498215639864.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11812698498215639864.correct : P11812698498215639864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P11812698498215639864.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P1896543165259149438

`2*a(n-1)-(a(n-3)-2)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192953.P1896543165259149438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 2)

end

end A192953.P1896543165259149438

namespace A192953

/-- `2*a(n-1)-(a(n-3)-2)` -/
def P1896543165259149438.Spec : Prop :=
  ∀ n, P1896543165259149438.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1896543165259149438.correct : P1896543165259149438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P1896543165259149438.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P695077275665989546

`2-∑[a(n-1)-(2-a(n-2))]` with `a(0)=2, a(1)=-1`
-/

namespace A192953.P695077275665989546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -1] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192953.P695077275665989546

namespace A192953

/-- `2-∑[a(n-1)-(2-a(n-2))]` -/
def P695077275665989546.Spec : Prop :=
  ∀ n, P695077275665989546.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P695077275665989546.correct : P695077275665989546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P695077275665989546.f1, A192953.P695077275665989546.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P12178661642359995599

`a(n-1)-3+a(n-2)+n+n` with `a(0)=0, a(1)=1`
-/

namespace A192953.P12178661642359995599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - 3 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A192953.P12178661642359995599

namespace A192953

/-- `a(n-1)-3+a(n-2)+n+n` -/
def P12178661642359995599.Spec : Prop :=
  ∀ n, P12178661642359995599.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12178661642359995599.correct : P12178661642359995599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P12178661642359995599.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P18155027913227370178

`a(n-1)-(3-a(n-2)-n-n)` with `a(0)=0, a(1)=1`
-/

namespace A192953.P18155027913227370178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - (3 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A192953.P18155027913227370178

namespace A192953

/-- `a(n-1)-(3-a(n-2)-n-n)` -/
def P18155027913227370178.Spec : Prop :=
  ∀ n, P18155027913227370178.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18155027913227370178.correct : P18155027913227370178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P18155027913227370178.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P8902117589255654335

`A192967(n+1)-n`
-/

namespace A192953.P8902117589255654335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 (n + 1) - (n : ℤ)

end

end A192953.P8902117589255654335

namespace A192953

/-- `A192967(n+1)-n` -/
def P8902117589255654335.Spec : Prop :=
  ∀ n, P8902117589255654335.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8902117589255654335.correct : P8902117589255654335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P8902117589255654335.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a, A192967, A192967.P321848668491388483.a]

end A192953

/-! ## A192953.P4735033779163688146

`∑[A097135(n)-2]+1`
-/

namespace A192953.P4735033779163688146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192953.P4735033779163688146

namespace A192953

/-- `∑[A097135(n)-2]+1` -/
def P4735033779163688146.Spec : Prop :=
  ∀ n, P4735033779163688146.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4735033779163688146.correct : P4735033779163688146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P4735033779163688146.f1, A192953.P4735033779163688146.a, A192953.P17417309066290700007.a] [A097135, A097135.P5878186799918296249.a, A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P2653083410525810941

`∑[A022086(n)-2]+2`
-/

namespace A192953.P2653083410525810941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A192953.P2653083410525810941

namespace A192953

/-- `∑[A022086(n)-2]+2` -/
def P2653083410525810941.Spec : Prop :=
  ∀ n, P2653083410525810941.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2653083410525810941.correct : P2653083410525810941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P2653083410525810941.f1, A192953.P2653083410525810941.a, A192953.P17417309066290700007.a] [A022086, A022086.P12032342305681498850.a, A131300, A131300.P17416951020822195630.a, A187893, A187893.P11336405958645449488.a]

end A192953

/-! ## A192953.P13722065745222077067

`∑[n]+A192968(n)-n`
-/

namespace A192953.P13722065745222077067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A192968 n - (n : ℤ))

end

end A192953.P13722065745222077067

namespace A192953

/-- `∑[n]+A192968(n)-n` -/
def P13722065745222077067.Spec : Prop :=
  ∀ n, P13722065745222077067.a n = A192953 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13722065745222077067.correct : P13722065745222077067.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192953] [A192953.P13722065745222077067.f1, A192953.P13722065745222077067.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a, A192968, A192968.P10843956129552738578.a]

end A192953

/-! ## A192953.P17686417446317801986

`A036999(n)-2*(n+3)`
-/

namespace A192953.P17686417446317801986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036999 n - (2 * (n + 3) : ℤ)

end

end A192953.P17686417446317801986

namespace A192953

/-- `A036999(n)-2*(n+3)` -/
def P17686417446317801986.Spec : Prop :=
  ∀ n, P17686417446317801986.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17686417446317801986.correct : P17686417446317801986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P17686417446317801986.a, A192953.P17417309066290700007.a] [A036999, A036999.P2198827071262309820.a, A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P5216793680576885784

`A111314(n+1)-Δ[n²]`
-/

namespace A192953.P5216793680576885784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A192953.P5216793680576885784

namespace A192953

/-- `A111314(n+1)-Δ[n²]` -/
def P5216793680576885784.Spec : Prop :=
  ∀ n, P5216793680576885784.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5216793680576885784.correct : P5216793680576885784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P5216793680576885784.f1, A192953.P5216793680576885784.a, A192953.P17417309066290700007.a] [A111314, A111314.P12517068158908780936.a, A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P1990216064272740218

`∑[3*A000045(n)]-2*n`
-/

namespace A192953.P1990216064272740218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (2 * n : ℤ)

end

end A192953.P1990216064272740218

namespace A192953

/-- `∑[3*A000045(n)]-2*n` -/
def P1990216064272740218.Spec : Prop :=
  ∀ n, P1990216064272740218.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1990216064272740218.correct : P1990216064272740218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P1990216064272740218.f1, A192953.P1990216064272740218.a, A192953.P17417309066290700007.a] [A000045, A000045.P11838749114346432762.a, A131300, A131300.P17416951020822195630.a]

end A192953

/-! ## A192953.P17629359683227330720

`A377628(n+1)-2*(n+1)`
-/

namespace A192953.P17629359683227330720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377628 (n + 1) - (2 * (n + 1) : ℤ)

end

end A192953.P17629359683227330720

namespace A192953

/-- `A377628(n+1)-2*(n+1)` -/
def P17629359683227330720.Spec : Prop :=
  ∀ n, P17629359683227330720.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17629359683227330720.correct : P17629359683227330720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P17629359683227330720.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a, A377628, A377628.P5901676351159437754.a]

end A192953

/-! ## A192953.P18362202355405135458

`A065220(n)+A001924(n)`
-/

namespace A192953.P18362202355405135458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 n + A001924 n

end

end A192953.P18362202355405135458

namespace A192953

/-- `A065220(n)+A001924(n)` -/
def P18362202355405135458.Spec : Prop :=
  ∀ n, P18362202355405135458.a n = A192953 n

end A192953

/-! ## A192953.P18422776129101359752

`A192968(n)+A161680(n)`
-/

namespace A192953.P18422776129101359752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192968 n + A161680 n

end

end A192953.P18422776129101359752

namespace A192953

/-- `A192968(n)+A161680(n)` -/
def P18422776129101359752.Spec : Prop :=
  ∀ n, P18422776129101359752.a n = A192953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18422776129101359752.correct : P18422776129101359752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192953] [A192953.P18422776129101359752.a, A192953.P17417309066290700007.a] [A131300, A131300.P17416951020822195630.a, A161680, A161680.P17206074215489759881.a, A192968, A192968.P10843956129552738578.a]

end A192953

/-!
# A192954: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192954, the canonical program `A192954.P6151483265708356681` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192954 has offset 0).

The definition of A192954 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192954.P11400117487970374450

`ogf((1-2x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192954.P11400117487970374450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4, -1] [1, -3, 2, 1, -1] n

end

end A192954.P11400117487970374450

namespace A192954

/-- `ogf((1-2x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P11400117487970374450.Spec : Prop :=
  ∀ n, P11400117487970374450.a n = A192954 n

/-- Found by the tactic `generating_function`. -/
theorem P11400117487970374450.correct : P11400117487970374450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192954, Nat.add_sub_cancel, A192954.P11400117487970374450.a, A192954.P6151483265708356681.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192954

/-! ## A192954.P7889872001121261630

`2*A000032(n+2)-(2*n+5)`
-/

namespace A192954.P7889872001121261630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 2) - (2 * n + 5 : ℤ)

end

end A192954.P7889872001121261630

namespace A192954

/-- `2*A000032(n+2)-(2*n+5)` -/
def P7889872001121261630.Spec : Prop :=
  ∀ n, P7889872001121261630.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7889872001121261630.correct : P7889872001121261630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P7889872001121261630.a, A192954.P6151483265708356681.a] [A000032, A000032.P8352177345629330861.a]

end A192954

/-! ## A192954.P9867887941502384857

`2*(A000045(n+3)+A000045(n+1))-(2*n+5)`
-/

namespace A192954.P9867887941502384857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 (n + 3) + A000045 (n + 1)) - (2 * n + 5 : ℤ)

end

end A192954.P9867887941502384857

namespace A192954

/-- `2*(A000045(n+3)+A000045(n+1))-(2*n+5)` -/
def P9867887941502384857.Spec : Prop :=
  ∀ n, P9867887941502384857.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9867887941502384857.correct : P9867887941502384857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P9867887941502384857.a, A192954.P6151483265708356681.a] [A000045, A000045.P11838749114346432762.a]

end A192954

/-! ## A192954.P6151483265708356681

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=11`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192954

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P6151483265708356681.Spec : Prop :=
  ∀ n, P6151483265708356681.a n = A192954 n

theorem P6151483265708356681.correct : P6151483265708356681.Spec := by
  intro n
  simp only [A192954]

end A192954

/-! ## A192954.P260350947666833927

`∑[a(n-1)+a(n-2)+2]` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A192954.P260350947666833927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192954.P260350947666833927

namespace A192954

/-- `∑[a(n-1)+a(n-2)+2]` -/
def P260350947666833927.Spec : Prop :=
  ∀ n, (P260350947666833927.a n : ℤ) = A192954 n

/-- Found by the tactic `keepers_merged`. -/
theorem P260350947666833927.correct : P260350947666833927.Spec := by
  sequence_tactic Tactics.keepers_merged [A192954] [A192954.P260350947666833927.f1, A192954.P260350947666833927.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P16234264679230766923

`n-∑[a(n-1)-(3-a(n-2))]` with `a(0)=-1, a(1)=1`
-/

namespace A192954.P16234264679230766923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192954.P16234264679230766923

namespace A192954

/-- `n-∑[a(n-1)-(3-a(n-2))]` -/
def P16234264679230766923.Spec : Prop :=
  ∀ n, P16234264679230766923.a n = A192954 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16234264679230766923.correct : P16234264679230766923.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192954] [A192954.P16234264679230766923.f1, A192954.P16234264679230766923.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P6515334800276412311

`2*n-1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A192954.P6515334800276412311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 * n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A192954.P6515334800276412311

namespace A192954

/-- `2*n-1+a(n-1)+a(n-2)` -/
def P6515334800276412311.Spec : Prop :=
  ∀ n, P6515334800276412311.a n = A192954 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6515334800276412311.correct : P6515334800276412311.Spec := by
  sequence_tactic Tactics.keepers_merged [A192954] [A192954.P6515334800276412311.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P9918595057109833941

`2*n-(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A192954.P9918595057109833941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 * n : ℤ) - (1 - a (n - 1) - a (n - 2))

end

end A192954.P9918595057109833941

namespace A192954

/-- `2*n-(1-a(n-1)-a(n-2))` -/
def P9918595057109833941.Spec : Prop :=
  ∀ n, P9918595057109833941.a n = A192954 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9918595057109833941.correct : P9918595057109833941.Spec := by
  sequence_tactic Tactics.keepers_merged [A192954] [A192954.P9918595057109833941.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P15566665285675956285

`n-1+a(n-1)+a(n-2)+n` with `a(0)=1, a(1)=1`
-/

namespace A192954.P15566665285675956285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) - 1 + (a (n - 1) + (a (n - 2) + (n : ℤ)))

end

end A192954.P15566665285675956285

namespace A192954

/-- `n-1+a(n-1)+a(n-2)+n` -/
def P15566665285675956285.Spec : Prop :=
  ∀ n, P15566665285675956285.a n = A192954 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15566665285675956285.correct : P15566665285675956285.Spec := by
  sequence_tactic Tactics.keepers_merged [A192954] [A192954.P15566665285675956285.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P3742676537666642207

`n-(1-a(n-1)-a(n-2)-n)` with `a(0)=1, a(1)=1`
-/

namespace A192954.P3742676537666642207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 2) - (n : ℤ))

end

end A192954.P3742676537666642207

namespace A192954

/-- `n-(1-a(n-1)-a(n-2)-n)` -/
def P3742676537666642207.Spec : Prop :=
  ∀ n, P3742676537666642207.a n = A192954 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3742676537666642207.correct : P3742676537666642207.Spec := by
  sequence_tactic Tactics.keepers_merged [A192954] [A192954.P3742676537666642207.a, A192954.P6151483265708356681.a] []

end A192954

/-! ## A192954.P342069486962644161

`A210728(n)-n`
-/

namespace A192954.P342069486962644161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n - (n : ℤ)

end

end A192954.P342069486962644161

namespace A192954

/-- `A210728(n)-n` -/
def P342069486962644161.Spec : Prop :=
  ∀ n, P342069486962644161.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P342069486962644161.correct : P342069486962644161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P342069486962644161.a, A192954.P6151483265708356681.a] [A210728, A210728.P6040219847845149419.a]

end A192954

/-! ## A192954.P10725576833487969706

`A193044(n)+∑[n]`
-/

namespace A192954.P10725576833487969706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192954.P10725576833487969706

namespace A192954

/-- `A193044(n)+∑[n]` -/
def P10725576833487969706.Spec : Prop :=
  ∀ n, P10725576833487969706.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10725576833487969706.correct : P10725576833487969706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P10725576833487969706.f1, A192954.P10725576833487969706.a, A192954.P6151483265708356681.a] [A193044, A193044.P17935013301325074945.a]

end A192954

/-! ## A192954.P7760483852925273075

`A192762(n)+1-n`
-/

namespace A192954.P7760483852925273075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n + (1 - (n : ℤ))

end

end A192954.P7760483852925273075

namespace A192954

/-- `A192762(n)+1-n` -/
def P7760483852925273075.Spec : Prop :=
  ∀ n, P7760483852925273075.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7760483852925273075.correct : P7760483852925273075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P7760483852925273075.a, A192954.P6151483265708356681.a] [A192762, A192762.P11696652505136177306.a]

end A192954

/-! ## A192954.P2142537300939306668

`2*A066982(n+1)-1`
-/

namespace A192954.P2142537300939306668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066982 (n + 1) - 1

end

end A192954.P2142537300939306668

namespace A192954

/-- `2*A066982(n+1)-1` -/
def P2142537300939306668.Spec : Prop :=
  ∀ n, P2142537300939306668.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2142537300939306668.correct : P2142537300939306668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P2142537300939306668.a, A192954.P6151483265708356681.a] [A066982, A066982.P5304761987955669287.a, A000032, A000032.P8352177345629330861.a]

end A192954

/-! ## A192954.P4658122194928247938

`A179991(n+1)-(n+1)`
-/

namespace A192954.P4658122194928247938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179991 (n + 1) - (n + 1 : ℤ)

end

end A192954.P4658122194928247938

namespace A192954

/-- `A179991(n+1)-(n+1)` -/
def P4658122194928247938.Spec : Prop :=
  ∀ n, P4658122194928247938.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4658122194928247938.correct : P4658122194928247938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P4658122194928247938.a, A192954.P6151483265708356681.a] [A179991, A179991.P7533001981995731436.a]

end A192954

/-! ## A192954.P7126413432964527688

`∑[2*(A000032(n)-1)]-1`
-/

namespace A192954.P7126413432964527688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000032 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192954.P7126413432964527688

namespace A192954

/-- `∑[2*(A000032(n)-1)]-1` -/
def P7126413432964527688.Spec : Prop :=
  ∀ n, P7126413432964527688.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7126413432964527688.correct : P7126413432964527688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P7126413432964527688.f1, A192954.P7126413432964527688.a, A192954.P6151483265708356681.a] [A000032, A000032.P8352177345629330861.a]

end A192954

/-! ## A192954.P3944441376469353347

`A168674(n+1)-(2*n+3)`
-/

namespace A192954.P3944441376469353347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 (n + 1) - (2 * n + 3 : ℤ)

end

end A192954.P3944441376469353347

namespace A192954

/-- `A168674(n+1)-(2*n+3)` -/
def P3944441376469353347.Spec : Prop :=
  ∀ n, P3944441376469353347.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3944441376469353347.correct : P3944441376469353347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P3944441376469353347.a, A192954.P6151483265708356681.a] [A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A192954

/-! ## A192954.P6971794435098767079

`2*(A000032(n+2)-n)-5`
-/

namespace A192954.P6971794435098767079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000032 (n + 2) - (n : ℤ)) - 5

end

end A192954.P6971794435098767079

namespace A192954

/-- `2*(A000032(n+2)-n)-5` -/
def P6971794435098767079.Spec : Prop :=
  ∀ n, P6971794435098767079.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6971794435098767079.correct : P6971794435098767079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P6971794435098767079.a, A192954.P6151483265708356681.a] [A000032, A000032.P8352177345629330861.a]

end A192954

/-! ## A192954.P3987827717179109610

`A192956(n)+A000045(n)`
-/

namespace A192954.P3987827717179109610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A000045 n

end

end A192954.P3987827717179109610

namespace A192954

/-- `A192956(n)+A000045(n)` -/
def P3987827717179109610.Spec : Prop :=
  ∀ n, P3987827717179109610.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3987827717179109610.correct : P3987827717179109610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P3987827717179109610.a, A192954.P6151483265708356681.a] [A000045, A000045.P11838749114346432762.a, A192956, A192956.P5250262210065637541.a]

end A192954

/-! ## A192954.P12886143449019577073

`A192967(n)+A001924(n)`
-/

namespace A192954.P12886143449019577073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 n + A001924 n

end

end A192954.P12886143449019577073

namespace A192954

/-- `A192967(n)+A001924(n)` -/
def P12886143449019577073.Spec : Prop :=
  ∀ n, P12886143449019577073.a n = A192954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12886143449019577073.correct : P12886143449019577073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192954] [A192954.P12886143449019577073.a, A192954.P6151483265708356681.a] [A001924, A001924.P6748893244149044388.a, A192967, A192967.P321848668491388483.a]

end A192954

/-!
# A192955: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192955, the canonical program `A192955.P1552245814087774324` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192955 has offset 0).

The definition of A192955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192955.P6684189729992055576

`2*A000032(n+3)-(n²+4*n+8)`
-/

namespace A192955.P6684189729992055576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 3) - (n ^ 2 + 4 * n + 8 : ℤ)

end

end A192955.P6684189729992055576

namespace A192955

/-- `2*A000032(n+3)-(n²+4*n+8)` -/
def P6684189729992055576.Spec : Prop :=
  ∀ n, P6684189729992055576.a n = A192955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6684189729992055576.correct : P6684189729992055576.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192955] [A192955.P6684189729992055576.a, A192955.P1552245814087774324.a] [A000032, A000032.P8352177345629330861.a]

end A192955

/-! ## A192955.P3316733699432583878

`2*(A000045(n+4)+A000045(n+2))-(n²+4*n+8)`
-/

namespace A192955.P3316733699432583878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 (n + 4) + A000045 (n + 2)) - (n ^ 2 + 4 * n + 8 : ℤ)

end

end A192955.P3316733699432583878

namespace A192955

/-- `2*(A000045(n+4)+A000045(n+2))-(n²+4*n+8)` -/
def P3316733699432583878.Spec : Prop :=
  ∀ n, P3316733699432583878.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3316733699432583878.correct : P3316733699432583878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P3316733699432583878.a, A192955.P1552245814087774324.a] [A000045, A000045.P11838749114346432762.a]

end A192955

/-! ## A192955.P1382723639884896276

`ogf((x-2x^2+4x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192955.P1382723639884896276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 4, -1] [1, -4, 5, -1, -2, 1] n

end

end A192955.P1382723639884896276

namespace A192955

/-- `ogf((x-2x^2+4x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P1382723639884896276.Spec : Prop :=
  ∀ n, P1382723639884896276.a n = A192955 n

/-- Found by the tactic `generating_function`. -/
theorem P1382723639884896276.correct : P1382723639884896276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192955, Nat.add_sub_cancel, A192955.P1382723639884896276.a, A192955.P1552245814087774324.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192955

/-! ## A192955.P1552245814087774324

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(4)=18`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192955

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P1552245814087774324.Spec : Prop :=
  ∀ n, P1552245814087774324.a n = A192955 n

theorem P1552245814087774324.correct : P1552245814087774324.Spec := by
  intro n
  simp only [A192955]

end A192955

/-! ## A192955.P359806741362178710

`(1-n)²+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192955.P359806741362178710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2))

end

end A192955.P359806741362178710

namespace A192955

/-- `(1-n)²+a(n-1)+a(n-2)` -/
def P359806741362178710.Spec : Prop :=
  ∀ n, P359806741362178710.a n = A192955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P359806741362178710.correct : P359806741362178710.Spec := by
  sequence_tactic Tactics.keepers_merged [A192955] [A192955.P359806741362178710.a, A192955.P1552245814087774324.a] []

end A192955

/-! ## A192955.P13153771016147995806

`∑[∑[a(n-1)+a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=4`
-/

namespace A192955.P13153771016147995806
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 4] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192955.P13153771016147995806

namespace A192955

/-- `∑[∑[a(n-1)+a(n-2)+2]]` -/
def P13153771016147995806.Spec : Prop :=
  ∀ n, (P13153771016147995806.a n : ℤ) = A192955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13153771016147995806.correct : P13153771016147995806.Spec := by
  sequence_tactic Tactics.keepers_merged [A192955] [A192955.P13153771016147995806.f2, A192955.P13153771016147995806.f1, A192955.P13153771016147995806.a, A192955.P1552245814087774324.a] []

end A192955

/-! ## A192955.P12953302605979406109

`a(n-1)+a(n-2)+n*(n-2)+1` with `a(0)=0, a(1)=1`
-/

namespace A192955.P12953302605979406109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (n : ℤ) * ((n : ℤ) - 2)) + 1

end

end A192955.P12953302605979406109

namespace A192955

/-- `a(n-1)+a(n-2)+n*(n-2)+1` -/
def P12953302605979406109.Spec : Prop :=
  ∀ n, P12953302605979406109.a n = A192955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12953302605979406109.correct : P12953302605979406109.Spec := by
  sequence_tactic Tactics.keepers_merged [A192955] [A192955.P12953302605979406109.a, A192955.P1552245814087774324.a] []

end A192955

/-! ## A192955.P8379029116918389819

`A193044(n+1)-∑[n]`
-/

namespace A192955.P8379029116918389819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192955.P8379029116918389819

namespace A192955

/-- `A193044(n+1)-∑[n]` -/
def P8379029116918389819.Spec : Prop :=
  ∀ n, P8379029116918389819.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8379029116918389819.correct : P8379029116918389819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P8379029116918389819.f1, A192955.P8379029116918389819.a, A192955.P1552245814087774324.a] [A193044, A193044.P17935013301325074945.a]

end A192955

/-! ## A192955.P6778154255058881541

`A192954(n+1)-(n+1)²`
-/

namespace A192955.P6778154255058881541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A192955.P6778154255058881541

namespace A192955

/-- `A192954(n+1)-(n+1)²` -/
def P6778154255058881541.Spec : Prop :=
  ∀ n, P6778154255058881541.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6778154255058881541.correct : P6778154255058881541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P6778154255058881541.a, A192955.P1552245814087774324.a] [A192954, A192954.P6151483265708356681.a]

end A192955

/-! ## A192955.P15725697837375156084

`A210728(n+1)-(n+1)*(n+2)`
-/

namespace A192955.P15725697837375156084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 (n + 1) - ((n + 1) * (n + 2) : ℤ)

end

end A192955.P15725697837375156084

namespace A192955

/-- `A210728(n+1)-(n+1)*(n+2)` -/
def P15725697837375156084.Spec : Prop :=
  ∀ n, P15725697837375156084.a n = A192955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15725697837375156084.correct : P15725697837375156084.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192955] [A192955.P15725697837375156084.a, A192955.P1552245814087774324.a] [A210728, A210728.P6040219847845149419.a]

end A192955

/-! ## A192955.P13664090538460258127

`2*(A000032(n+3)-2)-(n+2)²`
-/

namespace A192955.P13664090538460258127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000032 (n + 3) - 2) - ((n + 2) ^ 2 : ℤ)

end

end A192955.P13664090538460258127

namespace A192955

/-- `2*(A000032(n+3)-2)-(n+2)²` -/
def P13664090538460258127.Spec : Prop :=
  ∀ n, P13664090538460258127.a n = A192955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13664090538460258127.correct : P13664090538460258127.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192955] [A192955.P13664090538460258127.a, A192955.P1552245814087774324.a] [A000032, A000032.P8352177345629330861.a]

end A192955

/-! ## A192955.P9262611108741288946

`∑[2*(A000032(n+1)-(n+1))]-n`
-/

namespace A192955.P9262611108741288946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000032 (n + 1) - (n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192955.P9262611108741288946

namespace A192955

/-- `∑[2*(A000032(n+1)-(n+1))]-n` -/
def P9262611108741288946.Spec : Prop :=
  ∀ n, P9262611108741288946.a n = A192955 n

end A192955

/-! ## A192955.P13292258200762727045

`A163250(n)+A000045(n)`
-/

namespace A192955.P13292258200762727045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n + A000045 n

end

end A192955.P13292258200762727045

namespace A192955

/-- `A163250(n)+A000045(n)` -/
def P13292258200762727045.Spec : Prop :=
  ∀ n, P13292258200762727045.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13292258200762727045.correct : P13292258200762727045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P13292258200762727045.a, A192955.P1552245814087774324.a] [A000045, A000045.P11838749114346432762.a, A163250, A163250.P709852108617925705.a]

end A192955

/-! ## A192955.P6511958283826351059

`A192957(n)+A000071(n+1)`
-/

namespace A192955.P6511958283826351059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n + A000071 (n + 1)

end

end A192955.P6511958283826351059

namespace A192955

/-- `A192957(n)+A000071(n+1)` -/
def P6511958283826351059.Spec : Prop :=
  ∀ n, P6511958283826351059.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6511958283826351059.correct : P6511958283826351059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P6511958283826351059.a, A192955.P1552245814087774324.a] [A000071, A000071.P17543778731970887199.a, A192957, A192957.P14047798998843541460.a, A000045, A000045.P11838749114346432762.a]

end A192955

/-! ## A192955.P14559607932667288028

`A192959(n)+A019274(n+1)`
-/

namespace A192955.P14559607932667288028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192959 n + A019274 (n + 1)

end

end A192955.P14559607932667288028

namespace A192955

/-- `A192959(n)+A019274(n+1)` -/
def P14559607932667288028.Spec : Prop :=
  ∀ n, P14559607932667288028.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14559607932667288028.correct : P14559607932667288028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P14559607932667288028.a, A192955.P1552245814087774324.a] [A019274, A019274.P14139806031149399444.a, A192959, A192959.P8619838771353810441.a]

end A192955

/-! ## A192955.P9048082835682880963

`A001891(n)+A192953(n)-n²`
-/

namespace A192955.P9048082835682880963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + (A192953 n - (n ^ 2 : ℤ))

end

end A192955.P9048082835682880963

namespace A192955

/-- `A001891(n)+A192953(n)-n²` -/
def P9048082835682880963.Spec : Prop :=
  ∀ n, P9048082835682880963.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9048082835682880963.correct : P9048082835682880963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P9048082835682880963.a, A192955.P1552245814087774324.a] [A001891, A001891.P1203612219658713837.a, A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192955

/-! ## A192955.P14951611690115216026

`A000045(n)+∑[A001924(n)-n]`
-/

namespace A192955.P14951611690115216026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192955.P14951611690115216026

namespace A192955

/-- `A000045(n)+∑[A001924(n)-n]` -/
def P14951611690115216026.Spec : Prop :=
  ∀ n, P14951611690115216026.a n = A192955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14951611690115216026.correct : P14951611690115216026.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192955] [A192955.P14951611690115216026.f1, A192955.P14951611690115216026.a, A192955.P1552245814087774324.a] [A000045, A000045.P11838749114346432762.a, A001924, A001924.P6748893244149044388.a]

end A192955

/-! ## A192955.P2625470225551370240

`A000045(n)+A014162(n)-∑[n]`
-/

namespace A192955.P2625470225551370240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A014162 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192955.P2625470225551370240

namespace A192955

/-- `A000045(n)+A014162(n)-∑[n]` -/
def P2625470225551370240.Spec : Prop :=
  ∀ n, P2625470225551370240.a n = A192955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2625470225551370240.correct : P2625470225551370240.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192955] [A192955.P2625470225551370240.f1, A192955.P2625470225551370240.a, A192955.P1552245814087774324.a] [A000045, A000045.P11838749114346432762.a, A014162, A014162.P17508837438932702874.f1, A014162.P17508837438932702874.a]

end A192955

/-! ## A192955.P16548142285112957346

`∑[A168674(n)-n]-A000096(n)`
-/

namespace A192955.P16548142285112957346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000096 n

end

end A192955.P16548142285112957346

namespace A192955

/-- `∑[A168674(n)-n]-A000096(n)` -/
def P16548142285112957346.Spec : Prop :=
  ∀ n, P16548142285112957346.a n = A192955 n

end A192955

/-! ## A192955.P5687411349729677883

`A192959(n)+2*A000071(n+1)`
-/

namespace A192955.P5687411349729677883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192959 n + 2 * A000071 (n + 1)

end

end A192955.P5687411349729677883

namespace A192955

/-- `A192959(n)+2*A000071(n+1)` -/
def P5687411349729677883.Spec : Prop :=
  ∀ n, P5687411349729677883.a n = A192955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5687411349729677883.correct : P5687411349729677883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192955] [A192955.P5687411349729677883.a, A192955.P1552245814087774324.a] [A000071, A000071.P17543778731970887199.a, A192959, A192959.P8619838771353810441.a, A000045, A000045.P11838749114346432762.a]

end A192955

/-!
# A192956: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192956, the canonical program `A192956.P5250262210065637541` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192956 has offset 0).

The definition of A192956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192956.P6130765446147561657

`ogf((1-3x+6x^2-2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192956.P6130765446147561657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6, -2] [1, -3, 2, 1, -1] n

end

end A192956.P6130765446147561657

namespace A192956

/-- `ogf((1-3x+6x^2-2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P6130765446147561657.Spec : Prop :=
  ∀ n, P6130765446147561657.a n = A192956 n

/-- Found by the tactic `generating_function`. -/
theorem P6130765446147561657.correct : P6130765446147561657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192956, Nat.add_sub_cancel, A192956.P6130765446147561657.a, A192956.P5250262210065637541.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192956

/-! ## A192956.P11594529575338546162

`A000045(n+3)+4*A000045(n+1)-(2*n+5)`
-/

namespace A192956.P11594529575338546162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 4 * A000045 (n + 1) - (2 * n + 5 : ℤ)

end

end A192956.P11594529575338546162

namespace A192956

/-- `A000045(n+3)+4*A000045(n+1)-(2*n+5)` -/
def P11594529575338546162.Spec : Prop :=
  ∀ n, P11594529575338546162.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11594529575338546162.correct : P11594529575338546162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P11594529575338546162.a, A192956.P5250262210065637541.a] [A000045, A000045.P11838749114346432762.a]

end A192956

/-! ## A192956.P5250262210065637541

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192956

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P5250262210065637541.Spec : Prop :=
  ∀ n, P5250262210065637541.a n = A192956 n

theorem P5250262210065637541.correct : P5250262210065637541.Spec := by
  intro n
  simp only [A192956]

end A192956

/-! ## A192956.P15730533120169763312

`∑[a(n-1)+a(n-2)+2]` with `a(0)=1, a(1)=-1, a(2)=4`
-/

namespace A192956.P15730533120169763312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192956.P15730533120169763312

namespace A192956

/-- `∑[a(n-1)+a(n-2)+2]` -/
def P15730533120169763312.Spec : Prop :=
  ∀ n, P15730533120169763312.a n = A192956 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15730533120169763312.correct : P15730533120169763312.Spec := by
  sequence_tactic Tactics.keepers_merged [A192956] [A192956.P15730533120169763312.f1, A192956.P15730533120169763312.a, A192956.P5250262210065637541.a] []

end A192956

/-! ## A192956.P5991024531094499926

`2*n-1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A192956.P5991024531094499926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (2 * n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A192956.P5991024531094499926

namespace A192956

/-- `2*n-1+a(n-1)+a(n-2)` -/
def P5991024531094499926.Spec : Prop :=
  ∀ n, P5991024531094499926.a n = A192956 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5991024531094499926.correct : P5991024531094499926.Spec := by
  sequence_tactic Tactics.keepers_merged [A192956] [A192956.P5991024531094499926.a, A192956.P5250262210065637541.a] []

end A192956

/-! ## A192956.P11940103978038102878

`2*n-(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A192956.P11940103978038102878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (2 * n : ℤ) - (1 - a (n - 1) - a (n - 2))

end

end A192956.P11940103978038102878

namespace A192956

/-- `2*n-(1-a(n-1)-a(n-2))` -/
def P11940103978038102878.Spec : Prop :=
  ∀ n, P11940103978038102878.a n = A192956 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11940103978038102878.correct : P11940103978038102878.Spec := by
  sequence_tactic Tactics.keepers_merged [A192956] [A192956.P11940103978038102878.a, A192956.P5250262210065637541.a] []

end A192956

/-! ## A192956.P10617388342839983035

`n-1+a(n-1)+a(n-2)+n` with `a(0)=1, a(1)=0`
-/

namespace A192956.P10617388342839983035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℤ) - 1 + (a (n - 1) + (a (n - 2) + (n : ℤ)))

end

end A192956.P10617388342839983035

namespace A192956

/-- `n-1+a(n-1)+a(n-2)+n` -/
def P10617388342839983035.Spec : Prop :=
  ∀ n, P10617388342839983035.a n = A192956 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10617388342839983035.correct : P10617388342839983035.Spec := by
  sequence_tactic Tactics.keepers_merged [A192956] [A192956.P10617388342839983035.a, A192956.P5250262210065637541.a] []

end A192956

/-! ## A192956.P17756574665698346627

`n-(1-a(n-1)-a(n-2)-n)` with `a(0)=1, a(1)=0`
-/

namespace A192956.P17756574665698346627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 2) - (n : ℤ))

end

end A192956.P17756574665698346627

namespace A192956

/-- `n-(1-a(n-1)-a(n-2)-n)` -/
def P17756574665698346627.Spec : Prop :=
  ∀ n, P17756574665698346627.a n = A192956 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17756574665698346627.correct : P17756574665698346627.Spec := by
  sequence_tactic Tactics.keepers_merged [A192956] [A192956.P17756574665698346627.a, A192956.P5250262210065637541.a] []

end A192956

/-! ## A192956.P115164571256275290

`A210678(n)-n`
-/

namespace A192956.P115164571256275290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - (n : ℤ)

end

end A192956.P115164571256275290

namespace A192956

/-- `A210678(n)-n` -/
def P115164571256275290.Spec : Prop :=
  ∀ n, P115164571256275290.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P115164571256275290.correct : P115164571256275290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P115164571256275290.a, A192956.P5250262210065637541.a] [A210678, A210678.P13397637260736914319.a]

end A192956

/-! ## A192956.P2079480889701356765

`A210731(n)+1-n`
-/

namespace A192956.P2079480889701356765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + (1 - (n : ℤ))

end

end A192956.P2079480889701356765

namespace A192956

/-- `A210731(n)+1-n` -/
def P2079480889701356765.Spec : Prop :=
  ∀ n, P2079480889701356765.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2079480889701356765.correct : P2079480889701356765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P2079480889701356765.a, A192956.P5250262210065637541.a] [A210731, A210731.P15806880978871814020.a]

end A192956

/-! ## A192956.P7763067456971707120

`A022310(n+1)-2*(n+2)`
-/

namespace A192956.P7763067456971707120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022310 (n + 1) - (2 * (n + 2) : ℤ)

end

end A192956.P7763067456971707120

namespace A192956

/-- `A022310(n+1)-2*(n+2)` -/
def P7763067456971707120.Spec : Prop :=
  ∀ n, P7763067456971707120.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7763067456971707120.correct : P7763067456971707120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P7763067456971707120.a, A192956.P5250262210065637541.a] [A022310, A022310.P13553319970620797841.a]

end A192956

/-! ## A192956.P851718213047763836

`A022096(n+1)-(2*n+5)`
-/

namespace A192956.P851718213047763836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 (n + 1) - (2 * n + 5 : ℤ)

end

end A192956.P851718213047763836

namespace A192956

/-- `A022096(n+1)-(2*n+5)` -/
def P851718213047763836.Spec : Prop :=
  ∀ n, P851718213047763836.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P851718213047763836.correct : P851718213047763836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P851718213047763836.a, A192956.P5250262210065637541.a] [A022096, A022096.P12625714347536251379.a]

end A192956

/-! ## A192956.P1860285962360883242

`A152163(n)+A001891(n)`
-/

namespace A192956.P1860285962360883242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A001891 n

end

end A192956.P1860285962360883242

namespace A192956

/-- `A152163(n)+A001891(n)` -/
def P1860285962360883242.Spec : Prop :=
  ∀ n, P1860285962360883242.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1860285962360883242.correct : P1860285962360883242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P1860285962360883242.a, A192956.P5250262210065637541.a] [A001891, A001891.P1203612219658713837.a, A152163, A152163.P15912959983015136417.a]

end A192956

/-! ## A192956.P16765934243833342620

`A192958(n)+A000045(n)`
-/

namespace A192956.P16765934243833342620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192958 n + A000045 n

end

end A192956.P16765934243833342620

namespace A192956

/-- `A192958(n)+A000045(n)` -/
def P16765934243833342620.Spec : Prop :=
  ∀ n, P16765934243833342620.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16765934243833342620.correct : P16765934243833342620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P16765934243833342620.a, A192956.P5250262210065637541.a] [A000045, A000045.P11838749114346432762.a, A192958, A192958.P1520078472035309085.a]

end A192956

/-! ## A192956.P1518296343032574290

`A192954(n)-A000045(n)`
-/

namespace A192956.P1518296343032574290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - A000045 n

end

end A192956.P1518296343032574290

namespace A192956

/-- `A192954(n)-A000045(n)` -/
def P1518296343032574290.Spec : Prop :=
  ∀ n, P1518296343032574290.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1518296343032574290.correct : P1518296343032574290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P1518296343032574290.a, A192956.P5250262210065637541.a] [A000045, A000045.P11838749114346432762.a, A192954, A192954.P6151483265708356681.a]

end A192956

/-! ## A192956.P12902385679059410963

`A210728(n)-A002062(n)`
-/

namespace A192956.P12902385679059410963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n - A002062 n

end

end A192956.P12902385679059410963

namespace A192956

/-- `A210728(n)-A002062(n)` -/
def P12902385679059410963.Spec : Prop :=
  ∀ n, P12902385679059410963.a n = A192956 n

end A192956

/-! ## A192956.P1732485222150366783

`A192964(n)+A000071(n+1)`
-/

namespace A192956.P1732485222150366783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + A000071 (n + 1)

end

end A192956.P1732485222150366783

namespace A192956

/-- `A192964(n)+A000071(n+1)` -/
def P1732485222150366783.Spec : Prop :=
  ∀ n, P1732485222150366783.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1732485222150366783.correct : P1732485222150366783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P1732485222150366783.a, A192956.P5250262210065637541.a] [A000071, A000071.P17543778731970887199.a, A192964, A192964.P13304285455171180663.a, A000045, A000045.P11838749114346432762.a]

end A192956

/-! ## A192956.P16189380036953762873

`A192981(n)+A019274(n+1)`
-/

namespace A192956.P16189380036953762873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 n + A019274 (n + 1)

end

end A192956.P16189380036953762873

namespace A192956

/-- `A192981(n)+A019274(n+1)` -/
def P16189380036953762873.Spec : Prop :=
  ∀ n, P16189380036953762873.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16189380036953762873.correct : P16189380036953762873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P16189380036953762873.a, A192956.P5250262210065637541.a] [A019274, A019274.P14139806031149399444.a, A192981, A192981.P17637406634458714216.a]

end A192956

/-! ## A192956.P14326601296153051333

`A210677(n)+A065220(n+1)`
-/

namespace A192956.P14326601296153051333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A065220 (n + 1)

end

end A192956.P14326601296153051333

namespace A192956

/-- `A210677(n)+A065220(n+1)` -/
def P14326601296153051333.Spec : Prop :=
  ∀ n, P14326601296153051333.a n = A192956 n

end A192956

/-! ## A192956.P10758933515686972282

`A210673(n+1)+A192761(n)`
-/

namespace A192956.P10758933515686972282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210673 (n + 1) + A192761 n

end

end A192956.P10758933515686972282

namespace A192956

/-- `A210673(n+1)+A192761(n)` -/
def P10758933515686972282.Spec : Prop :=
  ∀ n, P10758933515686972282.a n = A192956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10758933515686972282.correct : P10758933515686972282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192956] [A192956.P10758933515686972282.a, A192956.P5250262210065637541.a] [A192761, A192761.P3688288370924065045.a, A210673, A210673.P16713211653767744176.a]

end A192956

/-!
# A192957: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192957, the canonical program `A192957.P14047798998843541460` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192957 has offset 0).

The definition of A192957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192957.P7853558108010380061

`A000045(n+4)+4*A000045(n+2)-(n²+4*n+7)`
-/

namespace A192957.P7853558108010380061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 4 * A000045 (n + 2) - (n ^ 2 + 4 * n + 7 : ℤ)

end

end A192957.P7853558108010380061

namespace A192957

/-- `A000045(n+4)+4*A000045(n+2)-(n²+4*n+7)` -/
def P7853558108010380061.Spec : Prop :=
  ∀ n, P7853558108010380061.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7853558108010380061.correct : P7853558108010380061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P7853558108010380061.a, A192957.P14047798998843541460.a] [A000045, A000045.P11838749114346432762.a]

end A192957

/-! ## A192957.P7837223843381346132

`ogf((x-3x^2+6x^3-2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192957.P7837223843381346132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 6, -2] [1, -4, 5, -1, -2, 1] n

end

end A192957.P7837223843381346132

namespace A192957

/-- `ogf((x-3x^2+6x^3-2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P7837223843381346132.Spec : Prop :=
  ∀ n, P7837223843381346132.a n = A192957 n

/-- Found by the tactic `generating_function`. -/
theorem P7837223843381346132.correct : P7837223843381346132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192957, Nat.add_sub_cancel, A192957.P7837223843381346132.a, A192957.P14047798998843541460.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192957

/-! ## A192957.P14047798998843541460

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=5, a(4)=14`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192957

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P14047798998843541460.Spec : Prop :=
  ∀ n, P14047798998843541460.a n = A192957 n

theorem P14047798998843541460.correct : P14047798998843541460.Spec := by
  intro n
  simp only [A192957]

end A192957

/-! ## A192957.P17562570325002435985

`a(n-1)+a(n-2)+n*(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192957.P17562570325002435985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (n : ℤ) * ((n : ℤ) - 2))

end

end A192957.P17562570325002435985

namespace A192957

/-- `a(n-1)+a(n-2)+n*(n-2)` -/
def P17562570325002435985.Spec : Prop :=
  ∀ n, P17562570325002435985.a n = A192957 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17562570325002435985.correct : P17562570325002435985.Spec := by
  sequence_tactic Tactics.keepers_merged [A192957] [A192957.P17562570325002435985.a, A192957.P14047798998843541460.a] []

end A192957

/-! ## A192957.P18188677370312245732

`a(n-1)-(n*(2-n)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A192957.P18188677370312245732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - ((n : ℤ) * (2 - (n : ℤ)) - a (n - 2))

end

end A192957.P18188677370312245732

namespace A192957

/-- `a(n-1)-(n*(2-n)-a(n-2))` -/
def P18188677370312245732.Spec : Prop :=
  ∀ n, P18188677370312245732.a n = A192957 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18188677370312245732.correct : P18188677370312245732.Spec := by
  sequence_tactic Tactics.keepers_merged [A192957] [A192957.P18188677370312245732.a, A192957.P14047798998843541460.a] []

end A192957

/-! ## A192957.P3786847749919399165

`(1-n)²+a(n-1)+a(n-2)-1` with `a(0)=0, a(1)=1`
-/

namespace A192957.P3786847749919399165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)) - 1

end

end A192957.P3786847749919399165

namespace A192957

/-- `(1-n)²+a(n-1)+a(n-2)-1` -/
def P3786847749919399165.Spec : Prop :=
  ∀ n, P3786847749919399165.a n = A192957 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3786847749919399165.correct : P3786847749919399165.Spec := by
  sequence_tactic Tactics.keepers_merged [A192957] [A192957.P3786847749919399165.a, A192957.P14047798998843541460.a] []

end A192957

/-! ## A192957.P15167264445134486511

`∑[A192956(abs(1-n))]`
-/

namespace A192957.P15167264445134486511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192957.P15167264445134486511

namespace A192957

/-- `∑[A192956(abs(1-n))]` -/
def P15167264445134486511.Spec : Prop :=
  ∀ n, P15167264445134486511.a n = A192957 n

end A192957

/-! ## A192957.P3821524976000683350

`∑[A022310(n)]-n*(n+3)`
-/

namespace A192957.P3821524976000683350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n * (n + 3) : ℤ)

end

end A192957.P3821524976000683350

namespace A192957

/-- `∑[A022310(n)]-n*(n+3)` -/
def P3821524976000683350.Spec : Prop :=
  ∀ n, P3821524976000683350.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3821524976000683350.correct : P3821524976000683350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P3821524976000683350.f1, A192957.P3821524976000683350.a, A192957.P14047798998843541460.a] [A022310, A022310.P13553319970620797841.a]

end A192957

/-! ## A192957.P15795624663066767180

`A192956(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A192957.P15795624663066767180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A192956 (n - 1) + a (n - 1)

end

end A192957.P15795624663066767180

namespace A192957

/-- `A192956(n-1)+a(n-1)` -/
def P15795624663066767180.Spec : Prop :=
  ∀ n, P15795624663066767180.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15795624663066767180.correct : P15795624663066767180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P15795624663066767180.a, A192957.P14047798998843541460.a] [A192956, A192956.P5250262210065637541.a]

end A192957

/-! ## A192957.P2019386444262579619

`A192956(n+1)-n*(n+2)`
-/

namespace A192957.P2019386444262579619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 (n + 1) - (n * (n + 2) : ℤ)

end

end A192957.P2019386444262579619

namespace A192957

/-- `A192956(n+1)-n*(n+2)` -/
def P2019386444262579619.Spec : Prop :=
  ∀ n, P2019386444262579619.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2019386444262579619.correct : P2019386444262579619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P2019386444262579619.a, A192957.P14047798998843541460.a] [A192956, A192956.P5250262210065637541.a]

end A192957

/-! ## A192957.P7261095976170785626

`A210731(n+1)-n*(n+3)`
-/

namespace A192957.P7261095976170785626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 (n + 1) - (n * (n + 3) : ℤ)

end

end A192957.P7261095976170785626

namespace A192957

/-- `A210731(n+1)-n*(n+3)` -/
def P7261095976170785626.Spec : Prop :=
  ∀ n, P7261095976170785626.a n = A192957 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7261095976170785626.correct : P7261095976170785626.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P7261095976170785626.a, A192957.P14047798998843541460.a] [A210731, A210731.P15806880978871814020.a]

end A192957

/-! ## A192957.P6661652127162260777

`A192980(n)+A065220(n)`
-/

namespace A192957.P6661652127162260777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192980 n + A065220 n

end

end A192957.P6661652127162260777

namespace A192957

/-- `A192980(n)+A065220(n)` -/
def P6661652127162260777.Spec : Prop :=
  ∀ n, P6661652127162260777.a n = A192957 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6661652127162260777.correct : P6661652127162260777.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P6661652127162260777.a, A192957.P14047798998843541460.a] [A065220, A065220.P6653459094866898540.a, A192980, A192980.P13154398871940206972.a, A000045, A000045.P11838749114346432762.a]

end A192957

/-! ## A192957.P12174932544941892088

`A192959(n)+A000071(n+1)`
-/

namespace A192957.P12174932544941892088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192959 n + A000071 (n + 1)

end

end A192957.P12174932544941892088

namespace A192957

/-- `A192959(n)+A000071(n+1)` -/
def P12174932544941892088.Spec : Prop :=
  ∀ n, P12174932544941892088.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12174932544941892088.correct : P12174932544941892088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P12174932544941892088.a, A192957.P14047798998843541460.a] [A000071, A000071.P17543778731970887199.a, A192959, A192959.P8619838771353810441.a, A000045, A000045.P11838749114346432762.a]

end A192957

/-! ## A192957.P15329088477694298267

`A192955(n)-A000071(n+1)`
-/

namespace A192957.P15329088477694298267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n - A000071 (n + 1)

end

end A192957.P15329088477694298267

namespace A192957

/-- `A192955(n)-A000071(n+1)` -/
def P15329088477694298267.Spec : Prop :=
  ∀ n, P15329088477694298267.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15329088477694298267.correct : P15329088477694298267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P15329088477694298267.a, A192957.P14047798998843541460.a] [A000071, A000071.P17543778731970887199.a, A192955, A192955.P1552245814087774324.a, A000045, A000045.P11838749114346432762.a]

end A192957

/-! ## A192957.P11509042424382931844

`A000045(n)+A192980(n)-n`
-/

namespace A192957.P11509042424382931844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A192980 n - (n : ℤ))

end

end A192957.P11509042424382931844

namespace A192957

/-- `A000045(n)+A192980(n)-n` -/
def P11509042424382931844.Spec : Prop :=
  ∀ n, P11509042424382931844.a n = A192957 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11509042424382931844.correct : P11509042424382931844.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P11509042424382931844.a, A192957.P14047798998843541460.a] [A000045, A000045.P11838749114346432762.a, A192980, A192980.P13154398871940206972.a]

end A192957

/-! ## A192957.P2578977346972653098

`A104161(n)+A192951(n)-n²`
-/

namespace A192957.P2578977346972653098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104161 n + (A192951 n - (n ^ 2 : ℤ))

end

end A192957.P2578977346972653098

namespace A192957

/-- `A104161(n)+A192951(n)-n²` -/
def P2578977346972653098.Spec : Prop :=
  ∀ n, P2578977346972653098.a n = A192957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2578977346972653098.correct : P2578977346972653098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192957] [A192957.P2578977346972653098.a, A192957.P14047798998843541460.a] [A104161, A104161.P5632195011433953415.a, A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192957

/-! ## A192957.P1416410625188067343

`A192959(n)+A019274(n+1)/2`
-/

namespace A192957.P1416410625188067343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192959 n : ℚ) + (A019274 (n + 1) : ℚ) / 2

end

end A192957.P1416410625188067343

namespace A192957

/-- `A192959(n)+A019274(n+1)/2` -/
def P1416410625188067343.Spec : Prop :=
  ∀ n, P1416410625188067343.a n = (A192957 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1416410625188067343.correct : P1416410625188067343.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P1416410625188067343.a, A192957.P14047798998843541460.a] [A019274, A019274.P14139806031149399444.a, A192959, A192959.P8619838771353810441.a]

end A192957

/-! ## A192957.P17947255449358059595

`A192955(n)-A019274(n+1)/2`
-/

namespace A192957.P17947255449358059595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192955 n : ℚ) - (A019274 (n + 1) : ℚ) / 2

end

end A192957.P17947255449358059595

namespace A192957

/-- `A192955(n)-A019274(n+1)/2` -/
def P17947255449358059595.Spec : Prop :=
  ∀ n, P17947255449358059595.a n = (A192957 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17947255449358059595.correct : P17947255449358059595.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P17947255449358059595.a, A192957.P14047798998843541460.a] [A019274, A019274.P14139806031149399444.a, A192955, A192955.P1552245814087774324.a]

end A192957

/-! ## A192957.P5147349144800933979

`2*A066982(n+2)-A160536(n+1)`
-/

namespace A192957.P5147349144800933979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066982 (n + 2) - A160536 (n + 1)

end

end A192957.P5147349144800933979

namespace A192957

/-- `2*A066982(n+2)-A160536(n+1)` -/
def P5147349144800933979.Spec : Prop :=
  ∀ n, P5147349144800933979.a n = A192957 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5147349144800933979.correct : P5147349144800933979.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P5147349144800933979.a, A192957.P14047798998843541460.a] [A066982, A066982.P5304761987955669287.a, A160536, A160536.P8463650487165730283.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192957

/-! ## A192957.P16601511679063621357

`A192952(n)+A192955(n)-A192951(n)`
-/

namespace A192957.P16601511679063621357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 n + (A192955 n - A192951 n)

end

end A192957.P16601511679063621357

namespace A192957

/-- `A192952(n)+A192955(n)-A192951(n)` -/
def P16601511679063621357.Spec : Prop :=
  ∀ n, P16601511679063621357.a n = A192957 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16601511679063621357.correct : P16601511679063621357.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192957] [A192957.P16601511679063621357.a, A192957.P14047798998843541460.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192955, A192955.P1552245814087774324.a, A000285, A000285.P4375140302630972773.a]

end A192957

/-!
# A192958: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192958, the canonical program `A192958.P1520078472035309085` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192958 has offset 0).

The definition of A192958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192958.P18357079812113680130

`ogf((1-4x+8x^2-3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192958.P18357079812113680130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 8, -3] [1, -3, 2, 1, -1] n

end

end A192958.P18357079812113680130

namespace A192958

/-- `ogf((1-4x+8x^2-3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P18357079812113680130.Spec : Prop :=
  ∀ n, P18357079812113680130.a n = A192958 n

/-- Found by the tactic `generating_function`. -/
theorem P18357079812113680130.correct : P18357079812113680130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192958, Nat.add_sub_cancel, A192958.P18357079812113680130.a, A192958.P1520078472035309085.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192958

/-! ## A192958.P3177650554219300160

`6*A000045(n+1)-(2*n+5)`
-/

namespace A192958.P3177650554219300160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000045 (n + 1) - (2 * n + 5 : ℤ)

end

end A192958.P3177650554219300160

namespace A192958

/-- `6*A000045(n+1)-(2*n+5)` -/
def P3177650554219300160.Spec : Prop :=
  ∀ n, P3177650554219300160.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3177650554219300160.correct : P3177650554219300160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P3177650554219300160.a, A192958.P1520078472035309085.a] [A000045, A000045.P11838749114346432762.a]

end A192958

/-! ## A192958.P1520078472035309085

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=-1, a(2)=3, a(3)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192958

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P1520078472035309085.Spec : Prop :=
  ∀ n, P1520078472035309085.a n = A192958 n

theorem P1520078472035309085.correct : P1520078472035309085.Spec := by
  intro n
  simp only [A192958]

end A192958

/-! ## A192958.P5012529795650039068

`∑[2+a(n-1)+a(n-2)]` with `a(0)=1, a(1)=-2, a(2)=4`
-/

namespace A192958.P5012529795650039068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 4] fun n f1 =>
  2 + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192958.P5012529795650039068

namespace A192958

/-- `∑[2+a(n-1)+a(n-2)]` -/
def P5012529795650039068.Spec : Prop :=
  ∀ n, P5012529795650039068.a n = A192958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5012529795650039068.correct : P5012529795650039068.Spec := by
  sequence_tactic Tactics.keepers_merged [A192958] [A192958.P5012529795650039068.f1, A192958.P5012529795650039068.a, A192958.P1520078472035309085.a] []

end A192958

/-! ## A192958.P8783004501511437974

`2*(a(n-1)+1)-a(n-3)` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A192958.P8783004501511437974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n a =>
  2 * (a (n - 1) + 1) - a (n - 3)

end

end A192958.P8783004501511437974

namespace A192958

/-- `2*(a(n-1)+1)-a(n-3)` -/
def P8783004501511437974.Spec : Prop :=
  ∀ n, P8783004501511437974.a n = A192958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8783004501511437974.correct : P8783004501511437974.Spec := by
  sequence_tactic Tactics.keepers_merged [A192958] [A192958.P8783004501511437974.a, A192958.P1520078472035309085.a] []

end A192958

/-! ## A192958.P17650290455342607795

`2*a(n-1)-(a(n-3)-2)` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A192958.P17650290455342607795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 2)

end

end A192958.P17650290455342607795

namespace A192958

/-- `2*a(n-1)-(a(n-3)-2)` -/
def P17650290455342607795.Spec : Prop :=
  ∀ n, P17650290455342607795.a n = A192958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17650290455342607795.correct : P17650290455342607795.Spec := by
  sequence_tactic Tactics.keepers_merged [A192958] [A192958.P17650290455342607795.a, A192958.P1520078472035309085.a] []

end A192958

/-! ## A192958.P15156843463998763176

`a(n-1)+a(n-1)+2-a(n-3)` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A192958.P15156843463998763176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n a =>
  a (n - 1) + (a (n - 1) + (2 - a (n - 3)))

end

end A192958.P15156843463998763176

namespace A192958

/-- `a(n-1)+a(n-1)+2-a(n-3)` -/
def P15156843463998763176.Spec : Prop :=
  ∀ n, P15156843463998763176.a n = A192958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15156843463998763176.correct : P15156843463998763176.Spec := by
  sequence_tactic Tactics.keepers_merged [A192958] [A192958.P15156843463998763176.a, A192958.P1520078472035309085.a] []

end A192958

/-! ## A192958.P3780627633586612497

`2-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A192958.P3780627633586612497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n a =>
  2 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192958.P3780627633586612497

namespace A192958

/-- `2-(a(n-3)-a(n-1)-a(n-1))` -/
def P3780627633586612497.Spec : Prop :=
  ∀ n, P3780627633586612497.a n = A192958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3780627633586612497.correct : P3780627633586612497.Spec := by
  sequence_tactic Tactics.keepers_merged [A192958] [A192958.P3780627633586612497.a, A192958.P1520078472035309085.a] []

end A192958

/-! ## A192958.P16412159307937077496

`2*A192967(n)-1`
-/

namespace A192958.P16412159307937077496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192967 n - 1

end

end A192958.P16412159307937077496

namespace A192958

/-- `2*A192967(n)-1` -/
def P16412159307937077496.Spec : Prop :=
  ∀ n, P16412159307937077496.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16412159307937077496.correct : P16412159307937077496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P16412159307937077496.a, A192958.P1520078472035309085.a] [A192967, A192967.P321848668491388483.a]

end A192958

/-! ## A192958.P12305277150477309928

`A111721(n)-2*n`
-/

namespace A192958.P12305277150477309928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111721 n - (2 * n : ℤ)

end

end A192958.P12305277150477309928

namespace A192958

/-- `A111721(n)-2*n` -/
def P12305277150477309928.Spec : Prop :=
  ∀ n, P12305277150477309928.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12305277150477309928.correct : P12305277150477309928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P12305277150477309928.a, A192958.P1520078472035309085.a] [A111721, A111721.P8996990318149202434.a]

end A192958

/-! ## A192958.P16444026939731192378

`A022089(n+1)-(2*n+5)`
-/

namespace A192958.P16444026939731192378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 (n + 1) - (2 * n + 5 : ℤ)

end

end A192958.P16444026939731192378

namespace A192958

/-- `A022089(n+1)-(2*n+5)` -/
def P16444026939731192378.Spec : Prop :=
  ∀ n, P16444026939731192378.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16444026939731192378.correct : P16444026939731192378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P16444026939731192378.a, A192958.P1520078472035309085.a] [A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A192958

/-! ## A192958.P12320340250200388819

`A192956(n)-A000045(n)`
-/

namespace A192958.P12320340250200388819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n - A000045 n

end

end A192958.P12320340250200388819

namespace A192958

/-- `A192956(n)-A000045(n)` -/
def P12320340250200388819.Spec : Prop :=
  ∀ n, P12320340250200388819.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12320340250200388819.correct : P12320340250200388819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P12320340250200388819.a, A192958.P1520078472035309085.a] [A000045, A000045.P11838749114346432762.a, A192956, A192956.P5250262210065637541.a]

end A192958

/-! ## A192958.P10893802745916892278

`A210678(n)-A002062(n)`
-/

namespace A192958.P10893802745916892278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - A002062 n

end

end A192958.P10893802745916892278

namespace A192958

/-- `A210678(n)-A002062(n)` -/
def P10893802745916892278.Spec : Prop :=
  ∀ n, P10893802745916892278.a n = A192958 n

end A192958

/-! ## A192958.P15318994210752884410

`A192956(n)+1-A001611(n)`
-/

namespace A192958.P15318994210752884410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + (1 - A001611 n)

end

end A192958.P15318994210752884410

namespace A192958

/-- `A192956(n)+1-A001611(n)` -/
def P15318994210752884410.Spec : Prop :=
  ∀ n, P15318994210752884410.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15318994210752884410.correct : P15318994210752884410.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P15318994210752884410.a, A192958.P1520078472035309085.a] [A001611, A001611.P16593652898942925329.a, A192956, A192956.P5250262210065637541.a, A000045, A000045.P11838749114346432762.a]

end A192958

/-! ## A192958.P8190400946949929859

`A192954(n)-A006355(n+1)`
-/

namespace A192958.P8190400946949929859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - A006355 (n + 1)

end

end A192958.P8190400946949929859

namespace A192958

/-- `A192954(n)-A006355(n+1)` -/
def P8190400946949929859.Spec : Prop :=
  ∀ n, P8190400946949929859.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8190400946949929859.correct : P8190400946949929859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P8190400946949929859.a, A192958.P1520078472035309085.a] [A006355, A006355.P1385237304681338080.a, A192954, A192954.P6151483265708356681.a]

end A192958

/-! ## A192958.P5744720297593657066

`A210731(n)+1-A002062(n)`
-/

namespace A192958.P5744720297593657066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + (1 - A002062 n)

end

end A192958.P5744720297593657066

namespace A192958

/-- `A210731(n)+1-A002062(n)` -/
def P5744720297593657066.Spec : Prop :=
  ∀ n, P5744720297593657066.a n = A192958 n

end A192958

/-! ## A192958.P16155836966929874698

`A192956(n)+A152163(n+2)`
-/

namespace A192958.P16155836966929874698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A152163 (n + 2)

end

end A192958.P16155836966929874698

namespace A192958

/-- `A192956(n)+A152163(n+2)` -/
def P16155836966929874698.Spec : Prop :=
  ∀ n, P16155836966929874698.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16155836966929874698.correct : P16155836966929874698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P16155836966929874698.a, A192958.P1520078472035309085.a] [A152163, A152163.P15912959983015136417.a, A192956, A192956.P5250262210065637541.a]

end A192958

/-! ## A192958.P18172170607938234209

`A192956(n)-A212804(n+1)`
-/

namespace A192958.P18172170607938234209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n - A212804 (n + 1)

end

end A192958.P18172170607938234209

namespace A192958

/-- `A192956(n)-A212804(n+1)` -/
def P18172170607938234209.Spec : Prop :=
  ∀ n, P18172170607938234209.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18172170607938234209.correct : P18172170607938234209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P18172170607938234209.a, A192958.P1520078472035309085.a] [A192956, A192956.P5250262210065637541.a, A212804, A212804.P11720252403142705008.a]

end A192958

/-! ## A192958.P11529615343409090385

`A192964(n)+A212804(n)-1`
-/

namespace A192958.P11529615343409090385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + (A212804 n - 1)

end

end A192958.P11529615343409090385

namespace A192958

/-- `A192964(n)+A212804(n)-1` -/
def P11529615343409090385.Spec : Prop :=
  ∀ n, P11529615343409090385.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11529615343409090385.correct : P11529615343409090385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P11529615343409090385.a, A192958.P1520078472035309085.a] [A192964, A192964.P13304285455171180663.a, A212804, A212804.P11720252403142705008.a]

end A192958

/-! ## A192958.P17418925906328814798

`A192954(n)-2*A000045(n)`
-/

namespace A192958.P17418925906328814798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - 2 * A000045 n

end

end A192958.P17418925906328814798

namespace A192958

/-- `A192954(n)-2*A000045(n)` -/
def P17418925906328814798.Spec : Prop :=
  ∀ n, P17418925906328814798.a n = A192958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17418925906328814798.correct : P17418925906328814798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192958] [A192958.P17418925906328814798.a, A192958.P1520078472035309085.a] [A000045, A000045.P11838749114346432762.a, A192954, A192954.P6151483265708356681.a]

end A192958

/-!
# A192959: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192959, the canonical program `A192959.P8619838771353810441` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192959 has offset 0).

The definition of A192959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192959.P17978959395280798348

`6*A000045(n+2)-(n²+4*n+6)`
-/

namespace A192959.P17978959395280798348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000045 (n + 2) - (n ^ 2 + 4 * n + 6 : ℤ)

end

end A192959.P17978959395280798348

namespace A192959

/-- `6*A000045(n+2)-(n²+4*n+6)` -/
def P17978959395280798348.Spec : Prop :=
  ∀ n, P17978959395280798348.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17978959395280798348.correct : P17978959395280798348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P17978959395280798348.a, A192959.P8619838771353810441.a] [A000045, A000045.P11838749114346432762.a]

end A192959

/-! ## A192959.P6543396254709100894

`ogf((x-4x^2+8x^3-3x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192959.P6543396254709100894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, 8, -3] [1, -4, 5, -1, -2, 1] n

end

end A192959.P6543396254709100894

namespace A192959

/-- `ogf((x-4x^2+8x^3-3x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P6543396254709100894.Spec : Prop :=
  ∀ n, P6543396254709100894.a n = A192959 n

/-- Found by the tactic `generating_function`. -/
theorem P6543396254709100894.correct : P6543396254709100894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192959, Nat.add_sub_cancel, A192959.P6543396254709100894.a, A192959.P8619838771353810441.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192959

/-! ## A192959.P8619838771353810441

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3, a(4)=10`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192959

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P8619838771353810441.Spec : Prop :=
  ∀ n, P8619838771353810441.a n = A192959 n

theorem P8619838771353810441.correct : P8619838771353810441.Spec := by
  intro n
  simp only [A192959]

end A192959

/-! ## A192959.P12709781005489072666

`(1-n)²+a(n-1)+a(n-2)-2` with `a(0)=0, a(1)=1`
-/

namespace A192959.P12709781005489072666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)) - 2

end

end A192959.P12709781005489072666

namespace A192959

/-- `(1-n)²+a(n-1)+a(n-2)-2` -/
def P12709781005489072666.Spec : Prop :=
  ∀ n, P12709781005489072666.a n = A192959 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12709781005489072666.correct : P12709781005489072666.Spec := by
  sequence_tactic Tactics.keepers_merged [A192959] [A192959.P12709781005489072666.a, A192959.P8619838771353810441.a] []

end A192959

/-! ## A192959.P7388666582735544551

`a(n-1)+a(n-2)+n*(n-2)-1` with `a(0)=0, a(1)=1`
-/

namespace A192959.P7388666582735544551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (n : ℤ) * ((n : ℤ) - 2)) - 1

end

end A192959.P7388666582735544551

namespace A192959

/-- `a(n-1)+a(n-2)+n*(n-2)-1` -/
def P7388666582735544551.Spec : Prop :=
  ∀ n, P7388666582735544551.a n = A192959 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7388666582735544551.correct : P7388666582735544551.Spec := by
  sequence_tactic Tactics.keepers_merged [A192959] [A192959.P7388666582735544551.a, A192959.P8619838771353810441.a] []

end A192959

/-! ## A192959.P17785247025046099556

`2*A192968(n)-n`
-/

namespace A192959.P17785247025046099556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192968 n - (n : ℤ)

end

end A192959.P17785247025046099556

namespace A192959

/-- `2*A192968(n)-n` -/
def P17785247025046099556.Spec : Prop :=
  ∀ n, P17785247025046099556.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17785247025046099556.correct : P17785247025046099556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P17785247025046099556.a, A192959.P8619838771353810441.a] [A192968, A192968.P10843956129552738578.a]

end A192959

/-! ## A192959.P5233527550123830806

`2*A192953(n)-n²`
-/

namespace A192959.P5233527550123830806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192953 n - (n ^ 2 : ℤ)

end

end A192959.P5233527550123830806

namespace A192959

/-- `2*A192953(n)-n²` -/
def P5233527550123830806.Spec : Prop :=
  ∀ n, P5233527550123830806.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5233527550123830806.correct : P5233527550123830806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P5233527550123830806.a, A192959.P8619838771353810441.a] [A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192959

/-! ## A192959.P13149824281361004684

`A192965(n)+A065220(n)`
-/

namespace A192959.P13149824281361004684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192965 n + A065220 n

end

end A192959.P13149824281361004684

namespace A192959

/-- `A192965(n)+A065220(n)` -/
def P13149824281361004684.Spec : Prop :=
  ∀ n, P13149824281361004684.a n = A192959 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13149824281361004684.correct : P13149824281361004684.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192959] [A192959.P13149824281361004684.a, A192959.P8619838771353810441.a] [A065220, A065220.P6653459094866898540.a, A192965, A192965.P7180532051949792776.a, A000045, A000045.P11838749114346432762.a]

end A192959

/-! ## A192959.P834111537988395462

`A192957(n)-A000071(n+1)`
-/

namespace A192959.P834111537988395462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n - A000071 (n + 1)

end

end A192959.P834111537988395462

namespace A192959

/-- `A192957(n)-A000071(n+1)` -/
def P834111537988395462.Spec : Prop :=
  ∀ n, P834111537988395462.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P834111537988395462.correct : P834111537988395462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P834111537988395462.a, A192959.P8619838771353810441.a] [A000071, A000071.P17543778731970887199.a, A192957, A192957.P14047798998843541460.a, A000045, A000045.P11838749114346432762.a]

end A192959

/-! ## A192959.P1089483364648326091

`A192955(n)-A019274(n+1)`
-/

namespace A192959.P1089483364648326091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n - A019274 (n + 1)

end

end A192959.P1089483364648326091

namespace A192959

/-- `A192955(n)-A019274(n+1)` -/
def P1089483364648326091.Spec : Prop :=
  ∀ n, P1089483364648326091.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1089483364648326091.correct : P1089483364648326091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P1089483364648326091.a, A192959.P8619838771353810441.a] [A019274, A019274.P14139806031149399444.a, A192955, A192955.P1552245814087774324.a]

end A192959

/-! ## A192959.P8499083892695034730

`A000045(n)+A192965(n)-n`
-/

namespace A192959.P8499083892695034730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A192965 n - (n : ℤ))

end

end A192959.P8499083892695034730

namespace A192959

/-- `A000045(n)+A192965(n)-n` -/
def P8499083892695034730.Spec : Prop :=
  ∀ n, P8499083892695034730.a n = A192959 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8499083892695034730.correct : P8499083892695034730.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192959] [A192959.P8499083892695034730.a, A192959.P8619838771353810441.a] [A000045, A000045.P11838749114346432762.a, A192965, A192965.P7180532051949792776.a]

end A192959

/-! ## A192959.P16508274900017224155

`A192955(n)-2*A000071(n+1)`
-/

namespace A192959.P16508274900017224155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n - 2 * A000071 (n + 1)

end

end A192959.P16508274900017224155

namespace A192959

/-- `A192955(n)-2*A000071(n+1)` -/
def P16508274900017224155.Spec : Prop :=
  ∀ n, P16508274900017224155.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16508274900017224155.correct : P16508274900017224155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P16508274900017224155.a, A192959.P8619838771353810441.a] [A000071, A000071.P17543778731970887199.a, A192955, A192955.P1552245814087774324.a, A000045, A000045.P11838749114346432762.a]

end A192959

/-! ## A192959.P2559913407545202697

`A192957(n)-A019274(n+1)/2`
-/

namespace A192959.P2559913407545202697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192957 n : ℚ) - (A019274 (n + 1) : ℚ) / 2

end

end A192959.P2559913407545202697

namespace A192959

/-- `A192957(n)-A019274(n+1)/2` -/
def P2559913407545202697.Spec : Prop :=
  ∀ n, P2559913407545202697.a n = (A192959 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2559913407545202697.correct : P2559913407545202697.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192959] [A192959.P2559913407545202697.a, A192959.P8619838771353810441.a] [A019274, A019274.P14139806031149399444.a, A192957, A192957.P14047798998843541460.a]

end A192959

/-! ## A192959.P743662850987801506

`2*(∑[A000045(n+2)-(n+1)]+A000045(n))-n`
-/

namespace A192959.P743662850987801506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + A000045 n) - (n : ℤ)

end

end A192959.P743662850987801506

namespace A192959

/-- `2*(∑[A000045(n+2)-(n+1)]+A000045(n))-n` -/
def P743662850987801506.Spec : Prop :=
  ∀ n, P743662850987801506.a n = A192959 n

end A192959

/-! ## A192959.P16219042506024806784

`A192952(n)+A192957(n)-A192951(n)`
-/

namespace A192959.P16219042506024806784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 n + (A192957 n - A192951 n)

end

end A192959.P16219042506024806784

namespace A192959

/-- `A192952(n)+A192957(n)-A192951(n)` -/
def P16219042506024806784.Spec : Prop :=
  ∀ n, P16219042506024806784.a n = A192959 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16219042506024806784.correct : P16219042506024806784.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192959] [A192959.P16219042506024806784.a, A192959.P8619838771353810441.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192957, A192957.P14047798998843541460.a, A000285, A000285.P4375140302630972773.a]

end A192959

/-! ## A192959.P17161396992140715502

`A192957(n)+A192957(n)-A192955(n)`
-/

namespace A192959.P17161396992140715502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n + (A192957 n - A192955 n)

end

end A192959.P17161396992140715502

namespace A192959

/-- `A192957(n)+A192957(n)-A192955(n)` -/
def P17161396992140715502.Spec : Prop :=
  ∀ n, P17161396992140715502.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17161396992140715502.correct : P17161396992140715502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P17161396992140715502.a, A192959.P8619838771353810441.a] [A192955, A192955.P1552245814087774324.a, A192957, A192957.P14047798998843541460.a]

end A192959

/-! ## A192959.P17565497095136579352

`A192978(n)-A210730(n)`
-/

namespace A192959.P17565497095136579352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n - A210730 n

end

end A192959.P17565497095136579352

namespace A192959

/-- `A192978(n)-A210730(n)` -/
def P17565497095136579352.Spec : Prop :=
  ∀ n, P17565497095136579352.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17565497095136579352.correct : P17565497095136579352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P17565497095136579352.a, A192959.P8619838771353810441.a] [A192978, A192978.P14549414284370388916.a, A210730, A210730.P6473718467525883520.a]

end A192959

/-! ## A192959.P4370638380094497457

`∑[A192958(n)]-A192958(n)`
-/

namespace A192959.P4370638380094497457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A192958 n

end

end A192959.P4370638380094497457

namespace A192959

/-- `∑[A192958(n)]-A192958(n)` -/
def P4370638380094497457.Spec : Prop :=
  ∀ n, P4370638380094497457.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4370638380094497457.correct : P4370638380094497457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P4370638380094497457.f1, A192959.P4370638380094497457.a, A192959.P8619838771353810441.a] [A192958, A192958.P1520078472035309085.a]

end A192959

/-! ## A192959.P3699433730446908144

`A192389(n)+1-A111314(n)`
-/

namespace A192959.P3699433730446908144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192389 n + (1 - A111314 n)

end

end A192959.P3699433730446908144

namespace A192959

/-- `A192389(n)+1-A111314(n)` -/
def P3699433730446908144.Spec : Prop :=
  ∀ n, P3699433730446908144.a n = A192959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3699433730446908144.correct : P3699433730446908144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192959] [A192959.P3699433730446908144.a, A192959.P8619838771353810441.a] [A111314, A111314.P12517068158908780936.a, A192389, A192389.P359561817811140446.a]

end A192959

/-! ## A192959.P11721642831880190052

`A192961(n)-2*A019274(n+1)`
-/

namespace A192959.P11721642831880190052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192961 n - 2 * A019274 (n + 1)

end

end A192959.P11721642831880190052

namespace A192959

/-- `A192961(n)-2*A019274(n+1)` -/
def P11721642831880190052.Spec : Prop :=
  ∀ n, P11721642831880190052.a n = A192959 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11721642831880190052.correct : P11721642831880190052.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192959] [A192959.P11721642831880190052.a, A192959.P8619838771353810441.a] [A019274, A019274.P14139806031149399444.a, A192961, A192961.P7004515102547489021.a, A000045, A000045.P11838749114346432762.a]

end A192959

/-!
# A192960: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192960, the canonical program `A192960.P12818881350754432385` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192960 has offset 0).

The definition of A192960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192960.P9314009538886315426

`ogf((1+x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192960.P9314009538886315426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 1] [1, -3, 2, 1, -1] n

end

end A192960.P9314009538886315426

namespace A192960

/-- `ogf((1+x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P9314009538886315426.Spec : Prop :=
  ∀ n, P9314009538886315426.a n = A192960 n

/-- Found by the tactic `generating_function`. -/
theorem P9314009538886315426.correct : P9314009538886315426.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192960, Nat.add_sub_cancel, A192960.P9314009538886315426.a, A192960.P12818881350754432385.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192960

/-! ## A192960.P3293379127083527501

`2*A000045(n+4)-(2*n+5)`
-/

namespace A192960.P3293379127083527501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 4) - (2 * n + 5 : ℤ)

end

end A192960.P3293379127083527501

namespace A192960

/-- `2*A000045(n+4)-(2*n+5)` -/
def P3293379127083527501.Spec : Prop :=
  ∀ n, P3293379127083527501.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3293379127083527501.correct : P3293379127083527501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P3293379127083527501.a, A192960.P12818881350754432385.a] [A000045, A000045.P11838749114346432762.a]

end A192960

/-! ## A192960.P12818881350754432385

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192960

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P12818881350754432385.Spec : Prop :=
  ∀ n, P12818881350754432385.a n = A192960 n

theorem P12818881350754432385.correct : P12818881350754432385.Spec := by
  intro n
  simp only [A192960]

end A192960

/-! ## A192960.P11456808744181710209

`or(1, ∑[ogf(2x/(1-2x+x^3))])`
-/

namespace A192960.P11456808744181710209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192960.P11456808744181710209

namespace A192960

/-- `or(1, ∑[ogf(2x/(1-2x+x^3))])` -/
def P11456808744181710209.Spec : Prop :=
  ∀ n, P11456808744181710209.a n = A192960 n

end A192960

/-! ## A192960.P5988352262448969586

`xor(1, ∑[ogf(2x/(1-2x+x^3))])`
-/

namespace A192960.P5988352262448969586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192960.P5988352262448969586

namespace A192960

/-- `xor(1, ∑[ogf(2x/(1-2x+x^3))])` -/
def P5988352262448969586.Spec : Prop :=
  ∀ n, P5988352262448969586.a n = A192960 n

end A192960

/-! ## A192960.P2256240598776459035

`∑[floor(ϕ*(a(n-1)+1))]` with `a(0)=1, a(1)=2`
-/

namespace A192960.P2256240598776459035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192960.P2256240598776459035

namespace A192960

/-- `∑[floor(ϕ*(a(n-1)+1))]` -/
def P2256240598776459035.Spec : Prop :=
  ∀ n, P2256240598776459035.a n = A192960 n

end A192960

/-! ## A192960.P4851100619860848520

`∑[a(n-1)+a(n-2)+2]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A192960.P4851100619860848520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192960.P4851100619860848520

namespace A192960

/-- `∑[a(n-1)+a(n-2)+2]` -/
def P4851100619860848520.Spec : Prop :=
  ∀ n, (P4851100619860848520.a n : ℤ) = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4851100619860848520.correct : P4851100619860848520.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P4851100619860848520.f1, A192960.P4851100619860848520.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P15445068628403217607

`floor((2*n+1)/ϕ+ϕ*a(n-1))` with `a(0)=1`
-/

namespace A192960.P15445068628403217607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 * n + 1 : ℝ) / Real.goldenRatio + Real.goldenRatio * (a (n - 1) : ℝ)⌋

end

end A192960.P15445068628403217607

namespace A192960

/-- `floor((2*n+1)/ϕ+ϕ*a(n-1))` -/
def P15445068628403217607.Spec : Prop :=
  ∀ n, P15445068628403217607.a n = A192960 n

end A192960

/-! ## A192960.P2399349791822369183

`1-∑[a(n-1)-(2-a(n-2))]` with `a(0)=0, a(1)=-2`
-/

namespace A192960.P2399349791822369183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -2] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192960.P2399349791822369183

namespace A192960

/-- `1-∑[a(n-1)-(2-a(n-2))]` -/
def P2399349791822369183.Spec : Prop :=
  ∀ n, P2399349791822369183.a n = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2399349791822369183.correct : P2399349791822369183.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P2399349791822369183.f1, A192960.P2399349791822369183.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P7139855317804283445

`2*n-1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A192960.P7139855317804283445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (2 * n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A192960.P7139855317804283445

namespace A192960

/-- `2*n-1+a(n-1)+a(n-2)` -/
def P7139855317804283445.Spec : Prop :=
  ∀ n, P7139855317804283445.a n = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7139855317804283445.correct : P7139855317804283445.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P7139855317804283445.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P3272299131781873939

`2*n-(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A192960.P3272299131781873939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (2 * n : ℤ) - (1 - a (n - 1) - a (n - 2))

end

end A192960.P3272299131781873939

namespace A192960

/-- `2*n-(1-a(n-1)-a(n-2))` -/
def P3272299131781873939.Spec : Prop :=
  ∀ n, P3272299131781873939.a n = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3272299131781873939.correct : P3272299131781873939.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P3272299131781873939.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P4832906717461051713

`n-1+a(n-1)+a(n-2)+n` with `a(0)=1, a(1)=3`
-/

namespace A192960.P4832906717461051713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n : ℤ) - 1 + (a (n - 1) + (a (n - 2) + (n : ℤ)))

end

end A192960.P4832906717461051713

namespace A192960

/-- `n-1+a(n-1)+a(n-2)+n` -/
def P4832906717461051713.Spec : Prop :=
  ∀ n, P4832906717461051713.a n = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4832906717461051713.correct : P4832906717461051713.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P4832906717461051713.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P11862524344041423900

`n-(1-a(n-1)-a(n-2)-n)` with `a(0)=1, a(1)=3`
-/

namespace A192960.P11862524344041423900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 2) - (n : ℤ))

end

end A192960.P11862524344041423900

namespace A192960

/-- `n-(1-a(n-1)-a(n-2)-n)` -/
def P11862524344041423900.Spec : Prop :=
  ∀ n, P11862524344041423900.a n = A192960 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11862524344041423900.correct : P11862524344041423900.Spec := by
  sequence_tactic Tactics.keepers_merged [A192960] [A192960.P11862524344041423900.a, A192960.P12818881350754432385.a] []

end A192960

/-! ## A192960.P13335423486455360864

`2*A001924(n)+1`
-/

namespace A192960.P13335423486455360864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001924 n + 1

end

end A192960.P13335423486455360864

namespace A192960

/-- `2*A001924(n)+1` -/
def P13335423486455360864.Spec : Prop :=
  ∀ n, P13335423486455360864.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13335423486455360864.correct : P13335423486455360864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P13335423486455360864.a, A192960.P12818881350754432385.a] [A001924, A001924.P6748893244149044388.a]

end A192960

/-! ## A192960.P1593748118624145892

`A116730(n+1)+n`
-/

namespace A192960.P1593748118624145892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116730 (n + 1) + (n : ℤ)

end

end A192960.P1593748118624145892

namespace A192960

/-- `A116730(n+1)+n` -/
def P1593748118624145892.Spec : Prop :=
  ∀ n, P1593748118624145892.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1593748118624145892.correct : P1593748118624145892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P1593748118624145892.a, A192960.P12818881350754432385.a] [A116730, A116730.P13133423435698078167.a]

end A192960

/-! ## A192960.P1703314483137259439

`A192760(n+1)-n`
-/

namespace A192960.P1703314483137259439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 (n + 1) - (n : ℤ)

end

end A192960.P1703314483137259439

namespace A192960

/-- `A192760(n+1)-n` -/
def P1703314483137259439.Spec : Prop :=
  ∀ n, P1703314483137259439.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1703314483137259439.correct : P1703314483137259439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P1703314483137259439.a, A192960.P12818881350754432385.a] [A192760, A192760.P1234874715477310428.a, A000045, A000045.P11838749114346432762.a]

end A192960

/-! ## A192960.P11774066003891699722

`∑[∑[A055389(n)]]-n`
-/

namespace A192960.P11774066003891699722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192960.P11774066003891699722

namespace A192960

/-- `∑[∑[A055389(n)]]-n` -/
def P11774066003891699722.Spec : Prop :=
  ∀ n, P11774066003891699722.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11774066003891699722.correct : P11774066003891699722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P11774066003891699722.f2, A192960.P11774066003891699722.f1, A192960.P11774066003891699722.a, A192960.P12818881350754432385.a] [A055389, A055389.P6564026117531553464.a]

end A192960

/-! ## A192960.P6421299659903512584

`∑[A019274(n+2)]+1`
-/

namespace A192960.P6421299659903512584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192960.P6421299659903512584

namespace A192960

/-- `∑[A019274(n+2)]+1` -/
def P6421299659903512584.Spec : Prop :=
  ∀ n, P6421299659903512584.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6421299659903512584.correct : P6421299659903512584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P6421299659903512584.f1, A192960.P6421299659903512584.a, A192960.P12818881350754432385.a] [A019274, A019274.P14139806031149399444.a]

end A192960

/-! ## A192960.P1952350849064424844

`∑[A068922(n+1)-2]`
-/

namespace A192960.P1952350849064424844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068922 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192960.P1952350849064424844

namespace A192960

/-- `∑[A068922(n+1)-2]` -/
def P1952350849064424844.Spec : Prop :=
  ∀ n, P1952350849064424844.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1952350849064424844.correct : P1952350849064424844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P1952350849064424844.f1, A192960.P1952350849064424844.a, A192960.P12818881350754432385.a] [A068922, A068922.P4974104702800734513.a]

end A192960

/-! ## A192960.P525305767654695463

`∑[A001595(n+1)]-n`
-/

namespace A192960.P525305767654695463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192960.P525305767654695463

namespace A192960

/-- `∑[A001595(n+1)]-n` -/
def P525305767654695463.Spec : Prop :=
  ∀ n, P525305767654695463.a n = A192960 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P525305767654695463.correct : P525305767654695463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192960] [A192960.P525305767654695463.f1, A192960.P525305767654695463.a, A192960.P12818881350754432385.a] [A001595, A001595.P7415644279485961533.a]

end A192960

/-!
# A192961: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192961, the canonical program `A192961.P7004515102547489021` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192961 has offset 0).

The definition of A192961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192961.P7004515102547489021

`2*A000045(n+5)-(n²+4*n+10)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192961

/-- `2*A000045(n+5)-(n²+4*n+10)` -/
def P7004515102547489021.Spec : Prop :=
  ∀ n, P7004515102547489021.a n = A192961 n

theorem P7004515102547489021.correct : P7004515102547489021.Spec := by
  intro n
  simp only [A192961]

end A192961

/-! ## A192961.P5327083024037209000

`ogf((x+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192961.P5327083024037209000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, 1] [1, -4, 5, -1, -2, 1] n

end

end A192961.P5327083024037209000

namespace A192961

/-- `ogf((x+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P5327083024037209000.Spec : Prop :=
  ∀ n, P5327083024037209000.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5327083024037209000.correct : P5327083024037209000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P5327083024037209000.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a]

end A192961

/-! ## A192961.P18063663230279102853

`(1-n)²+a(n-1)+a(n-2)+2` with `a(0)=0, a(1)=1`
-/

namespace A192961.P18063663230279102853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)) + 2

end

end A192961.P18063663230279102853

namespace A192961

/-- `(1-n)²+a(n-1)+a(n-2)+2` -/
def P18063663230279102853.Spec : Prop :=
  ∀ n, P18063663230279102853.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18063663230279102853.correct : P18063663230279102853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P18063663230279102853.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a]

end A192961

/-! ## A192961.P14226893954322761528

`a(n-1)+a(n-2)+n*(n-2)+3` with `a(0)=0, a(1)=1`
-/

namespace A192961.P14226893954322761528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (n : ℤ) * ((n : ℤ) - 2)) + 3

end

end A192961.P14226893954322761528

namespace A192961

/-- `a(n-1)+a(n-2)+n*(n-2)+3` -/
def P14226893954322761528.Spec : Prop :=
  ∀ n, P14226893954322761528.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14226893954322761528.correct : P14226893954322761528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P14226893954322761528.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a]

end A192961

/-! ## A192961.P2083155362438841228

`∑[A168193(n)]-n²`
-/

namespace A192961.P2083155362438841228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A192961.P2083155362438841228

namespace A192961

/-- `∑[A168193(n)]-n²` -/
def P2083155362438841228.Spec : Prop :=
  ∀ n, P2083155362438841228.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2083155362438841228.correct : P2083155362438841228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P2083155362438841228.f1, A192961.P2083155362438841228.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A168193, A168193.P10033512296613066054.a]

end A192961

/-! ## A192961.P9429072502006432054

`2*A001891(n)-n²`
-/

namespace A192961.P9429072502006432054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001891 n - (n ^ 2 : ℤ)

end

end A192961.P9429072502006432054

namespace A192961

/-- `2*A001891(n)-n²` -/
def P9429072502006432054.Spec : Prop :=
  ∀ n, P9429072502006432054.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9429072502006432054.correct : P9429072502006432054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P9429072502006432054.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A001891, A001891.P1203612219658713837.a]

end A192961

/-! ## A192961.P8267902029401011459

`A192756(n)+n-n²`
-/

namespace A192961.P8267902029401011459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192756 n + ((n : ℤ) - (n ^ 2 : ℤ))

end

end A192961.P8267902029401011459

namespace A192961

/-- `A192756(n)+n-n²` -/
def P8267902029401011459.Spec : Prop :=
  ∀ n, P8267902029401011459.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8267902029401011459.correct : P8267902029401011459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P8267902029401011459.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A192756, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a]

end A192961

/-! ## A192961.P12178861901673034242

`A064551(n+2)-1+n`
-/

namespace A192961.P12178861901673034242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064551 (n + 2) - 1 + (n : ℤ)

end

end A192961.P12178861901673034242

namespace A192961

/-- `A064551(n+2)-1+n` -/
def P12178861901673034242.Spec : Prop :=
  ∀ n, P12178861901673034242.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12178861901673034242.correct : P12178861901673034242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P12178861901673034242.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A064551, A064551.P14090621973476221920.a]

end A192961

/-! ## A192961.P11917266272463029759

`∑[∑[A019274(n+1)]]+n`
-/

namespace A192961.P11917266272463029759
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192961.P11917266272463029759

namespace A192961

/-- `∑[∑[A019274(n+1)]]+n` -/
def P11917266272463029759.Spec : Prop :=
  ∀ n, P11917266272463029759.a n = A192961 n

end A192961

/-! ## A192961.P5089092355511297126

`∑[∑[A001595(n)-1]]+n`
-/

namespace A192961.P5089092355511297126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192961.P5089092355511297126

namespace A192961

/-- `∑[∑[A001595(n)-1]]+n` -/
def P5089092355511297126.Spec : Prop :=
  ∀ n, P5089092355511297126.a n = A192961 n

end A192961

/-! ## A192961.P7759568560480381071

`A063758(n+1)-(n+2)²`
-/

namespace A192961.P7759568560480381071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063758 (n + 1) - ((n + 2) ^ 2 : ℤ)

end

end A192961.P7759568560480381071

namespace A192961

/-- `A063758(n+1)-(n+2)²` -/
def P7759568560480381071.Spec : Prop :=
  ∀ n, P7759568560480381071.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7759568560480381071.correct : P7759568560480381071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P7759568560480381071.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A063758, A063758.P12177100464744199742.a]

end A192961

/-! ## A192961.P18284003792918336411

`2*A000128(n+1)-(n+2)`
-/

namespace A192961.P18284003792918336411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000128 (n + 1) - (n + 2 : ℤ)

end

end A192961.P18284003792918336411

namespace A192961

/-- `2*A000128(n+1)-(n+2)` -/
def P18284003792918336411.Spec : Prop :=
  ∀ n, P18284003792918336411.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18284003792918336411.correct : P18284003792918336411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P18284003792918336411.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A000128, A000128.P1880563133878962042.a]

end A192961

/-! ## A192961.P12514504686053951503

`∑[A078642(n+1)]-(n+2)²`
-/

namespace A192961.P12514504686053951503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078642 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 2) ^ 2 : ℤ)

end

end A192961.P12514504686053951503

namespace A192961

/-- `∑[A078642(n+1)]-(n+2)²` -/
def P12514504686053951503.Spec : Prop :=
  ∀ n, P12514504686053951503.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12514504686053951503.correct : P12514504686053951503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P12514504686053951503.f1, A192961.P12514504686053951503.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A078642, A078642.P10542729900721948604.a]

end A192961

/-! ## A192961.P17612276191325771005

`∑[A068922(n+2)]-(n+2)²`
-/

namespace A192961.P17612276191325771005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068922 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 2) ^ 2 : ℤ)

end

end A192961.P17612276191325771005

namespace A192961

/-- `∑[A068922(n+2)]-(n+2)²` -/
def P17612276191325771005.Spec : Prop :=
  ∀ n, P17612276191325771005.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17612276191325771005.correct : P17612276191325771005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P17612276191325771005.f1, A192961.P17612276191325771005.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A068922, A068922.P4974104702800734513.a]

end A192961

/-! ## A192961.P11454136679624067141

`∑[A055389(n+3)]-(n+2)²`
-/

namespace A192961.P11454136679624067141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 2) ^ 2 : ℤ)

end

end A192961.P11454136679624067141

namespace A192961

/-- `∑[A055389(n+3)]-(n+2)²` -/
def P11454136679624067141.Spec : Prop :=
  ∀ n, P11454136679624067141.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11454136679624067141.correct : P11454136679624067141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P11454136679624067141.f1, A192961.P11454136679624067141.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A055389, A055389.P6564026117531553464.a]

end A192961

/-! ## A192961.P12834097948538284872

`∑[A128588(n+3)]-(n+2)²`
-/

namespace A192961.P12834097948538284872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128588 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 2) ^ 2 : ℤ)

end

end A192961.P12834097948538284872

namespace A192961

/-- `∑[A128588(n+3)]-(n+2)²` -/
def P12834097948538284872.Spec : Prop :=
  ∀ n, P12834097948538284872.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12834097948538284872.correct : P12834097948538284872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P12834097948538284872.f1, A192961.P12834097948538284872.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A128588, A128588.P3651552534347073619.a]

end A192961

/-! ## A192961.P5222340065222760323

`∑[2*A000045(n+3)]-(n+2)²`
-/

namespace A192961.P5222340065222760323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 2) ^ 2 : ℤ)

end

end A192961.P5222340065222760323

namespace A192961

/-- `∑[2*A000045(n+3)]-(n+2)²` -/
def P5222340065222760323.Spec : Prop :=
  ∀ n, P5222340065222760323.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5222340065222760323.correct : P5222340065222760323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P5222340065222760323.f1, A192961.P5222340065222760323.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a]

end A192961

/-! ## A192961.P11559266521990766758

`∑[∑[2*(A000045(n+1)-1)]]+n`
-/

namespace A192961.P11559266521990766758
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 (n + 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192961.P11559266521990766758

namespace A192961

/-- `∑[∑[2*(A000045(n+1)-1)]]+n` -/
def P11559266521990766758.Spec : Prop :=
  ∀ n, P11559266521990766758.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11559266521990766758.correct : P11559266521990766758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P11559266521990766758.f2, A192961.P11559266521990766758.f1, A192961.P11559266521990766758.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a]

end A192961

/-! ## A192961.P13711636196225077198

`A163250(n)+A001911(n)`
-/

namespace A192961.P13711636196225077198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n + A001911 n

end

end A192961.P13711636196225077198

namespace A192961

/-- `A163250(n)+A001911(n)` -/
def P13711636196225077198.Spec : Prop :=
  ∀ n, P13711636196225077198.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13711636196225077198.correct : P13711636196225077198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P13711636196225077198.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A001911, A001911.P2299546665043418976.a, A163250, A163250.P709852108617925705.a]

end A192961

/-! ## A192961.P4122617534628854553

`A192751(n)+A014283(n)`
-/

namespace A192961.P4122617534628854553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192751 n + A014283 n

end

end A192961.P4122617534628854553

namespace A192961

/-- `A192751(n)+A014283(n)` -/
def P4122617534628854553.Spec : Prop :=
  ∀ n, P4122617534628854553.a n = A192961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4122617534628854553.correct : P4122617534628854553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192961] [A192961.P4122617534628854553.a, A192961.P7004515102547489021.a] [A000045, A000045.P11838749114346432762.a, A014283, A014283.P650192608423277431.a, A192751, A192751.P18364548189008274517.a]

end A192961

/-!
# A192962: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192962, the canonical program `A192962.P1498123101962715990` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192962 has offset 1).

The definition of A192962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192962.P2774323770695666889

`ogf((1-x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192962.P2774323770695666889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3, -1] [1, -3, 2, 1, -1] n

end

end A192962.P2774323770695666889

namespace A192962

/-- `ogf((1-x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P2774323770695666889.Spec : Prop :=
  ∀ n, P2774323770695666889.a n = A192962 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2774323770695666889.correct : P2774323770695666889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192962, Nat.add_sub_cancel, A192962.P2774323770695666889.a, A192962.P1498123101962715990.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192962

/-! ## A192962.P1317965443592677241

`3*A000045(n+2)+4*A000045(n+1)-2*(n+3)`
-/

namespace A192962.P1317965443592677241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 (n + 2) + 4 * A000045 (n + 1) - (2 * (n + 3) : ℤ)

end

end A192962.P1317965443592677241

namespace A192962

/-- `3*A000045(n+2)+4*A000045(n+1)-2*(n+3)` -/
def P1317965443592677241.Spec : Prop :=
  ∀ n, P1317965443592677241.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1317965443592677241.correct : P1317965443592677241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P1317965443592677241.a, A192962.P1498123101962715990.a] [A000045, A000045.P11838749114346432762.a]

end A192962

/-! ## A192962.P1498123101962715990

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=15`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192962

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P1498123101962715990.Spec : Prop :=
  ∀ n, P1498123101962715990.a n = A192962 (n + 1)

theorem P1498123101962715990.correct : P1498123101962715990.Spec := by
  intro n
  simp only [A192962, Nat.add_sub_cancel]

end A192962

/-! ## A192962.P6309099485298958358

`∑[2+a(n-1)+a(n-2)]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A192962.P6309099485298958358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5] fun n f1 =>
  2 + f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192962.P6309099485298958358

namespace A192962

/-- `∑[2+a(n-1)+a(n-2)]` -/
def P6309099485298958358.Spec : Prop :=
  ∀ n, (P6309099485298958358.a n : ℤ) = A192962 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6309099485298958358.correct : P6309099485298958358.Spec := by
  sequence_tactic Tactics.keepers_merged [A192962] [A192962.P6309099485298958358.f1, A192962.P6309099485298958358.a, A192962.P1498123101962715990.a] []

end A192962

/-! ## A192962.P23289762386612655

`2*n+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A192962.P23289762386612655
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * n + (a (n - 1) + a (n - 2))

end

end A192962.P23289762386612655

namespace A192962

/-- `2*n+a(n-1)+a(n-2)` -/
def P23289762386612655.Spec : Prop :=
  ∀ n, (P23289762386612655.a n : ℤ) = A192962 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P23289762386612655.correct : P23289762386612655.Spec := by
  sequence_tactic Tactics.keepers_merged [A192962] [A192962.P23289762386612655.a, A192962.P1498123101962715990.a] []

end A192962

/-! ## A192962.P1732635745095706612

`a(n-1)+a(n-2)+n+n` with `a(0)=1, a(1)=2`
-/

namespace A192962.P1732635745095706612
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 2) + n + n)

end

end A192962.P1732635745095706612

namespace A192962

/-- `a(n-1)+a(n-2)+n+n` -/
def P1732635745095706612.Spec : Prop :=
  ∀ n, (P1732635745095706612.a n : ℤ) = A192962 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1732635745095706612.correct : P1732635745095706612.Spec := by
  sequence_tactic Tactics.keepers_merged [A192962] [A192962.P1732635745095706612.a, A192962.P1498123101962715990.a] []

end A192962

/-! ## A192962.P1467117069451446508

`n-∑[a(n-1)-(3-a(n-2))]` with `a(0)=-1, a(1)=0`
-/

namespace A192962.P1467117069451446508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192962.P1467117069451446508

namespace A192962

/-- `n-∑[a(n-1)-(3-a(n-2))]` -/
def P1467117069451446508.Spec : Prop :=
  ∀ n, P1467117069451446508.a n = A192962 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1467117069451446508.correct : P1467117069451446508.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192962] [A192962.P1467117069451446508.f1, A192962.P1467117069451446508.a, A192962.P1498123101962715990.a] []

end A192962

/-! ## A192962.P4298190637893586559

`3*n-(n-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A192962.P4298190637893586559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 * n : ℤ) - ((n : ℤ) - a (n - 1) - a (n - 2))

end

end A192962.P4298190637893586559

namespace A192962

/-- `3*n-(n-a(n-1)-a(n-2))` -/
def P4298190637893586559.Spec : Prop :=
  ∀ n, P4298190637893586559.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4298190637893586559.correct : P4298190637893586559.Spec := by
  sequence_tactic Tactics.keepers_merged [A192962] [A192962.P4298190637893586559.a, A192962.P1498123101962715990.a] []

end A192962

/-! ## A192962.P215387091568891386

`A022120(n+1)-2*(n+3)`
-/

namespace A192962.P215387091568891386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 (n + 1) - (2 * (n + 3) : ℤ)

end

end A192962.P215387091568891386

namespace A192962

/-- `A022120(n+1)-2*(n+3)` -/
def P215387091568891386.Spec : Prop :=
  ∀ n, P215387091568891386.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P215387091568891386.correct : P215387091568891386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P215387091568891386.a, A192962.P1498123101962715990.a] [A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A192962

/-! ## A192962.P6264893671839192772

`A187891(n+3)-(2*n+7)`
-/

namespace A192962.P6264893671839192772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 (n + 3) - (2 * n + 7 : ℤ)

end

end A192962.P6264893671839192772

namespace A192962

/-- `A187891(n+3)-(2*n+7)` -/
def P6264893671839192772.Spec : Prop :=
  ∀ n, P6264893671839192772.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6264893671839192772.correct : P6264893671839192772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P6264893671839192772.a, A192962.P1498123101962715990.a] [A187891, A187891.P13631464360419839394.a]

end A192962

/-! ## A192962.P3360959071844321695

`A001891(n)+A001595(n)`
-/

namespace A192962.P3360959071844321695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + A001595 n

end

end A192962.P3360959071844321695

namespace A192962

/-- `A001891(n)+A001595(n)` -/
def P3360959071844321695.Spec : Prop :=
  ∀ n, P3360959071844321695.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3360959071844321695.correct : P3360959071844321695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P3360959071844321695.a, A192962.P1498123101962715990.a] [A001595, A001595.P7415644279485961533.a, A001891, A001891.P1203612219658713837.a]

end A192962

/-! ## A192962.P9086275877832564163

`A030119(n)+A001924(n)`
-/

namespace A192962.P9086275877832564163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 n + A001924 n

end

end A192962.P9086275877832564163

namespace A192962

/-- `A030119(n)+A001924(n)` -/
def P9086275877832564163.Spec : Prop :=
  ∀ n, P9086275877832564163.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9086275877832564163.correct : P9086275877832564163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P9086275877832564163.a, A192962.P1498123101962715990.a] [A001924, A001924.P6748893244149044388.a, A030119, A030119.P11249973913337593535.a]

end A192962

/-! ## A192962.P7107146085629612972

`A192956(n)+A001610(n)`
-/

namespace A192962.P7107146085629612972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A001610 n

end

end A192962.P7107146085629612972

namespace A192962

/-- `A192956(n)+A001610(n)` -/
def P7107146085629612972.Spec : Prop :=
  ∀ n, P7107146085629612972.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7107146085629612972.correct : P7107146085629612972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P7107146085629612972.a, A192962.P1498123101962715990.a] [A001610, A001610.P768124038299274592.a, A192956, A192956.P5250262210065637541.a]

end A192962

/-! ## A192962.P6277220599924332374

`A192979(n)+A001911(n)`
-/

namespace A192962.P6277220599924332374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n + A001911 n

end

end A192962.P6277220599924332374

namespace A192962

/-- `A192979(n)+A001911(n)` -/
def P6277220599924332374.Spec : Prop :=
  ∀ n, P6277220599924332374.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6277220599924332374.correct : P6277220599924332374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P6277220599924332374.a, A192962.P1498123101962715990.a] [A001911, A001911.P2299546665043418976.a, A192979, A192979.P5333389634435802646.a, A000045, A000045.P11838749114346432762.a]

end A192962

/-! ## A192962.P11062520835920221621

`A192958(n)+A022308(n)`
-/

namespace A192962.P11062520835920221621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192958 n + A022308 n

end

end A192962.P11062520835920221621

namespace A192962

/-- `A192958(n)+A022308(n)` -/
def P11062520835920221621.Spec : Prop :=
  ∀ n, P11062520835920221621.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11062520835920221621.correct : P11062520835920221621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P11062520835920221621.a, A192962.P1498123101962715990.a] [A022308, A022308.P3901341239502445022.a, A192958, A192958.P1520078472035309085.a]

end A192962

/-! ## A192962.P1607584334068097649

`A210729(n)+A065220(n)`
-/

namespace A192962.P1607584334068097649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210729 n + A065220 n

end

end A192962.P1607584334068097649

namespace A192962

/-- `A210729(n)+A065220(n)` -/
def P1607584334068097649.Spec : Prop :=
  ∀ n, P1607584334068097649.a n = A192962 (n + 1)

end A192962

/-! ## A192962.P9468470123086543713

`A210677(n)+A104161(n)`
-/

namespace A192962.P9468470123086543713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A104161 n

end

end A192962.P9468470123086543713

namespace A192962

/-- `A210677(n)+A104161(n)` -/
def P9468470123086543713.Spec : Prop :=
  ∀ n, P9468470123086543713.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9468470123086543713.correct : P9468470123086543713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P9468470123086543713.a, A192962.P1498123101962715990.a] [A104161, A104161.P5632195011433953415.a, A210677, A210677.P3032730701818167226.a]

end A192962

/-! ## A192962.P17970927598146618637

`A210730(n)+A131269(n)`
-/

namespace A192962.P17970927598146618637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A131269 n

end

end A192962.P17970927598146618637

namespace A192962

/-- `A210730(n)+A131269(n)` -/
def P17970927598146618637.Spec : Prop :=
  ∀ n, P17970927598146618637.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17970927598146618637.correct : P17970927598146618637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P17970927598146618637.a, A192962.P1498123101962715990.a] [A131269, A131269.P8359004647041134044.a, A210730, A210730.P6473718467525883520.a]

end A192962

/-! ## A192962.P16275337780319144124

`A027181(n)-A000045(n)`
-/

namespace A192962.P16275337780319144124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027181 n - A000045 n

end

end A192962.P16275337780319144124

namespace A192962

/-- `A027181(n)-A000045(n)` -/
def P16275337780319144124.Spec : Prop :=
  ∀ n, P16275337780319144124.a n = A192962 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16275337780319144124.correct : P16275337780319144124.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192962] [A192962.P16275337780319144124.a, A192962.P1498123101962715990.a] [A000045, A000045.P11838749114346432762.a, A027181, A027181.P222487844041274355.a, A000032, A000032.P8352177345629330861.a]

end A192962

/-! ## A192962.P14730607351187727645

`∑[A014739(n)]-A000045(n)`
-/

namespace A192962.P14730607351187727645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000045 n

end

end A192962.P14730607351187727645

namespace A192962

/-- `∑[A014739(n)]-A000045(n)` -/
def P14730607351187727645.Spec : Prop :=
  ∀ n, P14730607351187727645.a n = A192962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14730607351187727645.correct : P14730607351187727645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192962] [A192962.P14730607351187727645.f1, A192962.P14730607351187727645.a, A192962.P1498123101962715990.a] [A000045, A000045.P11838749114346432762.a, A014739, A014739.P6366722670631811608.a]

end A192962

/-!
# A192963: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192963, the canonical program `A192963.P4649034701834742543` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192963 has offset 0).

The definition of A192963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192963.P9144588850569712622

`3*A000045(n+3)+4*A000045(n+2)-(n²+5*n+10)`
-/

namespace A192963.P9144588850569712622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 (n + 3) + 4 * A000045 (n + 2) - (n ^ 2 + 5 * n + 10 : ℤ)

end

end A192963.P9144588850569712622

namespace A192963

/-- `3*A000045(n+3)+4*A000045(n+2)-(n²+5*n+10)` -/
def P9144588850569712622.Spec : Prop :=
  ∀ n, P9144588850569712622.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9144588850569712622.correct : P9144588850569712622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P9144588850569712622.a, A192963.P4649034701834742543.a] [A000045, A000045.P11838749114346432762.a]

end A192963

/-! ## A192963.P14968284102263152738

`ogf((x-x^2+3x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192963.P14968284102263152738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 3, -1] [1, -4, 5, -1, -2, 1] n

end

end A192963.P14968284102263152738

namespace A192963

/-- `ogf((x-x^2+3x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P14968284102263152738.Spec : Prop :=
  ∀ n, P14968284102263152738.a n = A192963 n

/-- Found by the tactic `generating_function`. -/
theorem P14968284102263152738.correct : P14968284102263152738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192963, Nat.add_sub_cancel, A192963.P14968284102263152738.a, A192963.P4649034701834742543.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192963

/-! ## A192963.P4649034701834742543

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=10, a(4)=25`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192963

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P4649034701834742543.Spec : Prop :=
  ∀ n, P4649034701834742543.a n = A192963 n

theorem P4649034701834742543.correct : P4649034701834742543.Spec := by
  intro n
  simp only [A192963]

end A192963

/-! ## A192963.P4252936454601104522

`a(n-1)+a(n-2)+n²-n` with `a(0)=0, a(1)=1`
-/

namespace A192963.P4252936454601104522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + ((n ^ 2 : ℤ) - (n : ℤ)))

end

end A192963.P4252936454601104522

namespace A192963

/-- `a(n-1)+a(n-2)+n²-n` -/
def P4252936454601104522.Spec : Prop :=
  ∀ n, P4252936454601104522.a n = A192963 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4252936454601104522.correct : P4252936454601104522.Spec := by
  sequence_tactic Tactics.keepers_merged [A192963] [A192963.P4252936454601104522.a, A192963.P4649034701834742543.a] []

end A192963

/-! ## A192963.P6453794109572242826

`a(n-1)-(n-a(n-2)-n²)` with `a(0)=0, a(1)=1`
-/

namespace A192963.P6453794109572242826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - ((n : ℤ) - a (n - 2) - (n ^ 2 : ℤ))

end

end A192963.P6453794109572242826

namespace A192963

/-- `a(n-1)-(n-a(n-2)-n²)` -/
def P6453794109572242826.Spec : Prop :=
  ∀ n, P6453794109572242826.a n = A192963 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6453794109572242826.correct : P6453794109572242826.Spec := by
  sequence_tactic Tactics.keepers_merged [A192963] [A192963.P6453794109572242826.a, A192963.P4649034701834742543.a] []

end A192963

/-! ## A192963.P10381163543046541447

`∑[∑[a(n-1)+a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=5`
-/

namespace A192963.P10381163543046541447
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 5] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192963.P10381163543046541447

namespace A192963

/-- `∑[∑[a(n-1)+a(n-2)+2]]` -/
def P10381163543046541447.Spec : Prop :=
  ∀ n, (P10381163543046541447.a n : ℤ) = A192963 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10381163543046541447.correct : P10381163543046541447.Spec := by
  sequence_tactic Tactics.keepers_merged [A192963] [A192963.P10381163543046541447.f2, A192963.P10381163543046541447.f1, A192963.P10381163543046541447.a, A192963.P4649034701834742543.a] []

end A192963

/-! ## A192963.P7955389248760670884

`a(n-2)+a(n-1)+n*(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A192963.P7955389248760670884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + a (n - 1) + (n : ℤ) * ((n : ℤ) - 1)

end

end A192963.P7955389248760670884

namespace A192963

/-- `a(n-2)+a(n-1)+n*(n-1)` -/
def P7955389248760670884.Spec : Prop :=
  ∀ n, P7955389248760670884.a n = A192963 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7955389248760670884.correct : P7955389248760670884.Spec := by
  sequence_tactic Tactics.keepers_merged [A192963] [A192963.P7955389248760670884.a, A192963.P4649034701834742543.a] []

end A192963

/-! ## A192963.P14071691176392691305

`a(n-1)-(n*(1-n)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A192963.P14071691176392691305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - ((n : ℤ) * (1 - (n : ℤ)) - a (n - 2))

end

end A192963.P14071691176392691305

namespace A192963

/-- `a(n-1)-(n*(1-n)-a(n-2))` -/
def P14071691176392691305.Spec : Prop :=
  ∀ n, P14071691176392691305.a n = A192963 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14071691176392691305.correct : P14071691176392691305.Spec := by
  sequence_tactic Tactics.keepers_merged [A192963] [A192963.P14071691176392691305.a, A192963.P4649034701834742543.a] []

end A192963

/-! ## A192963.P1914754486615740553

`A192962(n+2)-(n+1)*(n+2)`
-/

namespace A192963.P1914754486615740553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192962 (n + 2) - ((n + 1) * (n + 2) : ℤ)

end

end A192963.P1914754486615740553

namespace A192963

/-- `A192962(n+2)-(n+1)*(n+2)` -/
def P1914754486615740553.Spec : Prop :=
  ∀ n, P1914754486615740553.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1914754486615740553.correct : P1914754486615740553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P1914754486615740553.a, A192963.P4649034701834742543.a] [A192962, A192962.P1498123101962715990.a]

end A192963

/-! ## A192963.P5370065651880381324

`A192756(n)+A014283(n)`
-/

namespace A192963.P5370065651880381324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192756 n + A014283 n

end

end A192963.P5370065651880381324

namespace A192963

/-- `A192756(n)+A014283(n)` -/
def P5370065651880381324.Spec : Prop :=
  ∀ n, P5370065651880381324.a n = A192963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5370065651880381324.correct : P5370065651880381324.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192963] [A192963.P5370065651880381324.a, A192963.P4649034701834742543.a] [A014283, A014283.P650192608423277431.a, A192756, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a, A000045, A000045.P11838749114346432762.a]

end A192963

/-! ## A192963.P9290262087431347872

`A192961(n)+A065220(n)`
-/

namespace A192963.P9290262087431347872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192961 n + A065220 n

end

end A192963.P9290262087431347872

namespace A192963

/-- `A192961(n)+A065220(n)` -/
def P9290262087431347872.Spec : Prop :=
  ∀ n, P9290262087431347872.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9290262087431347872.correct : P9290262087431347872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P9290262087431347872.a, A192963.P4649034701834742543.a] [A065220, A065220.P6653459094866898540.a, A192961, A192961.P7004515102547489021.a, A000045, A000045.P11838749114346432762.a]

end A192963

/-! ## A192963.P9209445790786145339

`A163250(n)+A104161(n)`
-/

namespace A192963.P9209445790786145339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n + A104161 n

end

end A192963.P9209445790786145339

namespace A192963

/-- `A163250(n)+A104161(n)` -/
def P9209445790786145339.Spec : Prop :=
  ∀ n, P9209445790786145339.a n = A192963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9209445790786145339.correct : P9209445790786145339.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192963] [A192963.P9209445790786145339.a, A192963.P4649034701834742543.a] [A104161, A104161.P5632195011433953415.a, A163250, A163250.P709852108617925705.a, A000045, A000045.P11838749114346432762.a]

end A192963

/-! ## A192963.P9169373272732350569

`∑[A192956(n)]-A192967(n)`
-/

namespace A192963.P9169373272732350569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A192967 n

end

end A192963.P9169373272732350569

namespace A192963

/-- `∑[A192956(n)]-A192967(n)` -/
def P9169373272732350569.Spec : Prop :=
  ∀ n, P9169373272732350569.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9169373272732350569.correct : P9169373272732350569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P9169373272732350569.f1, A192963.P9169373272732350569.a, A192963.P4649034701834742543.a] [A192956, A192956.P5250262210065637541.a, A192967, A192967.P321848668491388483.a]

end A192963

/-! ## A192963.P13996308311736094199

`∑[A192964(n)]-A212804(n)`
-/

namespace A192963.P13996308311736094199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A212804 n

end

end A192963.P13996308311736094199

namespace A192963

/-- `∑[A192964(n)]-A212804(n)` -/
def P13996308311736094199.Spec : Prop :=
  ∀ n, P13996308311736094199.a n = A192963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13996308311736094199.correct : P13996308311736094199.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192963] [A192963.P13996308311736094199.f1, A192963.P13996308311736094199.a, A192963.P4649034701834742543.a] [A192964, A192964.P13304285455171180663.a, A212804, A212804.P11720252403142705008.a]

end A192963

/-! ## A192963.P13171144600015941898

`A192978(n)-A000071(n+1)`
-/

namespace A192963.P13171144600015941898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n - A000071 (n + 1)

end

end A192963.P13171144600015941898

namespace A192963

/-- `A192978(n)-A000071(n+1)` -/
def P13171144600015941898.Spec : Prop :=
  ∀ n, P13171144600015941898.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13171144600015941898.correct : P13171144600015941898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P13171144600015941898.a, A192963.P4649034701834742543.a] [A000071, A000071.P17543778731970887199.a, A192978, A192978.P14549414284370388916.a, A000045, A000045.P11838749114346432762.a]

end A192963

/-! ## A192963.P11756753607034368422

`A192957(n+1)-A192967(n)`
-/

namespace A192963.P11756753607034368422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 (n + 1) - A192967 n

end

end A192963.P11756753607034368422

namespace A192963

/-- `A192957(n+1)-A192967(n)` -/
def P11756753607034368422.Spec : Prop :=
  ∀ n, P11756753607034368422.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11756753607034368422.correct : P11756753607034368422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P11756753607034368422.a, A192963.P4649034701834742543.a] [A192957, A192957.P14047798998843541460.a, A192967, A192967.P321848668491388483.a]

end A192963

/-! ## A192963.P18105274265142527295

`2*A192966(n)-A000045(n)`
-/

namespace A192963.P18105274265142527295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192966 n - A000045 n

end

end A192963.P18105274265142527295

namespace A192963

/-- `2*A192966(n)-A000045(n)` -/
def P18105274265142527295.Spec : Prop :=
  ∀ n, P18105274265142527295.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18105274265142527295.correct : P18105274265142527295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P18105274265142527295.a, A192963.P4649034701834742543.a] [A000045, A000045.P11838749114346432762.a, A192966, A192966.P5720599041917744151.a]

end A192963

/-! ## A192963.P10662655410744022529

`A001891(n)+A192982(n)-n`
-/

namespace A192963.P10662655410744022529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + (A192982 n - (n : ℤ))

end

end A192963.P10662655410744022529

namespace A192963

/-- `A001891(n)+A192982(n)-n` -/
def P10662655410744022529.Spec : Prop :=
  ∀ n, P10662655410744022529.a n = A192963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10662655410744022529.correct : P10662655410744022529.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192963] [A192963.P10662655410744022529.a, A192963.P4649034701834742543.a] [A001891, A001891.P1203612219658713837.a, A192982, A192982.P12608139304124315547.a]

end A192963

/-! ## A192963.P16426411676860764769

`A192978(n)+1-∑[A212804(n)]`
-/

namespace A192963.P16426411676860764769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192963.P16426411676860764769

namespace A192963

/-- `A192978(n)+1-∑[A212804(n)]` -/
def P16426411676860764769.Spec : Prop :=
  ∀ n, P16426411676860764769.a n = A192963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16426411676860764769.correct : P16426411676860764769.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192963] [A192963.P16426411676860764769.f1, A192963.P16426411676860764769.a, A192963.P4649034701834742543.a] [A192978, A192978.P14549414284370388916.a, A212804, A212804.P11720252403142705008.a]

end A192963

/-! ## A192963.P11901268009202925232

`A001891(n)+A192951(n)-n²`
-/

namespace A192963.P11901268009202925232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + (A192951 n - (n ^ 2 : ℤ))

end

end A192963.P11901268009202925232

namespace A192963

/-- `A001891(n)+A192951(n)-n²` -/
def P11901268009202925232.Spec : Prop :=
  ∀ n, P11901268009202925232.a n = A192963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11901268009202925232.correct : P11901268009202925232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192963] [A192963.P11901268009202925232.a, A192963.P4649034701834742543.a] [A001891, A001891.P1203612219658713837.a, A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192963

/-!
# A192964: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192964, the canonical program `A192964.P13304285455171180663` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192964 has offset 0).

The definition of A192964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192964.P85149570657997762

`ogf((1-3x+5x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192964.P85149570657997762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5, -1] [1, -3, 2, 1, -1] n

end

end A192964.P85149570657997762

namespace A192964

/-- `ogf((1-3x+5x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P85149570657997762.Spec : Prop :=
  ∀ n, P85149570657997762.a n = A192964 n

/-- Found by the tactic `generating_function`. -/
theorem P85149570657997762.correct : P85149570657997762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192964, Nat.add_sub_cancel, A192964.P85149570657997762.a, A192964.P13304285455171180663.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192964

/-! ## A192964.P2721577338392125821

`A000045(n+3)+3*A000045(n+1)-2*(n+2)`
-/

namespace A192964.P2721577338392125821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 3 * A000045 (n + 1) - (2 * (n + 2) : ℤ)

end

end A192964.P2721577338392125821

namespace A192964

/-- `A000045(n+3)+3*A000045(n+1)-2*(n+2)` -/
def P2721577338392125821.Spec : Prop :=
  ∀ n, P2721577338392125821.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2721577338392125821.correct : P2721577338392125821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P2721577338392125821.a, A192964.P13304285455171180663.a] [A000045, A000045.P11838749114346432762.a]

end A192964

/-! ## A192964.P13304285455171180663

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192964

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P13304285455171180663.Spec : Prop :=
  ∀ n, P13304285455171180663.a n = A192964 n

theorem P13304285455171180663.correct : P13304285455171180663.Spec := by
  intro n
  simp only [A192964]

end A192964

/-! ## A192964.P11976414112171258892

`∑[a(n-1)+2+a(n-2)]` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A192964.P11976414112171258892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n f1 =>
  f1 (n - 1) + 2 + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192964.P11976414112171258892

namespace A192964

/-- `∑[a(n-1)+2+a(n-2)]` -/
def P11976414112171258892.Spec : Prop :=
  ∀ n, P11976414112171258892.a n = A192964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11976414112171258892.correct : P11976414112171258892.Spec := by
  sequence_tactic Tactics.keepers_merged [A192964] [A192964.P11976414112171258892.f1, A192964.P11976414112171258892.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P18138647131933397186

`2*(a(n-1)+1)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A192964.P18138647131933397186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  2 * (a (n - 1) + 1) - a (n - 3)

end

end A192964.P18138647131933397186

namespace A192964

/-- `2*(a(n-1)+1)-a(n-3)` -/
def P18138647131933397186.Spec : Prop :=
  ∀ n, P18138647131933397186.a n = A192964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18138647131933397186.correct : P18138647131933397186.Spec := by
  sequence_tactic Tactics.keepers_merged [A192964] [A192964.P18138647131933397186.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P10734664049275853244

`2*a(n-1)-(a(n-3)-2)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A192964.P10734664049275853244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 2)

end

end A192964.P10734664049275853244

namespace A192964

/-- `2*a(n-1)-(a(n-3)-2)` -/
def P10734664049275853244.Spec : Prop :=
  ∀ n, P10734664049275853244.a n = A192964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10734664049275853244.correct : P10734664049275853244.Spec := by
  sequence_tactic Tactics.keepers_merged [A192964] [A192964.P10734664049275853244.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P9803949726889116860

`n-∑[a(n-1)-(3-a(n-2))]` with `a(0)=-1, a(1)=2`
-/

namespace A192964.P9803949726889116860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192964.P9803949726889116860

namespace A192964

/-- `n-∑[a(n-1)-(3-a(n-2))]` -/
def P9803949726889116860.Spec : Prop :=
  ∀ n, P9803949726889116860.a n = A192964 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9803949726889116860.correct : P9803949726889116860.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192964] [A192964.P9803949726889116860.f1, A192964.P9803949726889116860.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P4587681026075100526

`a(n-1)-2+a(n-2)+n+n` with `a(0)=1, a(1)=0`
-/

namespace A192964.P4587681026075100526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - 2 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A192964.P4587681026075100526

namespace A192964

/-- `a(n-1)-2+a(n-2)+n+n` -/
def P4587681026075100526.Spec : Prop :=
  ∀ n, P4587681026075100526.a n = A192964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4587681026075100526.correct : P4587681026075100526.Spec := by
  sequence_tactic Tactics.keepers_merged [A192964] [A192964.P4587681026075100526.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P6319128242266872903

`a(n-1)-(2-a(n-2)-n-n)` with `a(0)=1, a(1)=0`
-/

namespace A192964.P6319128242266872903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - (2 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A192964.P6319128242266872903

namespace A192964

/-- `a(n-1)-(2-a(n-2)-n-n)` -/
def P6319128242266872903.Spec : Prop :=
  ∀ n, P6319128242266872903.a n = A192964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6319128242266872903.correct : P6319128242266872903.Spec := by
  sequence_tactic Tactics.keepers_merged [A192964] [A192964.P6319128242266872903.a, A192964.P13304285455171180663.a] []

end A192964

/-! ## A192964.P11146670230769197717

`A210677(n)-n`
-/

namespace A192964.P11146670230769197717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n - (n : ℤ)

end

end A192964.P11146670230769197717

namespace A192964

/-- `A210677(n)-n` -/
def P11146670230769197717.Spec : Prop :=
  ∀ n, P11146670230769197717.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11146670230769197717.correct : P11146670230769197717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P11146670230769197717.a, A192964.P13304285455171180663.a] [A210677, A210677.P3032730701818167226.a]

end A192964

/-! ## A192964.P8862539836786969217

`A210730(n)+1-n`
-/

namespace A192964.P8862539836786969217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + (1 - (n : ℤ))

end

end A192964.P8862539836786969217

namespace A192964

/-- `A210730(n)+1-n` -/
def P8862539836786969217.Spec : Prop :=
  ∀ n, P8862539836786969217.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8862539836786969217.correct : P8862539836786969217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P8862539836786969217.a, A192964.P13304285455171180663.a] [A210730, A210730.P6473718467525883520.a]

end A192964

/-! ## A192964.P7658308458385797848

`A182415(n)-2*n`
-/

namespace A192964.P7658308458385797848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n - (2 * n : ℤ)

end

end A192964.P7658308458385797848

namespace A192964

/-- `A182415(n)-2*n` -/
def P7658308458385797848.Spec : Prop :=
  ∀ n, P7658308458385797848.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7658308458385797848.correct : P7658308458385797848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P7658308458385797848.a, A192964.P13304285455171180663.a] [A182415, A182415.P17969464901256259987.a]

end A192964

/-! ## A192964.P4891486013584326557

`A171237(n)-Δ[n²]`
-/

namespace A192964.P4891486013584326557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A192964.P4891486013584326557

namespace A192964

/-- `A171237(n)-Δ[n²]` -/
def P4891486013584326557.Spec : Prop :=
  ∀ n, P4891486013584326557.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4891486013584326557.correct : P4891486013584326557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P4891486013584326557.f1, A192964.P4891486013584326557.a, A192964.P13304285455171180663.a] [A171237, A171237.P626281817406296960.a]

end A192964

/-! ## A192964.P1567200640267529336

`A022095(n+1)-2*(n+2)`
-/

namespace A192964.P1567200640267529336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (n + 1) - (2 * (n + 2) : ℤ)

end

end A192964.P1567200640267529336

namespace A192964

/-- `A022095(n+1)-2*(n+2)` -/
def P1567200640267529336.Spec : Prop :=
  ∀ n, P1567200640267529336.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1567200640267529336.correct : P1567200640267529336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P1567200640267529336.a, A192964.P13304285455171180663.a] [A022095, A022095.P17672997871501638119.a]

end A192964

/-! ## A192964.P14333653853893651896

`A022309(n+1)-(2*n+3)`
-/

namespace A192964.P14333653853893651896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022309 (n + 1) - (2 * n + 3 : ℤ)

end

end A192964.P14333653853893651896

namespace A192964

/-- `A022309(n+1)-(2*n+3)` -/
def P14333653853893651896.Spec : Prop :=
  ∀ n, P14333653853893651896.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14333653853893651896.correct : P14333653853893651896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P14333653853893651896.a, A192964.P13304285455171180663.a] [A022309, A022309.P16069793036239963023.a]

end A192964

/-! ## A192964.P16309525898242739063

`A192979(n)-A000045(n)`
-/

namespace A192964.P16309525898242739063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n - A000045 n

end

end A192964.P16309525898242739063

namespace A192964

/-- `A192979(n)-A000045(n)` -/
def P16309525898242739063.Spec : Prop :=
  ∀ n, P16309525898242739063.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16309525898242739063.correct : P16309525898242739063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P16309525898242739063.a, A192964.P13304285455171180663.a] [A000045, A000045.P11838749114346432762.a, A192979, A192979.P5333389634435802646.a]

end A192964

/-! ## A192964.P11741447957251130045

`A192969(n)-A002062(n)`
-/

namespace A192964.P11741447957251130045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - A002062 n

end

end A192964.P11741447957251130045

namespace A192964

/-- `A192969(n)-A002062(n)` -/
def P11741447957251130045.Spec : Prop :=
  ∀ n, P11741447957251130045.a n = A192964 n

end A192964

/-! ## A192964.P10686432281679692146

`A065220(n+1)+A030119(n)`
-/

namespace A192964.P10686432281679692146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 (n + 1) + A030119 n

end

end A192964.P10686432281679692146

namespace A192964

/-- `A065220(n+1)+A030119(n)` -/
def P10686432281679692146.Spec : Prop :=
  ∀ n, P10686432281679692146.a n = A192964 n

end A192964

/-! ## A192964.P7768119352583859248

`A192981(n)+A000071(n+1)`
-/

namespace A192964.P7768119352583859248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 n + A000071 (n + 1)

end

end A192964.P7768119352583859248

namespace A192964

/-- `A192981(n)+A000071(n+1)` -/
def P7768119352583859248.Spec : Prop :=
  ∀ n, P7768119352583859248.a n = A192964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7768119352583859248.correct : P7768119352583859248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192964] [A192964.P7768119352583859248.a, A192964.P13304285455171180663.a] [A000071, A000071.P17543778731970887199.a, A192981, A192981.P17637406634458714216.a, A000045, A000045.P11838749114346432762.a]

end A192964

/-! ## A192964.P1898682430487480977

`A210673(n+1)+A192760(n)`
-/

namespace A192964.P1898682430487480977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210673 (n + 1) + A192760 n

end

end A192964.P1898682430487480977

namespace A192964

/-- `A210673(n+1)+A192760(n)` -/
def P1898682430487480977.Spec : Prop :=
  ∀ n, P1898682430487480977.a n = A192964 n

end A192964

/-!
# A192965: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192965, the canonical program `A192965.P7180532051949792776` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192965 has offset 0).

The definition of A192965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192965.P17281189255888810537

`A000045(n+4)+3*A000045(n+2)-(n²+3*n+6)`
-/

namespace A192965.P17281189255888810537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 3 * A000045 (n + 2) - (n ^ 2 + 3 * n + 6 : ℤ)

end

end A192965.P17281189255888810537

namespace A192965

/-- `A000045(n+4)+3*A000045(n+2)-(n²+3*n+6)` -/
def P17281189255888810537.Spec : Prop :=
  ∀ n, P17281189255888810537.a n = A192965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17281189255888810537.correct : P17281189255888810537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192965] [A192965.P17281189255888810537.a, A192965.P7180532051949792776.a] [A000045, A000045.P11838749114346432762.a]

end A192965

/-! ## A192965.P4432964845880974403

`ogf((x-3x^2+5x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192965.P4432964845880974403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 5, -1] [1, -4, 5, -1, -2, 1] n

end

end A192965.P4432964845880974403

namespace A192965

/-- `ogf((x-3x^2+5x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P4432964845880974403.Spec : Prop :=
  ∀ n, P4432964845880974403.a n = A192965 n

/-- Found by the tactic `generating_function`. -/
theorem P4432964845880974403.correct : P4432964845880974403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192965, Nat.add_sub_cancel, A192965.P4432964845880974403.a, A192965.P7180532051949792776.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192965

/-! ## A192965.P7180532051949792776

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4, a(4)=11`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192965

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P7180532051949792776.Spec : Prop :=
  ∀ n, P7180532051949792776.a n = A192965 n

theorem P7180532051949792776.correct : P7180532051949792776.Spec := by
  intro n
  simp only [A192965]

end A192965

/-! ## A192965.P18157391713315653961

`(n-1)*(n-2)+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192965.P18157391713315653961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) * ((n : ℤ) - 2) + (a (n - 1) + a (n - 2))

end

end A192965.P18157391713315653961

namespace A192965

/-- `(n-1)*(n-2)+a(n-1)+a(n-2)` -/
def P18157391713315653961.Spec : Prop :=
  ∀ n, P18157391713315653961.a n = A192965 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18157391713315653961.correct : P18157391713315653961.Spec := by
  sequence_tactic Tactics.keepers_merged [A192965] [A192965.P18157391713315653961.a, A192965.P7180532051949792776.a] []

end A192965

/-! ## A192965.P3443139314884160923

`1-n+(1-n)²+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192965.P3443139314884160923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - (n : ℤ) + ((1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)))

end

end A192965.P3443139314884160923

namespace A192965

/-- `1-n+(1-n)²+a(n-1)+a(n-2)` -/
def P3443139314884160923.Spec : Prop :=
  ∀ n, P3443139314884160923.a n = A192965 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3443139314884160923.correct : P3443139314884160923.Spec := by
  sequence_tactic Tactics.keepers_merged [A192965] [A192965.P3443139314884160923.a, A192965.P7180532051949792776.a] []

end A192965

/-! ## A192965.P17560517961342138081

`a(n-1)+a(n-2)-∑[a(n-1)-2]+n` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A192965.P17560517961342138081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 1) + (a (n - 2) - ∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A192965.P17560517961342138081

namespace A192965

/-- `a(n-1)+a(n-2)-∑[a(n-1)-2]+n` -/
def P17560517961342138081.Spec : Prop :=
  ∀ n, P17560517961342138081.a n = A192965 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17560517961342138081.correct : P17560517961342138081.Spec := by
  sequence_tactic Tactics.keepers_merged [A192965] [A192965.P17560517961342138081.f1, A192965.P17560517961342138081.a, A192965.P7180532051949792776.a] []

end A192965

/-! ## A192965.P10069240903223575259

`∑[A192964(abs(1-n))]`
-/

namespace A192965.P10069240903223575259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192965.P10069240903223575259

namespace A192965

/-- `∑[A192964(abs(1-n))]` -/
def P10069240903223575259.Spec : Prop :=
  ∀ n, P10069240903223575259.a n = A192965 n

end A192965

/-! ## A192965.P3506908301991560489

`A210677(n+1)-(n+1)²`
-/

namespace A192965.P3506908301991560489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A192965.P3506908301991560489

namespace A192965

/-- `A210677(n+1)-(n+1)²` -/
def P3506908301991560489.Spec : Prop :=
  ∀ n, P3506908301991560489.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3506908301991560489.correct : P3506908301991560489.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P3506908301991560489.a, A192965.P7180532051949792776.a] [A210677, A210677.P3032730701818167226.a]

end A192965

/-! ## A192965.P18063494749844539064

`A192964(n+1)-∑[2*n]`
-/

namespace A192965.P18063494749844539064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192965.P18063494749844539064

namespace A192965

/-- `A192964(n+1)-∑[2*n]` -/
def P18063494749844539064.Spec : Prop :=
  ∀ n, P18063494749844539064.a n = A192965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18063494749844539064.correct : P18063494749844539064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192965] [A192965.P18063494749844539064.f1, A192965.P18063494749844539064.a, A192965.P7180532051949792776.a] [A192964, A192964.P13304285455171180663.a]

end A192965

/-! ## A192965.P10172550258333638847

`A210730(n+1)-n*(n+2)`
-/

namespace A192965.P10172550258333638847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 (n + 1) - (n * (n + 2) : ℤ)

end

end A192965.P10172550258333638847

namespace A192965

/-- `A210730(n+1)-n*(n+2)` -/
def P10172550258333638847.Spec : Prop :=
  ∀ n, P10172550258333638847.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10172550258333638847.correct : P10172550258333638847.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P10172550258333638847.a, A192965.P7180532051949792776.a] [A210730, A210730.P6473718467525883520.a]

end A192965

/-! ## A192965.P2926202655018476087

`A182415(n+1)-(n+1)*(n+2)`
-/

namespace A192965.P2926202655018476087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 (n + 1) - ((n + 1) * (n + 2) : ℤ)

end

end A192965.P2926202655018476087

namespace A192965

/-- `A182415(n+1)-(n+1)*(n+2)` -/
def P2926202655018476087.Spec : Prop :=
  ∀ n, P2926202655018476087.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2926202655018476087.correct : P2926202655018476087.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P2926202655018476087.a, A192965.P7180532051949792776.a] [A182415, A182415.P17969464901256259987.a]

end A192965

/-! ## A192965.P12809112788438091810

`A192754(n)-A028387(n)`
-/

namespace A192965.P12809112788438091810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192754 n - A028387 n

end

end A192965.P12809112788438091810

namespace A192965

/-- `A192754(n)-A028387(n)` -/
def P12809112788438091810.Spec : Prop :=
  ∀ n, P12809112788438091810.a n = A192965 n

end A192965

/-! ## A192965.P10631895143513196183

`A192959(n)-A065220(n)`
-/

namespace A192965.P10631895143513196183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192959 n - A065220 n

end

end A192965.P10631895143513196183

namespace A192965

/-- `A192959(n)-A065220(n)` -/
def P10631895143513196183.Spec : Prop :=
  ∀ n, P10631895143513196183.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10631895143513196183.correct : P10631895143513196183.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P10631895143513196183.a, A192965.P7180532051949792776.a] [A065220, A065220.P6653459094866898540.a, A192959, A192959.P8619838771353810441.a, A000045, A000045.P11838749114346432762.a]

end A192965

/-! ## A192965.P14555908810264221914

`A192748(n+1)+A014283(n)`
-/

namespace A192965.P14555908810264221914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192748 (n + 1) + A014283 n

end

end A192965.P14555908810264221914

namespace A192965

/-- `A192748(n+1)+A014283(n)` -/
def P14555908810264221914.Spec : Prop :=
  ∀ n, P14555908810264221914.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14555908810264221914.correct : P14555908810264221914.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P14555908810264221914.a, A192965.P7180532051949792776.a] [A014283, A014283.P650192608423277431.a, A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a, A000045, A000045.P11838749114346432762.a]

end A192965

/-! ## A192965.P17226695970140756345

`A192980(n)-A000071(n+1)`
-/

namespace A192965.P17226695970140756345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192980 n - A000071 (n + 1)

end

end A192965.P17226695970140756345

namespace A192965

/-- `A192980(n)-A000071(n+1)` -/
def P17226695970140756345.Spec : Prop :=
  ∀ n, P17226695970140756345.a n = A192965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17226695970140756345.correct : P17226695970140756345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192965] [A192965.P17226695970140756345.a, A192965.P7180532051949792776.a] [A000071, A000071.P17543778731970887199.a, A192980, A192980.P13154398871940206972.a, A000045, A000045.P11838749114346432762.a]

end A192965

/-! ## A192965.P5819081350294946051

`2*A192968(n)-A000045(n)`
-/

namespace A192965.P5819081350294946051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192968 n - A000045 n

end

end A192965.P5819081350294946051

namespace A192965

/-- `2*A192968(n)-A000045(n)` -/
def P5819081350294946051.Spec : Prop :=
  ∀ n, P5819081350294946051.a n = A192965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5819081350294946051.correct : P5819081350294946051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192965] [A192965.P5819081350294946051.a, A192965.P7180532051949792776.a] [A000045, A000045.P11838749114346432762.a, A192968, A192968.P10843956129552738578.a]

end A192965

/-! ## A192965.P17428592876865450698

`A192959(n)+n-A000045(n)`
-/

namespace A192965.P17428592876865450698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192959 n + ((n : ℤ) - A000045 n)

end

end A192965.P17428592876865450698

namespace A192965

/-- `A192959(n)+n-A000045(n)` -/
def P17428592876865450698.Spec : Prop :=
  ∀ n, P17428592876865450698.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17428592876865450698.correct : P17428592876865450698.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P17428592876865450698.a, A192965.P7180532051949792776.a] [A000045, A000045.P11838749114346432762.a, A192959, A192959.P8619838771353810441.a]

end A192965

/-! ## A192965.P11514490262687479623

`A001924(n)+A192953(n)-n²`
-/

namespace A192965.P11514490262687479623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + (A192953 n - (n ^ 2 : ℤ))

end

end A192965.P11514490262687479623

namespace A192965

/-- `A001924(n)+A192953(n)-n²` -/
def P11514490262687479623.Spec : Prop :=
  ∀ n, P11514490262687479623.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11514490262687479623.correct : P11514490262687479623.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P11514490262687479623.a, A192965.P7180532051949792776.a] [A001924, A001924.P6748893244149044388.a, A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192965

/-! ## A192965.P3687334995852801513

`A192953(n)+A192955(n)-A192951(n)`
-/

namespace A192965.P3687334995852801513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192953 n + (A192955 n - A192951 n)

end

end A192965.P3687334995852801513

namespace A192965

/-- `A192953(n)+A192955(n)-A192951(n)` -/
def P3687334995852801513.Spec : Prop :=
  ∀ n, P3687334995852801513.a n = A192965 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3687334995852801513.correct : P3687334995852801513.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192965] [A192965.P3687334995852801513.a, A192965.P7180532051949792776.a] [A192951, A192951.P17679009694418664798.a, A192953, A192953.P17417309066290700007.a, A192955, A192955.P1552245814087774324.a, A000285, A000285.P4375140302630972773.a, A131300, A131300.P17416951020822195630.a]

end A192965

/-! ## A192965.P14192391535116414597

`A192953(n)+A192957(n)-A192952(n)`
-/

namespace A192965.P14192391535116414597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192953 n + (A192957 n - A192952 n)

end

end A192965.P14192391535116414597

namespace A192965

/-- `A192953(n)+A192957(n)-A192952(n)` -/
def P14192391535116414597.Spec : Prop :=
  ∀ n, P14192391535116414597.a n = A192965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14192391535116414597.correct : P14192391535116414597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192965] [A192965.P14192391535116414597.a, A192965.P7180532051949792776.a] [A192952, A192952.P9322582250482871052.a, A192953, A192953.P17417309066290700007.a, A192957, A192957.P14047798998843541460.a, A131300, A131300.P17416951020822195630.a]

end A192965

/-!
# A192966: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192966, the canonical program `A192966.P5720599041917744151` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192966 has offset 0).

The definition of A192966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192966.P9510148050346443759

`ogf((x-2x^2+3x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192966.P9510148050346443759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 3, -1] [1, -4, 5, -1, -2, 1] n

end

end A192966.P9510148050346443759

namespace A192966

/-- `ogf((x-2x^2+3x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P9510148050346443759.Spec : Prop :=
  ∀ n, P9510148050346443759.a n = A192966 n

/-- Found by the tactic `generating_function`. -/
theorem P9510148050346443759.correct : P9510148050346443759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192966, Nat.add_sub_cancel, A192966.P9510148050346443759.a, A192966.P5720599041917744151.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192966

/-! ## A192966.P11443642036398442455

`A000045(n+4)+2*A000045(n+2)-(n²+5*n+10)/2`
-/

namespace A192966.P11443642036398442455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 4) + 2 * A000045 (n + 2) : ℚ) - (n ^ 2 + 5 * n + 10 : ℚ) / 2

end

end A192966.P11443642036398442455

namespace A192966

/-- `A000045(n+4)+2*A000045(n+2)-(n²+5*n+10)/2` -/
def P11443642036398442455.Spec : Prop :=
  ∀ n, P11443642036398442455.a n = (A192966 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11443642036398442455.correct : P11443642036398442455.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192966] [A192966.P11443642036398442455.a, A192966.P5720599041917744151.a] [A000045, A000045.P11838749114346432762.a]

end A192966

/-! ## A192966.P5720599041917744151

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6, a(4)=14`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192966

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P5720599041917744151.Spec : Prop :=
  ∀ n, P5720599041917744151.a n = A192966 n

theorem P5720599041917744151.correct : P5720599041917744151.Spec := by
  intro n
  simp only [A192966]

end A192966

/-! ## A192966.P6064438402295396048

`a(n-1)+a(n-2)+C(n, 2)` with `a(0)=0, a(1)=1`
-/

namespace A192966.P6064438402295396048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + Nat.choose n 2)

end

end A192966.P6064438402295396048

namespace A192966

/-- `a(n-1)+a(n-2)+C(n, 2)` -/
def P6064438402295396048.Spec : Prop :=
  ∀ n, (P6064438402295396048.a n : ℤ) = A192966 n

end A192966

/-! ## A192966.P7283841629580536247

`a(n-1)+a(n-2)+∑[n]-n` with `a(0)=0, a(1)=1`
-/

namespace A192966.P7283841629580536247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)))

end

end A192966.P7283841629580536247

namespace A192966

/-- `a(n-1)+a(n-2)+∑[n]-n` -/
def P7283841629580536247.Spec : Prop :=
  ∀ n, P7283841629580536247.a n = A192966 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7283841629580536247.correct : P7283841629580536247.Spec := by
  sequence_tactic Tactics.keepers_merged [A192966] [A192966.P7283841629580536247.f1, A192966.P7283841629580536247.a, A192966.P5720599041917744151.a] []

end A192966

/-! ## A192966.P4282358291719428831

`a(n-1)-(n-a(n-2)-∑[n])` with `a(0)=0, a(1)=1`
-/

namespace A192966.P4282358291719428831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - ((n : ℤ) - a (n - 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192966.P4282358291719428831

namespace A192966

/-- `a(n-1)-(n-a(n-2)-∑[n])` -/
def P4282358291719428831.Spec : Prop :=
  ∀ n, P4282358291719428831.a n = A192966 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4282358291719428831.correct : P4282358291719428831.Spec := by
  sequence_tactic Tactics.keepers_merged [A192966] [A192966.P4282358291719428831.f1, A192966.P4282358291719428831.a, A192966.P5720599041917744151.a] []

end A192966

/-! ## A192966.P17287187277505525417

`A192982(n)+C(n, 2)`
-/

namespace A192966.P17287187277505525417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192982 n + (Nat.choose n 2 : ℤ)

end

end A192966.P17287187277505525417

namespace A192966

/-- `A192982(n)+C(n, 2)` -/
def P17287187277505525417.Spec : Prop :=
  ∀ n, P17287187277505525417.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17287187277505525417.correct : P17287187277505525417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P17287187277505525417.a, A192966.P5720599041917744151.a] [A192982, A192982.P12608139304124315547.a]

end A192966

/-! ## A192966.P9983376764014766465

`A192981(n+1)-∑[n]`
-/

namespace A192966.P9983376764014766465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192966.P9983376764014766465

namespace A192966

/-- `A192981(n+1)-∑[n]` -/
def P9983376764014766465.Spec : Prop :=
  ∀ n, P9983376764014766465.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9983376764014766465.correct : P9983376764014766465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P9983376764014766465.f1, A192966.P9983376764014766465.a, A192966.P5720599041917744151.a] [A192981, A192981.P17637406634458714216.a]

end A192966

/-! ## A192966.P6186395678142737465

`A192951(n)+n-∑[n]`
-/

namespace A192966.P6186395678142737465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192966.P6186395678142737465

namespace A192966

/-- `A192951(n)+n-∑[n]` -/
def P6186395678142737465.Spec : Prop :=
  ∀ n, P6186395678142737465.a n = A192966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6186395678142737465.correct : P6186395678142737465.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192966] [A192966.P6186395678142737465.f1, A192966.P6186395678142737465.a, A192966.P5720599041917744151.a] [A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192966

/-! ## A192966.P8382443916517364281

`∑[A022308(n)-n]-n`
-/

namespace A192966.P8382443916517364281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192966.P8382443916517364281

namespace A192966

/-- `∑[A022308(n)-n]-n` -/
def P8382443916517364281.Spec : Prop :=
  ∀ n, P8382443916517364281.a n = A192966 n

end A192966

/-! ## A192966.P14463870075530941565

`A030119(n+1)-∑[n+1]`
-/

namespace A192966.P14463870075530941565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192966.P14463870075530941565

namespace A192966

/-- `A030119(n+1)-∑[n+1]` -/
def P14463870075530941565.Spec : Prop :=
  ∀ n, P14463870075530941565.a n = A192966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14463870075530941565.correct : P14463870075530941565.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192966] [A192966.P14463870075530941565.f1, A192966.P14463870075530941565.a, A192966.P5720599041917744151.a] [A030119, A030119.P11249973913337593535.a]

end A192966

/-! ## A192966.P2104511747508630591

`∑[A000285(n)-(n+2)]+1`
-/

namespace A192966.P2104511747508630591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192966.P2104511747508630591

namespace A192966

/-- `∑[A000285(n)-(n+2)]+1` -/
def P2104511747508630591.Spec : Prop :=
  ∀ n, P2104511747508630591.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2104511747508630591.correct : P2104511747508630591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P2104511747508630591.f1, A192966.P2104511747508630591.a, A192966.P5720599041917744151.a] [A000285, A000285.P4375140302630972773.a]

end A192966

/-! ## A192966.P11695906576520859827

`A171516(n+1)-∑[n+2]`
-/

namespace A192966.P11695906576520859827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192966.P11695906576520859827

namespace A192966

/-- `A171516(n+1)-∑[n+2]` -/
def P11695906576520859827.Spec : Prop :=
  ∀ n, P11695906576520859827.a n = A192966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11695906576520859827.correct : P11695906576520859827.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192966] [A192966.P11695906576520859827.f1, A192966.P11695906576520859827.a, A192966.P5720599041917744151.a] [A171516, A171516.P3433251004724366765.a]

end A192966

/-! ## A192966.P14575111423565793423

`A192982(n)+A161680(n)`
-/

namespace A192966.P14575111423565793423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192982 n + A161680 n

end

end A192966.P14575111423565793423

namespace A192966

/-- `A192982(n)+A161680(n)` -/
def P14575111423565793423.Spec : Prop :=
  ∀ n, P14575111423565793423.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14575111423565793423.correct : P14575111423565793423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P14575111423565793423.a, A192966.P5720599041917744151.a] [A161680, A161680.P17206074215489759881.a, A192982, A192982.P12608139304124315547.a]

end A192966

/-! ## A192966.P2591985241156171999

`A193044(n)-A152163(n)`
-/

namespace A192966.P2591985241156171999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 n - A152163 n

end

end A192966.P2591985241156171999

namespace A192966

/-- `A193044(n)-A152163(n)` -/
def P2591985241156171999.Spec : Prop :=
  ∀ n, P2591985241156171999.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2591985241156171999.correct : P2591985241156171999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P2591985241156171999.a, A192966.P5720599041917744151.a] [A152163, A152163.P15912959983015136417.a, A193044, A193044.P17935013301325074945.a]

end A192966

/-! ## A192966.P387817443586872462

`A053311(n)-A034856(n+1)`
-/

namespace A192966.P387817443586872462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053311 n - A034856 (n + 1)

end

end A192966.P387817443586872462

namespace A192966

/-- `A053311(n)-A034856(n+1)` -/
def P387817443586872462.Spec : Prop :=
  ∀ n, P387817443586872462.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P387817443586872462.correct : P387817443586872462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P387817443586872462.a, A192966.P5720599041917744151.a] [A034856, A034856.P1676305901281367657.a, A053311, A053311.P9778916155767506881.a]

end A192966

/-! ## A192966.P12819801403136678075

`A193044(n+1)-A001924(n)`
-/

namespace A192966.P12819801403136678075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 (n + 1) - A001924 n

end

end A192966.P12819801403136678075

namespace A192966

/-- `A193044(n+1)-A001924(n)` -/
def P12819801403136678075.Spec : Prop :=
  ∀ n, P12819801403136678075.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12819801403136678075.correct : P12819801403136678075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P12819801403136678075.a, A192966.P5720599041917744151.a] [A001924, A001924.P6748893244149044388.a, A193044, A193044.P17935013301325074945.a]

end A192966

/-! ## A192966.P7990976849302746627

`A000217(n)+A192982(n)-n`
-/

namespace A192966.P7990976849302746627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A192982 n - (n : ℤ))

end

end A192966.P7990976849302746627

namespace A192966

/-- `A000217(n)+A192982(n)-n` -/
def P7990976849302746627.Spec : Prop :=
  ∀ n, P7990976849302746627.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7990976849302746627.correct : P7990976849302746627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P7990976849302746627.a, A192966.P5720599041917744151.a] [A000217, A000217.P10269402890581615239.a, A192982, A192982.P12608139304124315547.a]

end A192966

/-! ## A192966.P16733478282973615544

`A192968(n)+∑[A000071(n+1)]`
-/

namespace A192966.P16733478282973615544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192968 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192966.P16733478282973615544

namespace A192966

/-- `A192968(n)+∑[A000071(n+1)]` -/
def P16733478282973615544.Spec : Prop :=
  ∀ n, P16733478282973615544.a n = A192966 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16733478282973615544.correct : P16733478282973615544.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192966] [A192966.P16733478282973615544.f1, A192966.P16733478282973615544.a, A192966.P5720599041917744151.a] [A000071, A000071.P17543778731970887199.a, A192968, A192968.P10843956129552738578.a, A000045, A000045.P11838749114346432762.a]

end A192966

/-! ## A192966.P13212657694941273926

`A000045(n)+A001891(n)-∑[n]`
-/

namespace A192966.P13212657694941273926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A001891 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192966.P13212657694941273926

namespace A192966

/-- `A000045(n)+A001891(n)-∑[n]` -/
def P13212657694941273926.Spec : Prop :=
  ∀ n, P13212657694941273926.a n = A192966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13212657694941273926.correct : P13212657694941273926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192966] [A192966.P13212657694941273926.f1, A192966.P13212657694941273926.a, A192966.P5720599041917744151.a] [A000045, A000045.P11838749114346432762.a, A001891, A001891.P1203612219658713837.a]

end A192966

/-!
# A192967: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192967, the canonical program `A192967.P321848668491388483` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192967 has offset 0).

The definition of A192967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192967.P18397707304332800399

`ogf((1-3x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192967.P18397707304332800399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4, -1] [1, -3, 2, 1, -1] n

end

end A192967.P18397707304332800399

namespace A192967

/-- `ogf((1-3x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P18397707304332800399.Spec : Prop :=
  ∀ n, P18397707304332800399.a n = A192967 n

/-- Found by the tactic `generating_function`. -/
theorem P18397707304332800399.correct : P18397707304332800399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192967, Nat.add_sub_cancel, A192967.P18397707304332800399.a, A192967.P321848668491388483.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192967

/-! ## A192967.P321848668491388483

`a(n-1)+a(n-2)+n-1` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192967

/-- `a(n-1)+a(n-2)+n-1` -/
def P321848668491388483.Spec : Prop :=
  ∀ n, P321848668491388483.a n = A192967 n

theorem P321848668491388483.correct : P321848668491388483.Spec := by
  intro n
  simp only [A192967]

end A192967

/-! ## A192967.P17526149074265188321

`3*A000045(n+1)-n-2`
-/

namespace A192967.P17526149074265188321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 (n + 1) - (n : ℤ) - 2

end

end A192967.P17526149074265188321

namespace A192967

/-- `3*A000045(n+1)-n-2` -/
def P17526149074265188321.Spec : Prop :=
  ∀ n, P17526149074265188321.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17526149074265188321.correct : P17526149074265188321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P17526149074265188321.a, A192967.P321848668491388483.a] [A000045, A000045.P11838749114346432762.a]

end A192967

/-! ## A192967.P9493442676918257959

`n-1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A192967.P9493442676918257959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A192967.P9493442676918257959

namespace A192967

/-- `n-1+a(n-1)+a(n-2)` -/
def P9493442676918257959.Spec : Prop :=
  ∀ n, P9493442676918257959.a n = A192967 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9493442676918257959.correct : P9493442676918257959.Spec := by
  sequence_tactic Tactics.keepers_merged [A192967] [A192967.P9493442676918257959.a, A192967.P321848668491388483.a] []

end A192967

/-! ## A192967.P4653134472231528026

`n-(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A192967.P4653134472231528026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℤ) - (1 - a (n - 1) - a (n - 2))

end

end A192967.P4653134472231528026

namespace A192967

/-- `n-(1-a(n-1)-a(n-2))` -/
def P4653134472231528026.Spec : Prop :=
  ∀ n, P4653134472231528026.a n = A192967 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4653134472231528026.correct : P4653134472231528026.Spec := by
  sequence_tactic Tactics.keepers_merged [A192967] [A192967.P4653134472231528026.a, A192967.P321848668491388483.a] []

end A192967

/-! ## A192967.P3033899932187777351

`A111314(n)-n`
-/

namespace A192967.P3033899932187777351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n - (n : ℤ)

end

end A192967.P3033899932187777351

namespace A192967

/-- `A111314(n)-n` -/
def P3033899932187777351.Spec : Prop :=
  ∀ n, P3033899932187777351.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3033899932187777351.correct : P3033899932187777351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P3033899932187777351.a, A192967.P321848668491388483.a] [A111314, A111314.P12517068158908780936.a]

end A192967

/-! ## A192967.P756985241353996976

`A377628(n)-(n+1)`
-/

namespace A192967.P756985241353996976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377628 n - (n + 1 : ℤ)

end

end A192967.P756985241353996976

namespace A192967

/-- `A377628(n)-(n+1)` -/
def P756985241353996976.Spec : Prop :=
  ∀ n, P756985241353996976.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P756985241353996976.correct : P756985241353996976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P756985241353996976.a, A192967.P321848668491388483.a] [A377628, A377628.P5901676351159437754.a]

end A192967

/-! ## A192967.P8035959589279614157

`A022086(n+1)-(n+2)`
-/

namespace A192967.P8035959589279614157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 (n + 1) - (n + 2 : ℤ)

end

end A192967.P8035959589279614157

namespace A192967

/-- `A022086(n+1)-(n+2)` -/
def P8035959589279614157.Spec : Prop :=
  ∀ n, P8035959589279614157.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8035959589279614157.correct : P8035959589279614157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P8035959589279614157.a, A192967.P321848668491388483.a] [A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A192967

/-! ## A192967.P2933952460365699835

`A097135(n+1)-(n+2)`
-/

namespace A192967.P2933952460365699835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 (n + 1) - (n + 2 : ℤ)

end

end A192967.P2933952460365699835

namespace A192967

/-- `A097135(n+1)-(n+2)` -/
def P2933952460365699835.Spec : Prop :=
  ∀ n, P2933952460365699835.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2933952460365699835.correct : P2933952460365699835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P2933952460365699835.a, A192967.P321848668491388483.a] [A097135, A097135.P5878186799918296249.a]

end A192967

/-! ## A192967.P16504371941737535399

`A187893(n+1)-(n+3)`
-/

namespace A192967.P16504371941737535399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 (n + 1) - (n + 3 : ℤ)

end

end A192967.P16504371941737535399

namespace A192967

/-- `A187893(n+1)-(n+3)` -/
def P16504371941737535399.Spec : Prop :=
  ∀ n, P16504371941737535399.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16504371941737535399.correct : P16504371941737535399.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P16504371941737535399.a, A192967.P321848668491388483.a] [A187893, A187893.P11336405958645449488.a]

end A192967

/-! ## A192967.P10292374290438947725

`3*A000071(n+1)+1-n`
-/

namespace A192967.P10292374290438947725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000071 (n + 1) + 1 - (n : ℤ)

end

end A192967.P10292374290438947725

namespace A192967

/-- `3*A000071(n+1)+1-n` -/
def P10292374290438947725.Spec : Prop :=
  ∀ n, P10292374290438947725.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10292374290438947725.correct : P10292374290438947725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P10292374290438947725.a, A192967.P321848668491388483.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A192967

/-! ## A192967.P13228771184911626688

`3*A212804(n+2)-(n+2)`
-/

namespace A192967.P13228771184911626688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A212804 (n + 2) - (n + 2 : ℤ)

end

end A192967.P13228771184911626688

namespace A192967

/-- `3*A212804(n+2)-(n+2)` -/
def P13228771184911626688.Spec : Prop :=
  ∀ n, P13228771184911626688.a n = A192967 n

end A192967

/-! ## A192967.P15921338768348982065

`3*A324969(n+2)-(n+2)`
-/

namespace A192967.P15921338768348982065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A324969 (n + 2) - (n + 2 : ℤ)

end

end A192967.P15921338768348982065

namespace A192967

/-- `3*A324969(n+2)-(n+2)` -/
def P15921338768348982065.Spec : Prop :=
  ∀ n, P15921338768348982065.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15921338768348982065.correct : P15921338768348982065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P15921338768348982065.a, A192967.P321848668491388483.a] [A324969, A324969.P8796886275033153302.a]

end A192967

/-! ## A192967.P433549978946101535

`A152163(n)+A104161(n)`
-/

namespace A192967.P433549978946101535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A104161 n

end

end A192967.P433549978946101535

namespace A192967

/-- `A152163(n)+A104161(n)` -/
def P433549978946101535.Spec : Prop :=
  ∀ n, P433549978946101535.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P433549978946101535.correct : P433549978946101535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P433549978946101535.a, A192967.P321848668491388483.a] [A104161, A104161.P5632195011433953415.a, A152163, A152163.P15912959983015136417.a]

end A192967

/-! ## A192967.P11938788981196986490

`A014739(n)-A002062(n)`
-/

namespace A192967.P11938788981196986490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 n - A002062 n

end

end A192967.P11938788981196986490

namespace A192967

/-- `A014739(n)-A002062(n)` -/
def P11938788981196986490.Spec : Prop :=
  ∀ n, P11938788981196986490.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11938788981196986490.correct : P11938788981196986490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P11938788981196986490.a, A192967.P321848668491388483.a] [A002062, A002062.P4072436808255348786.a, A014739, A014739.P6366722670631811608.a, A000045, A000045.P11838749114346432762.a]

end A192967

/-! ## A192967.P5493549839470779158

`A065220(n+2)+A000032(n)`
-/

namespace A192967.P5493549839470779158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 (n + 2) + A000032 n

end

end A192967.P5493549839470779158

namespace A192967

/-- `A065220(n+2)+A000032(n)` -/
def P5493549839470779158.Spec : Prop :=
  ∀ n, P5493549839470779158.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5493549839470779158.correct : P5493549839470779158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P5493549839470779158.a, A192967.P321848668491388483.a] [A000032, A000032.P8352177345629330861.a, A065220, A065220.P6653459094866898540.a, A000045, A000045.P11838749114346432762.a]

end A192967

/-! ## A192967.P10020402409124294181

`A066982(n+1)-A000045(n)`
-/

namespace A192967.P10020402409124294181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066982 (n + 1) - A000045 n

end

end A192967.P10020402409124294181

namespace A192967

/-- `A066982(n+1)-A000045(n)` -/
def P10020402409124294181.Spec : Prop :=
  ∀ n, P10020402409124294181.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10020402409124294181.correct : P10020402409124294181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P10020402409124294181.a, A192967.P321848668491388483.a] [A000045, A000045.P11838749114346432762.a, A066982, A066982.P5304761987955669287.a, A000032, A000032.P8352177345629330861.a]

end A192967

/-! ## A192967.P17348745623936792076

`A014739(n)-(A000045(n)+n)`
-/

namespace A192967.P17348745623936792076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 n - (A000045 n + (n : ℤ))

end

end A192967.P17348745623936792076

namespace A192967

/-- `A014739(n)-(A000045(n)+n)` -/
def P17348745623936792076.Spec : Prop :=
  ∀ n, P17348745623936792076.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17348745623936792076.correct : P17348745623936792076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P17348745623936792076.a, A192967.P321848668491388483.a] [A000045, A000045.P11838749114346432762.a, A014739, A014739.P6366722670631811608.a]

end A192967

/-! ## A192967.P10684734127765049372

`A131326(n)-(A010673(n)+n)`
-/

namespace A192967.P10684734127765049372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131326 n - (A010673 n + (n : ℤ))

end

end A192967.P10684734127765049372

namespace A192967

/-- `A131326(n)-(A010673(n)+n)` -/
def P10684734127765049372.Spec : Prop :=
  ∀ n, P10684734127765049372.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10684734127765049372.correct : P10684734127765049372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P10684734127765049372.a, A192967.P321848668491388483.a] [A010673, A010673.P315411129155871031.a, A131326, A131326.P16360698779778793450.a]

end A192967

/-! ## A192967.P1322566846824157012

`A001911(n)+A212804(n)-n`
-/

namespace A192967.P1322566846824157012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n + (A212804 n - (n : ℤ))

end

end A192967.P1322566846824157012

namespace A192967

/-- `A001911(n)+A212804(n)-n` -/
def P1322566846824157012.Spec : Prop :=
  ∀ n, P1322566846824157012.a n = A192967 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1322566846824157012.correct : P1322566846824157012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192967] [A192967.P1322566846824157012.a, A192967.P321848668491388483.a] [A001911, A001911.P2299546665043418976.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A192967

/-!
# A192968: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192968, the canonical program `A192968.P10843956129552738578` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192968 has offset 0).

The definition of A192968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192968.P1712407827616750640

`ogf((x-3x^2+4x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192968.P1712407827616750640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 4, -1] [1, -4, 5, -1, -2, 1] n

end

end A192968.P1712407827616750640

namespace A192968

/-- `ogf((x-3x^2+4x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P1712407827616750640.Spec : Prop :=
  ∀ n, P1712407827616750640.a n = A192968 n

/-- Found by the tactic `generating_function`. -/
theorem P1712407827616750640.correct : P1712407827616750640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192968, Nat.add_sub_cancel, A192968.P1712407827616750640.a, A192968.P10843956129552738578.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192968

/-! ## A192968.P2791175180445184827

`3*A000045(n+2)-(n²+3*n+6)/2`
-/

namespace A192968.P2791175180445184827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A000045 (n + 2) : ℚ) - (n ^ 2 + 3 * n + 6 : ℚ) / 2

end

end A192968.P2791175180445184827

namespace A192968

/-- `3*A000045(n+2)-(n²+3*n+6)/2` -/
def P2791175180445184827.Spec : Prop :=
  ∀ n, P2791175180445184827.a n = (A192968 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2791175180445184827.correct : P2791175180445184827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P2791175180445184827.a, A192968.P10843956129552738578.a] [A000045, A000045.P11838749114346432762.a]

end A192968

/-! ## A192968.P10843956129552738578

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192968

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P10843956129552738578.Spec : Prop :=
  ∀ n, P10843956129552738578.a n = A192968 n

theorem P10843956129552738578.correct : P10843956129552738578.Spec := by
  intro n
  simp only [A192968]

end A192968

/-! ## A192968.P12787944694556203687

`C(n-1, 2)+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192968.P12787944694556203687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.choose ((n : ℤ) - 1).toNat 2 + (a (n - 1) + a (n - 2))

end

end A192968.P12787944694556203687

namespace A192968

/-- `C(n-1, 2)+a(n-1)+a(n-2)` -/
def P12787944694556203687.Spec : Prop :=
  ∀ n, (P12787944694556203687.a n : ℤ) = A192968 n

end A192968

/-! ## A192968.P16305812578726932662

`∑[a(n-1)+a(n-2)+n-2]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A192968.P16305812578726932662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + ((n : ℤ) - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192968.P16305812578726932662

namespace A192968

/-- `∑[a(n-1)+a(n-2)+n-2]` -/
def P16305812578726932662.Spec : Prop :=
  ∀ n, P16305812578726932662.a n = A192968 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16305812578726932662.correct : P16305812578726932662.Spec := by
  sequence_tactic Tactics.keepers_merged [A192968] [A192968.P16305812578726932662.f1, A192968.P16305812578726932662.a, A192968.P10843956129552738578.a] []

end A192968

/-! ## A192968.P7656927426543545090

`∑[A192967(abs(1-n))]`
-/

namespace A192968.P7656927426543545090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192968.P7656927426543545090

namespace A192968

/-- `∑[A192967(abs(1-n))]` -/
def P7656927426543545090.Spec : Prop :=
  ∀ n, P7656927426543545090.a n = A192968 n

end A192968

/-! ## A192968.P8034605780077253210

`∑[A097135(n)-(n+1)]`
-/

namespace A192968.P8034605780077253210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192968.P8034605780077253210

namespace A192968

/-- `∑[A097135(n)-(n+1)]` -/
def P8034605780077253210.Spec : Prop :=
  ∀ n, P8034605780077253210.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8034605780077253210.correct : P8034605780077253210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P8034605780077253210.f1, A192968.P8034605780077253210.a, A192968.P10843956129552738578.a] [A097135, A097135.P5878186799918296249.a]

end A192968

/-! ## A192968.P10269074396622695283

`A192967(n+1)-∑[n]`
-/

namespace A192968.P10269074396622695283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192968.P10269074396622695283

namespace A192968

/-- `A192967(n+1)-∑[n]` -/
def P10269074396622695283.Spec : Prop :=
  ∀ n, P10269074396622695283.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10269074396622695283.correct : P10269074396622695283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P10269074396622695283.f1, A192968.P10269074396622695283.a, A192968.P10843956129552738578.a] [A192967, A192967.P321848668491388483.a]

end A192968

/-! ## A192968.P14409801914416836733

`A192953(n)+n-∑[n]`
-/

namespace A192968.P14409801914416836733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192953 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192968.P14409801914416836733

namespace A192968

/-- `A192953(n)+n-∑[n]` -/
def P14409801914416836733.Spec : Prop :=
  ∀ n, P14409801914416836733.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14409801914416836733.correct : P14409801914416836733.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P14409801914416836733.f1, A192968.P14409801914416836733.a, A192968.P10843956129552738578.a] [A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192968

/-! ## A192968.P6337115865394858034

`∑[A022086(n)-n]-n`
-/

namespace A192968.P6337115865394858034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192968.P6337115865394858034

namespace A192968

/-- `∑[A022086(n)-n]-n` -/
def P6337115865394858034.Spec : Prop :=
  ∀ n, P6337115865394858034.a n = A192968 n

end A192968

/-! ## A192968.P13561178491090366731

`A111314(n+1)-∑[n+1]`
-/

namespace A192968.P13561178491090366731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192968.P13561178491090366731

namespace A192968

/-- `A111314(n+1)-∑[n+1]` -/
def P13561178491090366731.Spec : Prop :=
  ∀ n, P13561178491090366731.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13561178491090366731.correct : P13561178491090366731.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P13561178491090366731.f1, A192968.P13561178491090366731.a, A192968.P10843956129552738578.a] [A111314, A111314.P12517068158908780936.a]

end A192968

/-! ## A192968.P8540507740509344510

`∑[3*A000045(n)-n]-n`
-/

namespace A192968.P8540507740509344510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192968.P8540507740509344510

namespace A192968

/-- `∑[3*A000045(n)-n]-n` -/
def P8540507740509344510.Spec : Prop :=
  ∀ n, P8540507740509344510.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8540507740509344510.correct : P8540507740509344510.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P8540507740509344510.f1, A192968.P8540507740509344510.a, A192968.P10843956129552738578.a] [A000045, A000045.P11838749114346432762.a]

end A192968

/-! ## A192968.P4201954907731116654

`A036999(n)-A167499(n)`
-/

namespace A192968.P4201954907731116654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036999 n - A167499 n

end

end A192968.P4201954907731116654

namespace A192968

/-- `A036999(n)-A167499(n)` -/
def P4201954907731116654.Spec : Prop :=
  ∀ n, P4201954907731116654.a n = A192968 n

end A192968

/-! ## A192968.P14509427059472236352

`A000128(n+1)-A001595(n)`
-/

namespace A192968.P14509427059472236352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000128 (n + 1) - A001595 n

end

end A192968.P14509427059472236352

namespace A192968

/-- `A000128(n+1)-A001595(n)` -/
def P14509427059472236352.Spec : Prop :=
  ∀ n, P14509427059472236352.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14509427059472236352.correct : P14509427059472236352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P14509427059472236352.a, A192968.P10843956129552738578.a] [A000128, A000128.P1880563133878962042.a, A001595, A001595.P7415644279485961533.a]

end A192968

/-! ## A192968.P12127006002808383064

`A131300(n)-A152947(n+1)`
-/

namespace A192968.P12127006002808383064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131300 n - A152947 (n + 1)

end

end A192968.P12127006002808383064

namespace A192968

/-- `A131300(n)-A152947(n+1)` -/
def P12127006002808383064.Spec : Prop :=
  ∀ n, P12127006002808383064.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12127006002808383064.correct : P12127006002808383064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P12127006002808383064.a, A192968.P10843956129552738578.a] [A131300, A131300.P17416951020822195630.a, A152947, A152947.P16367813442806996368.a]

end A192968

/-! ## A192968.P189591930874269108

`A000217(n)+A192953(n)-n²`
-/

namespace A192968.P189591930874269108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A192953 n - (n ^ 2 : ℤ))

end

end A192968.P189591930874269108

namespace A192968

/-- `A000217(n)+A192953(n)-n²` -/
def P189591930874269108.Spec : Prop :=
  ∀ n, P189591930874269108.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P189591930874269108.correct : P189591930874269108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P189591930874269108.a, A192968.P10843956129552738578.a] [A000217, A000217.P10269402890581615239.a, A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192968

/-! ## A192968.P2524834420716084597

`A000045(n)+A001924(n)-∑[n]`
-/

namespace A192968.P2524834420716084597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A001924 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192968.P2524834420716084597

namespace A192968

/-- `A000045(n)+A001924(n)-∑[n]` -/
def P2524834420716084597.Spec : Prop :=
  ∀ n, P2524834420716084597.a n = A192968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2524834420716084597.correct : P2524834420716084597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192968] [A192968.P2524834420716084597.f1, A192968.P2524834420716084597.a, A192968.P10843956129552738578.a] [A000045, A000045.P11838749114346432762.a, A001924, A001924.P6748893244149044388.a]

end A192968

/-! ## A192968.P17697951415299960953

`A001610(n)+∑[A000071(n+1)-n]`
-/

namespace A192968.P17697951415299960953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192968.P17697951415299960953

namespace A192968

/-- `A001610(n)+∑[A000071(n+1)-n]` -/
def P17697951415299960953.Spec : Prop :=
  ∀ n, P17697951415299960953.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17697951415299960953.correct : P17697951415299960953.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P17697951415299960953.f1, A192968.P17697951415299960953.a, A192968.P10843956129552738578.a] [A000071, A000071.P17543778731970887199.a, A001610, A001610.P768124038299274592.a, A000045, A000045.P11838749114346432762.a]

end A192968

/-! ## A192968.P15656277568471698651

`∑[A000045(n+2)-(n+1)]+A000045(n)`
-/

namespace A192968.P15656277568471698651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A000045 n

end

end A192968.P15656277568471698651

namespace A192968

/-- `∑[A000045(n+2)-(n+1)]+A000045(n)` -/
def P15656277568471698651.Spec : Prop :=
  ∀ n, P15656277568471698651.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15656277568471698651.correct : P15656277568471698651.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P15656277568471698651.f1, A192968.P15656277568471698651.a, A192968.P10843956129552738578.a] [A000045, A000045.P11838749114346432762.a]

end A192968

/-! ## A192968.P16518141099196625769

`A001924(n)+A000045(n)-A000217(n)`
-/

namespace A192968.P16518141099196625769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + A000045 n - A000217 n

end

end A192968.P16518141099196625769

namespace A192968

/-- `A001924(n)+A000045(n)-A000217(n)` -/
def P16518141099196625769.Spec : Prop :=
  ∀ n, P16518141099196625769.a n = A192968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16518141099196625769.correct : P16518141099196625769.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192968] [A192968.P16518141099196625769.a, A192968.P10843956129552738578.a] [A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A001924, A001924.P6748893244149044388.a]

end A192968

/-!
# A192969: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192969, the canonical program `A192969.P7873228549813334430` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192969 has offset 0).

The definition of A192969 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192969.P16533662037187501781

`ogf((1-x+2x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192969.P16533662037187501781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 2, -1] [1, -3, 2, 1, -1] n

end

end A192969.P16533662037187501781

namespace A192969

/-- `ogf((1-x+2x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P16533662037187501781.Spec : Prop :=
  ∀ n, P16533662037187501781.a n = A192969 n

/-- Found by the tactic `generating_function`. -/
theorem P16533662037187501781.correct : P16533662037187501781.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192969, Nat.add_sub_cancel, A192969.P16533662037187501781.a, A192969.P7873228549813334430.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192969

/-! ## A192969.P7873228549813334430

`1+n+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192969

/-- `1+n+a(n-1)+a(n-2)` -/
def P7873228549813334430.Spec : Prop :=
  ∀ n, (P7873228549813334430.a n : ℤ) = A192969 n

theorem P7873228549813334430.correct : P7873228549813334430.Spec := by
  intro n
  simp only [A192969]

end A192969

/-! ## A192969.P14075730485501478202

`2*A000045(n+2)+3*A000045(n+1)-n-4`
-/

namespace A192969.P14075730485501478202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 2) + 3 * A000045 (n + 1) - (n : ℤ) - 4

end

end A192969.P14075730485501478202

namespace A192969

/-- `2*A000045(n+2)+3*A000045(n+1)-n-4` -/
def P14075730485501478202.Spec : Prop :=
  ∀ n, P14075730485501478202.a n = A192969 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14075730485501478202.correct : P14075730485501478202.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A192969] [A192969.P14075730485501478202.a, A192969.P7873228549813334430.a] [A000045, A000045.P11838749114346432762.a]

end A192969

/-! ## A192969.P17965953082459169214

`∑[a(n-2)+1+a(n-1)]` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A192969.P17965953082459169214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4] fun n f1 =>
  f1 (n - 2) + 1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192969.P17965953082459169214

namespace A192969

/-- `∑[a(n-2)+1+a(n-1)]` -/
def P17965953082459169214.Spec : Prop :=
  ∀ n, (P17965953082459169214.a n : ℤ) = A192969 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17965953082459169214.correct : P17965953082459169214.Spec := by
  sequence_tactic Tactics.keepers_merged [A192969] [A192969.P17965953082459169214.f1, A192969.P17965953082459169214.a, A192969.P7873228549813334430.a] []

end A192969

/-! ## A192969.P4636700588923274215

`1+a(n-1)+a(n-2)+n` with `a(0)=1, a(1)=2`
-/

namespace A192969.P4636700588923274215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  1 + (a (n - 1) + a (n - 2)) + n

end

end A192969.P4636700588923274215

namespace A192969

/-- `1+a(n-1)+a(n-2)+n` -/
def P4636700588923274215.Spec : Prop :=
  ∀ n, (P4636700588923274215.a n : ℤ) = A192969 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4636700588923274215.correct : P4636700588923274215.Spec := by
  sequence_tactic Tactics.keepers_merged [A192969] [A192969.P4636700588923274215.a, A192969.P7873228549813334430.a] []

end A192969

/-! ## A192969.P17283020200647772613

`n-∑[a(n-1)-(2-a(n-2))]` with `a(0)=-1, a(1)=0`
-/

namespace A192969.P17283020200647772613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192969.P17283020200647772613

namespace A192969

/-- `n-∑[a(n-1)-(2-a(n-2))]` -/
def P17283020200647772613.Spec : Prop :=
  ∀ n, P17283020200647772613.a n = A192969 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17283020200647772613.correct : P17283020200647772613.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192969] [A192969.P17283020200647772613.f1, A192969.P17283020200647772613.a, A192969.P7873228549813334430.a] []

end A192969

/-! ## A192969.P7975876570819169506

`2*n-(n-1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A192969.P7975876570819169506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 * n : ℤ) - ((n : ℤ) - 1 - a (n - 1) - a (n - 2))

end

end A192969.P7975876570819169506

namespace A192969

/-- `2*n-(n-1-a(n-1)-a(n-2))` -/
def P7975876570819169506.Spec : Prop :=
  ∀ n, P7975876570819169506.a n = A192969 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7975876570819169506.correct : P7975876570819169506.Spec := by
  sequence_tactic Tactics.keepers_merged [A192969] [A192969.P7975876570819169506.a, A192969.P7873228549813334430.a] []

end A192969

/-! ## A192969.P7429563981581675462

`A192761(n)+1`
-/

namespace A192969.P7429563981581675462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + 1

end

end A192969.P7429563981581675462

namespace A192969

/-- `A192761(n)+1` -/
def P7429563981581675462.Spec : Prop :=
  ∀ n, P7429563981581675462.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7429563981581675462.correct : P7429563981581675462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P7429563981581675462.a, A192969.P7873228549813334430.a] [A192761, A192761.P3688288370924065045.a]

end A192969

/-! ## A192969.P6424015389404096401

`A192979(n)+n`
-/

namespace A192969.P6424015389404096401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n + (n : ℤ)

end

end A192969.P6424015389404096401

namespace A192969

/-- `A192979(n)+n` -/
def P6424015389404096401.Spec : Prop :=
  ∀ n, P6424015389404096401.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6424015389404096401.correct : P6424015389404096401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P6424015389404096401.a, A192969.P7873228549813334430.a] [A192979, A192979.P5333389634435802646.a]

end A192969

/-! ## A192969.P5145936060035933641

`∑[A013655(n)-1]-1`
-/

namespace A192969.P5145936060035933641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192969.P5145936060035933641

namespace A192969

/-- `∑[A013655(n)-1]-1` -/
def P5145936060035933641.Spec : Prop :=
  ∀ n, P5145936060035933641.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5145936060035933641.correct : P5145936060035933641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P5145936060035933641.f1, A192969.P5145936060035933641.a, A192969.P7873228549813334430.a] [A013655, A013655.P8111097168935384148.a]

end A192969

/-! ## A192969.P6605929148402891611

`A022318(n+1)-(n+3)`
-/

namespace A192969.P6605929148402891611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022318 (n + 1) - (n + 3 : ℤ)

end

end A192969.P6605929148402891611

namespace A192969

/-- `A022318(n+1)-(n+3)` -/
def P6605929148402891611.Spec : Prop :=
  ∀ n, P6605929148402891611.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6605929148402891611.correct : P6605929148402891611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P6605929148402891611.a, A192969.P7873228549813334430.a] [A022318, A022318.P6062539651723230646.a]

end A192969

/-! ## A192969.P7506108056377367937

`A001924(n)+A001595(n)`
-/

namespace A192969.P7506108056377367937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + A001595 n

end

end A192969.P7506108056377367937

namespace A192969

/-- `A001924(n)+A001595(n)` -/
def P7506108056377367937.Spec : Prop :=
  ∀ n, P7506108056377367937.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7506108056377367937.correct : P7506108056377367937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P7506108056377367937.a, A192969.P7873228549813334430.a] [A001595, A001595.P7415644279485961533.a, A001924, A001924.P6748893244149044388.a]

end A192969

/-! ## A192969.P6064057460901804123

`A192964(n)+A002062(n)`
-/

namespace A192969.P6064057460901804123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + A002062 n

end

end A192969.P6064057460901804123

namespace A192969

/-- `A192964(n)+A002062(n)` -/
def P6064057460901804123.Spec : Prop :=
  ∀ n, P6064057460901804123.a n = A192969 n

end A192969

/-! ## A192969.P5520329579322724809

`A210677(n)+A000045(n)`
-/

namespace A192969.P5520329579322724809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A000045 n

end

end A192969.P5520329579322724809

namespace A192969

/-- `A210677(n)+A000045(n)` -/
def P5520329579322724809.Spec : Prop :=
  ∀ n, P5520329579322724809.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5520329579322724809.correct : P5520329579322724809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P5520329579322724809.a, A192969.P7873228549813334430.a] [A000045, A000045.P11838749114346432762.a, A210677, A210677.P3032730701818167226.a]

end A192969

/-! ## A192969.P16008900504057390900

`A210730(n)+A001611(n)`
-/

namespace A192969.P16008900504057390900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A001611 n

end

end A192969.P16008900504057390900

namespace A192969

/-- `A210730(n)+A001611(n)` -/
def P16008900504057390900.Spec : Prop :=
  ∀ n, P16008900504057390900.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16008900504057390900.correct : P16008900504057390900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P16008900504057390900.a, A192969.P7873228549813334430.a] [A001611, A001611.P16593652898942925329.a, A210730, A210730.P6473718467525883520.a, A000045, A000045.P11838749114346432762.a]

end A192969

/-! ## A192969.P16965640842123942548

`A111314(n)+A104161(n)`
-/

namespace A192969.P16965640842123942548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n + A104161 n

end

end A192969.P16965640842123942548

namespace A192969

/-- `A111314(n)+A104161(n)` -/
def P16965640842123942548.Spec : Prop :=
  ∀ n, P16965640842123942548.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16965640842123942548.correct : P16965640842123942548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P16965640842123942548.a, A192969.P7873228549813334430.a] [A104161, A104161.P5632195011433953415.a, A111314, A111314.P12517068158908780936.a]

end A192969

/-! ## A192969.P18286823951908983192

`A182415(n)+A065220(n)`
-/

namespace A192969.P18286823951908983192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + A065220 n

end

end A192969.P18286823951908983192

namespace A192969

/-- `A182415(n)+A065220(n)` -/
def P18286823951908983192.Spec : Prop :=
  ∀ n, P18286823951908983192.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18286823951908983192.correct : P18286823951908983192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P18286823951908983192.a, A192969.P7873228549813334430.a] [A065220, A065220.P6653459094866898540.a, A182415, A182415.P17969464901256259987.a, A000045, A000045.P11838749114346432762.a]

end A192969

/-! ## A192969.P14891674105665995549

`A210673(n)+A111721(n)`
-/

namespace A192969.P14891674105665995549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210673 n + A111721 n

end

end A192969.P14891674105665995549

namespace A192969

/-- `A210673(n)+A111721(n)` -/
def P14891674105665995549.Spec : Prop :=
  ∀ n, P14891674105665995549.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14891674105665995549.correct : P14891674105665995549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P14891674105665995549.a, A192969.P7873228549813334430.a] [A111721, A111721.P8996990318149202434.a, A210673, A210673.P16713211653767744176.a]

end A192969

/-! ## A192969.P14987759580730277673

`A066982(n+1)+A001911(n)`
-/

namespace A192969.P14987759580730277673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066982 (n + 1) + A001911 n

end

end A192969.P14987759580730277673

namespace A192969

/-- `A066982(n+1)+A001911(n)` -/
def P14987759580730277673.Spec : Prop :=
  ∀ n, P14987759580730277673.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14987759580730277673.correct : P14987759580730277673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P14987759580730277673.a, A192969.P7873228549813334430.a] [A001911, A001911.P2299546665043418976.a, A066982, A066982.P5304761987955669287.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192969

/-! ## A192969.P14919682987824081813

`A192760(n)+A000045(n+1)`
-/

namespace A192969.P14919682987824081813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 n + A000045 (n + 1)

end

end A192969.P14919682987824081813

namespace A192969

/-- `A192760(n)+A000045(n+1)` -/
def P14919682987824081813.Spec : Prop :=
  ∀ n, P14919682987824081813.a n = A192969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14919682987824081813.correct : P14919682987824081813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192969] [A192969.P14919682987824081813.a, A192969.P7873228549813334430.a] [A000045, A000045.P11838749114346432762.a, A192760, A192760.P1234874715477310428.a]

end A192969

/-!
# A192970: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192970, the canonical program `A192970.P5984654360003705262` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192970 has offset 0).

The definition of A192970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192970.P10944054502292417151

`A000032(n+3)+A000045(n+4)-(n²+7*n+14)/2`
-/

namespace A192970.P10944054502292417151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 3) + A000045 (n + 4) : ℚ) - (n ^ 2 + 7 * n + 14 : ℚ) / 2

end

end A192970.P10944054502292417151

namespace A192970

/-- `A000032(n+3)+A000045(n+4)-(n²+7*n+14)/2` -/
def P10944054502292417151.Spec : Prop :=
  ∀ n, P10944054502292417151.a n = (A192970 n : ℚ)

end A192970

/-! ## A192970.P13271959670904402614

`2*A000045(n+4)+A000045(n+2)-(n²+7*n+14)/2`
-/

namespace A192970.P13271959670904402614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000045 (n + 4) + A000045 (n + 2) : ℚ) - (n ^ 2 + 7 * n + 14 : ℚ) / 2

end

end A192970.P13271959670904402614

namespace A192970

/-- `2*A000045(n+4)+A000045(n+2)-(n²+7*n+14)/2` -/
def P13271959670904402614.Spec : Prop :=
  ∀ n, P13271959670904402614.a n = (A192970 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13271959670904402614.correct : P13271959670904402614.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192970] [A192970.P13271959670904402614.a, A192970.P5984654360003705262.a] [A000045, A000045.P11838749114346432762.a]

end A192970

/-! ## A192970.P17119694658416484907

`ogf((x-x^2+2x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192970.P17119694658416484907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 2, -1] [1, -4, 5, -1, -2, 1] n

end

end A192970.P17119694658416484907

namespace A192970

/-- `ogf((x-x^2+2x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P17119694658416484907.Spec : Prop :=
  ∀ n, P17119694658416484907.a n = A192970 n

/-- Found by the tactic `generating_function`. -/
theorem P17119694658416484907.correct : P17119694658416484907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192970, Nat.add_sub_cancel, A192970.P17119694658416484907.a, A192970.P5984654360003705262.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192970

/-! ## A192970.P5984654360003705262

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=9, a(4)=21`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192970

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P5984654360003705262.Spec : Prop :=
  ∀ n, P5984654360003705262.a n = A192970 n

theorem P5984654360003705262.correct : P5984654360003705262.Spec := by
  intro n
  simp only [A192970]

end A192970

/-! ## A192970.P3290852831967210779

`∑[a(n-1)+a(n-2)+n]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192970.P3290852831967210779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192970.P3290852831967210779

namespace A192970

/-- `∑[a(n-1)+a(n-2)+n]` -/
def P3290852831967210779.Spec : Prop :=
  ∀ n, (P3290852831967210779.a n : ℤ) = A192970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3290852831967210779.correct : P3290852831967210779.Spec := by
  sequence_tactic Tactics.keepers_merged [A192970] [A192970.P3290852831967210779.f1, A192970.P3290852831967210779.a, A192970.P5984654360003705262.a] []

end A192970

/-! ## A192970.P12624989299381468168

`a(n-1)-(1-a(n-2)-∑[n])` with `a(0)=0, a(1)=1`
-/

namespace A192970.P12624989299381468168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - (1 - a (n - 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192970.P12624989299381468168

namespace A192970

/-- `a(n-1)-(1-a(n-2)-∑[n])` -/
def P12624989299381468168.Spec : Prop :=
  ∀ n, P12624989299381468168.a n = A192970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12624989299381468168.correct : P12624989299381468168.Spec := by
  sequence_tactic Tactics.keepers_merged [A192970] [A192970.P12624989299381468168.f1, A192970.P12624989299381468168.a, A192970.P5984654360003705262.a] []

end A192970

/-! ## A192970.P14639807120084949962

`n-1+a(n-1)+a(n-2)+C(n, 2)` with `a(0)=0, a(1)=1`
-/

namespace A192970.P14639807120084949962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n : ℤ) - 1 + (a (n - 1) + (a (n - 2) + (Nat.choose n 2 : ℤ)))

end

end A192970.P14639807120084949962

namespace A192970

/-- `n-1+a(n-1)+a(n-2)+C(n, 2)` -/
def P14639807120084949962.Spec : Prop :=
  ∀ n, P14639807120084949962.a n = A192970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14639807120084949962.correct : P14639807120084949962.Spec := by
  sequence_tactic Tactics.keepers_merged [A192970] [A192970.P14639807120084949962.a, A192970.P5984654360003705262.a] []

end A192970

/-! ## A192970.P8660382501973564220

`a(n-1)+a(n-1)-a(n-3)+n` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192970.P8660382501973564220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  a (n - 1) + (a (n - 1) - a (n - 3)) + (n : ℤ)

end

end A192970.P8660382501973564220

namespace A192970

/-- `a(n-1)+a(n-1)-a(n-3)+n` -/
def P8660382501973564220.Spec : Prop :=
  ∀ n, P8660382501973564220.a n = A192970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8660382501973564220.correct : P8660382501973564220.Spec := by
  sequence_tactic Tactics.keepers_merged [A192970] [A192970.P8660382501973564220.a, A192970.P5984654360003705262.a] []

end A192970

/-! ## A192970.P15115617851610316775

`a(n-1)-(a(n-3)-n-a(n-1))` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192970.P15115617851610316775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  a (n - 1) - (a (n - 3) - (n : ℤ) - a (n - 1))

end

end A192970.P15115617851610316775

namespace A192970

/-- `a(n-1)-(a(n-3)-n-a(n-1))` -/
def P15115617851610316775.Spec : Prop :=
  ∀ n, P15115617851610316775.a n = A192970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15115617851610316775.correct : P15115617851610316775.Spec := by
  sequence_tactic Tactics.keepers_merged [A192970] [A192970.P15115617851610316775.a, A192970.P5984654360003705262.a] []

end A192970

/-! ## A192970.P4265550614297378259

`A192979(n+1)-∑[n+1]`
-/

namespace A192970.P4265550614297378259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192970.P4265550614297378259

namespace A192970

/-- `A192979(n+1)-∑[n+1]` -/
def P4265550614297378259.Spec : Prop :=
  ∀ n, P4265550614297378259.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4265550614297378259.correct : P4265550614297378259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P4265550614297378259.f1, A192970.P4265550614297378259.a, A192970.P5984654360003705262.a] [A192979, A192979.P5333389634435802646.a]

end A192970

/-! ## A192970.P5594122013800232202

`A192969(n+1)-∑[n+2]`
-/

namespace A192970.P5594122013800232202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192970.P5594122013800232202

namespace A192970

/-- `A192969(n+1)-∑[n+2]` -/
def P5594122013800232202.Spec : Prop :=
  ∀ n, P5594122013800232202.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5594122013800232202.correct : P5594122013800232202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P5594122013800232202.f1, A192970.P5594122013800232202.a, A192970.P5984654360003705262.a] [A192969, A192969.P7873228549813334430.a]

end A192970

/-! ## A192970.P3935303973078780990

`A192980(n)+A161680(n)`
-/

namespace A192970.P3935303973078780990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192980 n + A161680 n

end

end A192970.P3935303973078780990

namespace A192970

/-- `A192980(n)+A161680(n)` -/
def P3935303973078780990.Spec : Prop :=
  ∀ n, P3935303973078780990.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3935303973078780990.correct : P3935303973078780990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P3935303973078780990.a, A192970.P5984654360003705262.a] [A161680, A161680.P17206074215489759881.a, A192980, A192980.P13154398871940206972.a]

end A192970

/-! ## A192970.P3131842268102586977

`A014162(n)-A000071(n+1)`
-/

namespace A192970.P3131842268102586977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 n - A000071 (n + 1)

end

end A192970.P3131842268102586977

namespace A192970

/-- `A014162(n)-A000071(n+1)` -/
def P3131842268102586977.Spec : Prop :=
  ∀ n, P3131842268102586977.a n = A192970 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3131842268102586977.correct : P3131842268102586977.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192970] [A192970.P3131842268102586977.a, A192970.P5984654360003705262.a] [A000071, A000071.P17543778731970887199.a, A014162, A014162.P17508837438932702874.f1, A014162.P17508837438932702874.a, A000045, A000045.P11838749114346432762.a]

end A192970

/-! ## A192970.P15057475386122899842

`A000217(n)+A192980(n)-n`
-/

namespace A192970.P15057475386122899842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A192980 n - (n : ℤ))

end

end A192970.P15057475386122899842

namespace A192970

/-- `A000217(n)+A192980(n)-n` -/
def P15057475386122899842.Spec : Prop :=
  ∀ n, P15057475386122899842.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15057475386122899842.correct : P15057475386122899842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P15057475386122899842.a, A192970.P5984654360003705262.a] [A000217, A000217.P10269402890581615239.a, A192980, A192980.P13154398871940206972.a]

end A192970

/-! ## A192970.P14478003096629079438

`∑[A001924(n)]-A000071(n+1)`
-/

namespace A192970.P14478003096629079438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000071 (n + 1)

end

end A192970.P14478003096629079438

namespace A192970

/-- `∑[A001924(n)]-A000071(n+1)` -/
def P14478003096629079438.Spec : Prop :=
  ∀ n, P14478003096629079438.a n = A192970 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14478003096629079438.correct : P14478003096629079438.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192970] [A192970.P14478003096629079438.f1, A192970.P14478003096629079438.a, A192970.P5984654360003705262.a] [A000071, A000071.P17543778731970887199.a, A001924, A001924.P6748893244149044388.a, A000045, A000045.P11838749114346432762.a]

end A192970

/-! ## A192970.P7859888788288130040

`∑[A001924(n)-A212804(n)]+1`
-/

namespace A192970.P7859888788288130040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n - A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192970.P7859888788288130040

namespace A192970

/-- `∑[A001924(n)-A212804(n)]+1` -/
def P7859888788288130040.Spec : Prop :=
  ∀ n, P7859888788288130040.a n = A192970 n

end A192970

/-! ## A192970.P4599362323637562279

`A116717(n+1)-A000045(n+1)`
-/

namespace A192970.P4599362323637562279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116717 (n + 1) - A000045 (n + 1)

end

end A192970.P4599362323637562279

namespace A192970

/-- `A116717(n+1)-A000045(n+1)` -/
def P4599362323637562279.Spec : Prop :=
  ∀ n, P4599362323637562279.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4599362323637562279.correct : P4599362323637562279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P4599362323637562279.a, A192970.P5984654360003705262.a] [A000045, A000045.P11838749114346432762.a, A116717, A116717.P7798815007813636985.a]

end A192970

/-! ## A192970.P1980188888573944727

`A192968(n)+∑[2*A000071(n+1)]`
-/

namespace A192970.P1980188888573944727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192968 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192970.P1980188888573944727

namespace A192970

/-- `A192968(n)+∑[2*A000071(n+1)]` -/
def P1980188888573944727.Spec : Prop :=
  ∀ n, P1980188888573944727.a n = A192970 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1980188888573944727.correct : P1980188888573944727.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192970] [A192970.P1980188888573944727.f1, A192970.P1980188888573944727.a, A192970.P5984654360003705262.a] [A000071, A000071.P17543778731970887199.a, A192968, A192968.P10843956129552738578.a, A000045, A000045.P11838749114346432762.a]

end A192970

/-! ## A192970.P14366718524029601534

`A116717(n+1)-(A000071(n+1)+1)`
-/

namespace A192970.P14366718524029601534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116717 (n + 1) - (A000071 (n + 1) + 1)

end

end A192970.P14366718524029601534

namespace A192970

/-- `A116717(n+1)-(A000071(n+1)+1)` -/
def P14366718524029601534.Spec : Prop :=
  ∀ n, P14366718524029601534.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14366718524029601534.correct : P14366718524029601534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P14366718524029601534.a, A192970.P5984654360003705262.a] [A000071, A000071.P17543778731970887199.a, A116717, A116717.P7798815007813636985.a, A000045, A000045.P11838749114346432762.a]

end A192970

/-! ## A192970.P5419000147120895485

`A192761(n+1)-(A000217(n+2)-2)`
-/

namespace A192970.P5419000147120895485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 (n + 1) - (A000217 (n + 2) - 2)

end

end A192970.P5419000147120895485

namespace A192970

/-- `A192761(n+1)-(A000217(n+2)-2)` -/
def P5419000147120895485.Spec : Prop :=
  ∀ n, P5419000147120895485.a n = A192970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5419000147120895485.correct : P5419000147120895485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192970] [A192970.P5419000147120895485.a, A192970.P5984654360003705262.a] [A000217, A000217.P10269402890581615239.a, A192761, A192761.P3688288370924065045.a]

end A192970

/-!
# A192971: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192971, the canonical program `A192971.P18091524558000890712` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192971 has offset 0).

The definition of A192971 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192971.P12491692024673241714

`ogf((1-x+5x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192971.P12491692024673241714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 5, -1] [1, -3, 2, 1, -1] n

end

end A192971.P12491692024673241714

namespace A192971

/-- `ogf((1-x+5x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P12491692024673241714.Spec : Prop :=
  ∀ n, P12491692024673241714.a n = A192971 n

/-- Found by the tactic `generating_function`. -/
theorem P12491692024673241714.correct : P12491692024673241714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192971, Nat.add_sub_cancel, A192971.P12491692024673241714.a, A192971.P18091524558000890712.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192971

/-! ## A192971.P10865438394941321224

`4*A000045(n+3)+A000032(n+2)-2*(2*n+5)`
-/

namespace A192971.P10865438394941321224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 3) + A000032 (n + 2) - (2 * (2 * n + 5) : ℤ)

end

end A192971.P10865438394941321224

namespace A192971

/-- `4*A000045(n+3)+A000032(n+2)-2*(2*n+5)` -/
def P10865438394941321224.Spec : Prop :=
  ∀ n, P10865438394941321224.a n = A192971 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10865438394941321224.correct : P10865438394941321224.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192971] [A192971.P10865438394941321224.a, A192971.P18091524558000890712.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192971

/-! ## A192971.P16623894859618586241

`5*A000045(n+3)+A000045(n+1)-2*(2*n+5)`
-/

namespace A192971.P16623894859618586241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 (n + 3) + A000045 (n + 1) - (2 * (2 * n + 5) : ℤ)

end

end A192971.P16623894859618586241

namespace A192971

/-- `5*A000045(n+3)+A000045(n+1)-2*(2*n+5)` -/
def P16623894859618586241.Spec : Prop :=
  ∀ n, P16623894859618586241.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16623894859618586241.correct : P16623894859618586241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P16623894859618586241.a, A192971.P18091524558000890712.a] [A000045, A000045.P11838749114346432762.a]

end A192971

/-! ## A192971.P18091524558000890712

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=9, a(3)=21`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192971

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P18091524558000890712.Spec : Prop :=
  ∀ n, P18091524558000890712.a n = A192971 n

theorem P18091524558000890712.correct : P18091524558000890712.Spec := by
  intro n
  simp only [A192971]

end A192971

/-! ## A192971.P5046693065098120607

`∑[a(n-1)+a(n-2)+4]` with `a(0)=1, a(1)=1, a(2)=7`
-/

namespace A192971.P5046693065098120607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 7] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192971.P5046693065098120607

namespace A192971

/-- `∑[a(n-1)+a(n-2)+4]` -/
def P5046693065098120607.Spec : Prop :=
  ∀ n, (P5046693065098120607.a n : ℤ) = A192971 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5046693065098120607.correct : P5046693065098120607.Spec := by
  sequence_tactic Tactics.keepers_merged [A192971] [A192971.P5046693065098120607.f1, A192971.P5046693065098120607.a, A192971.P18091524558000890712.a] []

end A192971

/-! ## A192971.P3482135500007009563

`4*n-2+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A192971.P3482135500007009563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (4 * n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A192971.P3482135500007009563

namespace A192971

/-- `4*n-2+a(n-1)+a(n-2)` -/
def P3482135500007009563.Spec : Prop :=
  ∀ n, P3482135500007009563.a n = A192971 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3482135500007009563.correct : P3482135500007009563.Spec := by
  sequence_tactic Tactics.keepers_merged [A192971] [A192971.P3482135500007009563.a, A192971.P18091524558000890712.a] []

end A192971

/-! ## A192971.P2076505085086343112

`4*n-(2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A192971.P2076505085086343112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (4 * n : ℤ) - (2 - a (n - 1) - a (n - 2))

end

end A192971.P2076505085086343112

namespace A192971

/-- `4*n-(2-a(n-1)-a(n-2))` -/
def P2076505085086343112.Spec : Prop :=
  ∀ n, P2076505085086343112.a n = A192971 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2076505085086343112.correct : P2076505085086343112.Spec := by
  sequence_tactic Tactics.keepers_merged [A192971] [A192971.P2076505085086343112.a, A192971.P18091524558000890712.a] []

end A192971

/-! ## A192971.P664764851276275649

`A192753(n)+1`
-/

namespace A192971.P664764851276275649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n + 1

end

end A192971.P664764851276275649

namespace A192971

/-- `A192753(n)+1` -/
def P664764851276275649.Spec : Prop :=
  ∀ n, P664764851276275649.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P664764851276275649.correct : P664764851276275649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P664764851276275649.a, A192971.P18091524558000890712.a] [A192753, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a]

end A192971

/-! ## A192971.P6484733088919523278

`A192975(n)+A000045(n)`
-/

namespace A192971.P6484733088919523278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192975 n + A000045 n

end

end A192971.P6484733088919523278

namespace A192971

/-- `A192975(n)+A000045(n)` -/
def P6484733088919523278.Spec : Prop :=
  ∀ n, P6484733088919523278.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6484733088919523278.correct : P6484733088919523278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P6484733088919523278.a, A192971.P18091524558000890712.a] [A000045, A000045.P11838749114346432762.a, A192975, A192975.P2558519318076799681.a]

end A192971

/-! ## A192971.P18313271967736432435

`A192749(n)+A001595(n)`
-/

namespace A192971.P18313271967736432435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 n + A001595 n

end

end A192971.P18313271967736432435

namespace A192971

/-- `A192749(n)+A001595(n)` -/
def P18313271967736432435.Spec : Prop :=
  ∀ n, P18313271967736432435.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18313271967736432435.correct : P18313271967736432435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P18313271967736432435.a, A192971.P18091524558000890712.a] [A001595, A001595.P7415644279485961533.a, A192749, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a]

end A192971

/-! ## A192971.P8626601316296466449

`A192954(n)+A001891(n)`
-/

namespace A192971.P8626601316296466449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n + A001891 n

end

end A192971.P8626601316296466449

namespace A192971

/-- `A192954(n)+A001891(n)` -/
def P8626601316296466449.Spec : Prop :=
  ∀ n, P8626601316296466449.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8626601316296466449.correct : P8626601316296466449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P8626601316296466449.a, A192971.P18091524558000890712.a] [A001891, A001891.P1203612219658713837.a, A192954, A192954.P6151483265708356681.a]

end A192971

/-! ## A192971.P10990546561431865665

`A210678(n)+A192951(n)`
-/

namespace A192971.P10990546561431865665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n + A192951 n

end

end A192971.P10990546561431865665

namespace A192971

/-- `A210678(n)+A192951(n)` -/
def P10990546561431865665.Spec : Prop :=
  ∀ n, P10990546561431865665.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10990546561431865665.correct : P10990546561431865665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P10990546561431865665.a, A192971.P18091524558000890712.a] [A192951, A192951.P17679009694418664798.a, A210678, A210678.P13397637260736914319.a, A000285, A000285.P4375140302630972773.a]

end A192971

/-! ## A192971.P12295389954963537280

`∑[A182415(n)]-A000045(n)`
-/

namespace A192971.P12295389954963537280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000045 n

end

end A192971.P12295389954963537280

namespace A192971

/-- `∑[A182415(n)]-A000045(n)` -/
def P12295389954963537280.Spec : Prop :=
  ∀ n, P12295389954963537280.a n = A192971 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12295389954963537280.correct : P12295389954963537280.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192971] [A192971.P12295389954963537280.f1, A192971.P12295389954963537280.a, A192971.P18091524558000890712.a] [A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192971

/-! ## A192971.P7848540791363643743

`A192751(n)+A000045(n+1)`
-/

namespace A192971.P7848540791363643743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192751 n + A000045 (n + 1)

end

end A192971.P7848540791363643743

namespace A192971

/-- `A192751(n)+A000045(n+1)` -/
def P7848540791363643743.Spec : Prop :=
  ∀ n, P7848540791363643743.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7848540791363643743.correct : P7848540791363643743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P7848540791363643743.a, A192971.P18091524558000890712.a] [A000045, A000045.P11838749114346432762.a, A192751, A192751.P18364548189008274517.a]

end A192971

/-! ## A192971.P3873505748867327413

`A210730(n)+A116730(n+1)`
-/

namespace A192971.P3873505748867327413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A116730 (n + 1)

end

end A192971.P3873505748867327413

namespace A192971

/-- `A210730(n)+A116730(n+1)` -/
def P3873505748867327413.Spec : Prop :=
  ∀ n, P3873505748867327413.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3873505748867327413.correct : P3873505748867327413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P3873505748867327413.a, A192971.P18091524558000890712.a] [A116730, A116730.P13133423435698078167.a, A210730, A210730.P6473718467525883520.a]

end A192971

/-! ## A192971.P17717753369438407275

`A192981(n+1)+A192956(n)`
-/

namespace A192971.P17717753369438407275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 (n + 1) + A192956 n

end

end A192971.P17717753369438407275

namespace A192971

/-- `A192981(n+1)+A192956(n)` -/
def P17717753369438407275.Spec : Prop :=
  ∀ n, P17717753369438407275.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17717753369438407275.correct : P17717753369438407275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P17717753369438407275.a, A192971.P18091524558000890712.a] [A192956, A192956.P5250262210065637541.a, A192981, A192981.P17637406634458714216.a]

end A192971

/-! ## A192971.P18209938657840473504

`A210677(n)+A192748(n+1)`
-/

namespace A192971.P18209938657840473504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A192748 (n + 1)

end

end A192971.P18209938657840473504

namespace A192971

/-- `A210677(n)+A192748(n+1)` -/
def P18209938657840473504.Spec : Prop :=
  ∀ n, P18209938657840473504.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18209938657840473504.correct : P18209938657840473504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P18209938657840473504.a, A192971.P18091524558000890712.a] [A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a, A210677, A210677.P3032730701818167226.a]

end A192971

/-! ## A192971.P3222557287482622962

`A192951(n)+A210731(n)+1`
-/

namespace A192971.P3222557287482622962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A210731 n + 1)

end

end A192971.P3222557287482622962

namespace A192971

/-- `A192951(n)+A210731(n)+1` -/
def P3222557287482622962.Spec : Prop :=
  ∀ n, P3222557287482622962.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3222557287482622962.correct : P3222557287482622962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P3222557287482622962.a, A192971.P18091524558000890712.a] [A192951, A192951.P17679009694418664798.a, A210731, A210731.P15806880978871814020.a, A000285, A000285.P4375140302630972773.a]

end A192971

/-! ## A192971.P16931455195360467953

`A212804(n+1)+A192975(n)`
-/

namespace A192971.P16931455195360467953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 1) + A192975 n

end

end A192971.P16931455195360467953

namespace A192971

/-- `A212804(n+1)+A192975(n)` -/
def P16931455195360467953.Spec : Prop :=
  ∀ n, P16931455195360467953.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16931455195360467953.correct : P16931455195360467953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P16931455195360467953.a, A192971.P18091524558000890712.a] [A192975, A192975.P2558519318076799681.a, A212804, A212804.P11720252403142705008.a]

end A192971

/-! ## A192971.P11840513798630050740

`A192973(n+1)-A000045(n)`
-/

namespace A192971.P11840513798630050740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192973 (n + 1) - A000045 n

end

end A192971.P11840513798630050740

namespace A192971

/-- `A192973(n+1)-A000045(n)` -/
def P11840513798630050740.Spec : Prop :=
  ∀ n, P11840513798630050740.a n = A192971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11840513798630050740.correct : P11840513798630050740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192971] [A192971.P11840513798630050740.a, A192971.P18091524558000890712.a] [A000045, A000045.P11838749114346432762.a, A192973, A192973.P13368377829101834098.a]

end A192971

/-!
# A192972: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192972, the canonical program `A192972.P1540591369796947621` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192972 has offset 0).

The definition of A192972 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192972.P1138190747051554187

`4*A000045(n+4)+A000032(n+3)-2*(n²+4*n+8)`
-/

namespace A192972.P1138190747051554187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 4) + A000032 (n + 3) - (2 * (n ^ 2 + 4 * n + 8) : ℤ)

end

end A192972.P1138190747051554187

namespace A192972

/-- `4*A000045(n+4)+A000032(n+3)-2*(n²+4*n+8)` -/
def P1138190747051554187.Spec : Prop :=
  ∀ n, P1138190747051554187.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1138190747051554187.correct : P1138190747051554187.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P1138190747051554187.a, A192972.P1540591369796947621.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192972

/-! ## A192972.P12349096332598662421

`5*A000045(n+4)+A000045(n+2)-2*(n²+4*n+8)`
-/

namespace A192972.P12349096332598662421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 (n + 4) + A000045 (n + 2) - (2 * (n ^ 2 + 4 * n + 8) : ℤ)

end

end A192972.P12349096332598662421

namespace A192972

/-- `5*A000045(n+4)+A000045(n+2)-2*(n²+4*n+8)` -/
def P12349096332598662421.Spec : Prop :=
  ∀ n, P12349096332598662421.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12349096332598662421.correct : P12349096332598662421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P12349096332598662421.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a]

end A192972

/-! ## A192972.P1541406022039441378

`ogf((x-x^2+5x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192972.P1541406022039441378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 5, -1] [1, -4, 5, -1, -2, 1] n

end

end A192972.P1541406022039441378

namespace A192972

/-- `ogf((x-x^2+5x^3-x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P1541406022039441378.Spec : Prop :=
  ∀ n, P1541406022039441378.a n = A192972 n

/-- Found by the tactic `generating_function`. -/
theorem P1541406022039441378.correct : P1541406022039441378.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192972, Nat.add_sub_cancel, A192972.P1541406022039441378.a, A192972.P1540591369796947621.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192972

/-! ## A192972.P1540591369796947621

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=12, a(4)=33`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192972

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P1540591369796947621.Spec : Prop :=
  ∀ n, P1540591369796947621.a n = A192972 n

theorem P1540591369796947621.correct : P1540591369796947621.Spec := by
  intro n
  simp only [A192972]

end A192972

/-! ## A192972.P10470499153625670889

`A192971(n+1)-2*(n+1)²`
-/

namespace A192972.P10470499153625670889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 (n + 1) - (2 * (n + 1) ^ 2 : ℤ)

end

end A192972.P10470499153625670889

namespace A192972

/-- `A192971(n+1)-2*(n+1)²` -/
def P10470499153625670889.Spec : Prop :=
  ∀ n, P10470499153625670889.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10470499153625670889.correct : P10470499153625670889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P10470499153625670889.a, A192972.P1540591369796947621.a] [A192971, A192971.P18091524558000890712.a]

end A192972

/-! ## A192972.P12788278089108640630

`A192955(n)+A163250(n)`
-/

namespace A192972.P12788278089108640630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n + A163250 n

end

end A192972.P12788278089108640630

namespace A192972

/-- `A192955(n)+A163250(n)` -/
def P12788278089108640630.Spec : Prop :=
  ∀ n, P12788278089108640630.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12788278089108640630.correct : P12788278089108640630.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P12788278089108640630.a, A192972.P1540591369796947621.a] [A163250, A163250.P709852108617925705.a, A192955, A192955.P1552245814087774324.a, A000045, A000045.P11838749114346432762.a]

end A192972

/-! ## A192972.P8804900357103374605

`A192976(n)+A000071(n+1)`
-/

namespace A192972.P8804900357103374605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192976 n + A000071 (n + 1)

end

end A192972.P8804900357103374605

namespace A192972

/-- `A192976(n)+A000071(n+1)` -/
def P8804900357103374605.Spec : Prop :=
  ∀ n, P8804900357103374605.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8804900357103374605.correct : P8804900357103374605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P8804900357103374605.a, A192972.P1540591369796947621.a] [A000071, A000071.P17543778731970887199.a, A192976, A192976.P11978037907667082293.a, A000045, A000045.P11838749114346432762.a]

end A192972

/-! ## A192972.P16542847802875454266

`A192974(n)-A000071(n+1)`
-/

namespace A192972.P16542847802875454266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192974 n - A000071 (n + 1)

end

end A192972.P16542847802875454266

namespace A192972

/-- `A192974(n)-A000071(n+1)` -/
def P16542847802875454266.Spec : Prop :=
  ∀ n, P16542847802875454266.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16542847802875454266.correct : P16542847802875454266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P16542847802875454266.a, A192972.P1540591369796947621.a] [A000071, A000071.P17543778731970887199.a, A192974, A192974.P15837824119155423725.a, A000045, A000045.P11838749114346432762.a]

end A192972

/-! ## A192972.P6721963431818045931

`A000045(n)+2*A163250(n)`
-/

namespace A192972.P6721963431818045931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + 2 * A163250 n

end

end A192972.P6721963431818045931

namespace A192972

/-- `A000045(n)+2*A163250(n)` -/
def P6721963431818045931.Spec : Prop :=
  ∀ n, P6721963431818045931.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6721963431818045931.correct : P6721963431818045931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P6721963431818045931.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a, A163250, A163250.P709852108617925705.a]

end A192972

/-! ## A192972.P12014215556102838916

`2*A192955(n)-A000045(n)`
-/

namespace A192972.P12014215556102838916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192955 n - A000045 n

end

end A192972.P12014215556102838916

namespace A192972

/-- `2*A192955(n)-A000045(n)` -/
def P12014215556102838916.Spec : Prop :=
  ∀ n, P12014215556102838916.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12014215556102838916.correct : P12014215556102838916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P12014215556102838916.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a, A192955, A192955.P1552245814087774324.a]

end A192972

/-! ## A192972.P2591953421399693222

`A192978(n)+A192982(n)-n`
-/

namespace A192972.P2591953421399693222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n + (A192982 n - (n : ℤ))

end

end A192972.P2591953421399693222

namespace A192972

/-- `A192978(n)+A192982(n)-n` -/
def P2591953421399693222.Spec : Prop :=
  ∀ n, P2591953421399693222.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2591953421399693222.correct : P2591953421399693222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P2591953421399693222.a, A192972.P1540591369796947621.a] [A192978, A192978.P14549414284370388916.a, A192982, A192982.P12608139304124315547.a]

end A192972

/-! ## A192972.P1883701324922980937

`A192974(n)+1-∑[A212804(n)]`
-/

namespace A192972.P1883701324922980937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192974 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192972.P1883701324922980937

namespace A192972

/-- `A192974(n)+1-∑[A212804(n)]` -/
def P1883701324922980937.Spec : Prop :=
  ∀ n, P1883701324922980937.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1883701324922980937.correct : P1883701324922980937.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P1883701324922980937.f1, A192972.P1883701324922980937.a, A192972.P1540591369796947621.a] [A192974, A192974.P15837824119155423725.a, A212804, A212804.P11720252403142705008.a]

end A192972

/-! ## A192972.P8283448671152360295

`A192951(n)+A192978(n)-n²`
-/

namespace A192972.P8283448671152360295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192978 n - (n ^ 2 : ℤ))

end

end A192972.P8283448671152360295

namespace A192972

/-- `A192951(n)+A192978(n)-n²` -/
def P8283448671152360295.Spec : Prop :=
  ∀ n, P8283448671152360295.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8283448671152360295.correct : P8283448671152360295.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P8283448671152360295.a, A192972.P1540591369796947621.a] [A192951, A192951.P17679009694418664798.a, A192978, A192978.P14549414284370388916.a, A000285, A000285.P4375140302630972773.a]

end A192972

/-! ## A192972.P3688083784043416476

`A192976(n)+A000045(n+1)-1`
-/

namespace A192972.P3688083784043416476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192976 n + (A000045 (n + 1) - 1)

end

end A192972.P3688083784043416476

namespace A192972

/-- `A192976(n)+A000045(n+1)-1` -/
def P3688083784043416476.Spec : Prop :=
  ∀ n, P3688083784043416476.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3688083784043416476.correct : P3688083784043416476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P3688083784043416476.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a, A192976, A192976.P11978037907667082293.a]

end A192972

/-! ## A192972.P4243079054632794993

`A192974(n)-(A000045(n+1)-1)`
-/

namespace A192972.P4243079054632794993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192974 n - (A000045 (n + 1) - 1)

end

end A192972.P4243079054632794993

namespace A192972

/-- `A192974(n)-(A000045(n+1)-1)` -/
def P4243079054632794993.Spec : Prop :=
  ∀ n, P4243079054632794993.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4243079054632794993.correct : P4243079054632794993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P4243079054632794993.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a, A192974, A192974.P15837824119155423725.a]

end A192972

/-! ## A192972.P15656777046429254439

`A192976(n)+A019274(n+1)/2`
-/

namespace A192972.P15656777046429254439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192976 n : ℚ) + (A019274 (n + 1) : ℚ) / 2

end

end A192972.P15656777046429254439

namespace A192972

/-- `A192976(n)+A019274(n+1)/2` -/
def P15656777046429254439.Spec : Prop :=
  ∀ n, P15656777046429254439.a n = (A192972 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15656777046429254439.correct : P15656777046429254439.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P15656777046429254439.a, A192972.P1540591369796947621.a] [A019274, A019274.P14139806031149399444.a, A192976, A192976.P11978037907667082293.a]

end A192972

/-! ## A192972.P7017786089236028530

`A192974(n)-A019274(n+1)/2`
-/

namespace A192972.P7017786089236028530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192974 n : ℚ) - (A019274 (n + 1) : ℚ) / 2

end

end A192972.P7017786089236028530

namespace A192972

/-- `A192974(n)-A019274(n+1)/2` -/
def P7017786089236028530.Spec : Prop :=
  ∀ n, P7017786089236028530.a n = (A192972 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7017786089236028530.correct : P7017786089236028530.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P7017786089236028530.a, A192972.P1540591369796947621.a] [A019274, A019274.P14139806031149399444.a, A192974, A192974.P15837824119155423725.a]

end A192972

/-! ## A192972.P7110645879334762365

`A192963(n)+A192965(n)-A000045(n)`
-/

namespace A192972.P7110645879334762365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192963 n + (A192965 n - A000045 n)

end

end A192972.P7110645879334762365

namespace A192972

/-- `A192963(n)+A192965(n)-A000045(n)` -/
def P7110645879334762365.Spec : Prop :=
  ∀ n, P7110645879334762365.a n = A192972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7110645879334762365.correct : P7110645879334762365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192972] [A192972.P7110645879334762365.a, A192972.P1540591369796947621.a] [A000045, A000045.P11838749114346432762.a, A192963, A192963.P4649034701834742543.a, A192965, A192965.P7180532051949792776.a]

end A192972

/-! ## A192972.P13520569188601337870

`A192952(n)+A192974(n)-A192951(n)`
-/

namespace A192972.P13520569188601337870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 n + (A192974 n - A192951 n)

end

end A192972.P13520569188601337870

namespace A192972

/-- `A192952(n)+A192974(n)-A192951(n)` -/
def P13520569188601337870.Spec : Prop :=
  ∀ n, P13520569188601337870.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13520569188601337870.correct : P13520569188601337870.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P13520569188601337870.a, A192972.P1540591369796947621.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192974, A192974.P15837824119155423725.a, A000285, A000285.P4375140302630972773.a]

end A192972

/-! ## A192972.P12964804926767987529

`A192951(n)+A192976(n)-A192952(n)`
-/

namespace A192972.P12964804926767987529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192976 n - A192952 n)

end

end A192972.P12964804926767987529

namespace A192972

/-- `A192951(n)+A192976(n)-A192952(n)` -/
def P12964804926767987529.Spec : Prop :=
  ∀ n, P12964804926767987529.a n = A192972 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12964804926767987529.correct : P12964804926767987529.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192972] [A192972.P12964804926767987529.a, A192972.P1540591369796947621.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192976, A192976.P11978037907667082293.a, A000285, A000285.P4375140302630972773.a]

end A192972

/-!
# A192973: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192973, the canonical program `A192973.P13368377829101834098` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192973 has offset 1).

The definition of A192973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192973.P1864023897925102716

`ogf((1+3x^2)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192973.P1864023897925102716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3] [1, -3, 2, 1, -1] n

end

end A192973.P1864023897925102716

namespace A192973

/-- `ogf((1+3x^2)/(1-3x+2x^2+x^3-x^4))` -/
def P1864023897925102716.Spec : Prop :=
  ∀ n, P1864023897925102716.a n = A192973 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1864023897925102716.correct : P1864023897925102716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192973, Nat.add_sub_cancel, A192973.P1864023897925102716.a, A192973.P13368377829101834098.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192973

/-! ## A192973.P14778270877418946773

`A000032(n+5)-A000045(n)-2*(2*(n+1)+3)`
-/

namespace A192973.P14778270877418946773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 5) - A000045 n - (2 * (2 * (n + 1) + 3) : ℤ)

end

end A192973.P14778270877418946773

namespace A192973

/-- `A000032(n+5)-A000045(n)-2*(2*(n+1)+3)` -/
def P14778270877418946773.Spec : Prop :=
  ∀ n, P14778270877418946773.a n = A192973 (n + 1)

end A192973

/-! ## A192973.P2000174621932882448

`A000045(n+5)+3*A000045(n+3)-2*(2*(n+1)+3)`
-/

namespace A192973.P2000174621932882448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 5) + 3 * A000045 (n + 3) - (2 * (2 * (n + 1) + 3) : ℤ)

end

end A192973.P2000174621932882448

namespace A192973

/-- `A000045(n+5)+3*A000045(n+3)-2*(2*(n+1)+3)` -/
def P2000174621932882448.Spec : Prop :=
  ∀ n, P2000174621932882448.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2000174621932882448.correct : P2000174621932882448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P2000174621932882448.a, A192973.P13368377829101834098.a] [A000045, A000045.P11838749114346432762.a]

end A192973

/-! ## A192973.P13368377829101834098

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=23`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192973

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P13368377829101834098.Spec : Prop :=
  ∀ n, P13368377829101834098.a n = A192973 (n + 1)

theorem P13368377829101834098.correct : P13368377829101834098.Spec := by
  intro n
  simp only [A192973, Nat.add_sub_cancel]

end A192973

/-! ## A192973.P18092960712568007124

`∑[ogf((1+3x^2)/(1-2x+x^3))]`
-/

namespace A192973.P18092960712568007124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P18092960712568007124

namespace A192973

/-- `∑[ogf((1+3x^2)/(1-2x+x^3))]` -/
def P18092960712568007124.Spec : Prop :=
  ∀ n, P18092960712568007124.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18092960712568007124.correct : P18092960712568007124.Spec := by
  sequence_tactic Tactics.keepers_merged [A192973] [A192973.P18092960712568007124.f1, A192973.P18092960712568007124.a, A192973.P13368377829101834098.a] []

end A192973

/-! ## A192973.P15650954576345398078

`∑[a(n-1)+a(n-2)+4]` with `a(0)=1, a(1)=2`
-/

namespace A192973.P15650954576345398078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P15650954576345398078

namespace A192973

/-- `∑[a(n-1)+a(n-2)+4]` -/
def P15650954576345398078.Spec : Prop :=
  ∀ n, (P15650954576345398078.a n : ℤ) = A192973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15650954576345398078.correct : P15650954576345398078.Spec := by
  sequence_tactic Tactics.keepers_merged [A192973] [A192973.P15650954576345398078.f1, A192973.P15650954576345398078.a, A192973.P13368377829101834098.a] []

end A192973

/-! ## A192973.P18136046007257495867

`∑[2*a(n-1)-a(n-3)]` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A192973.P18136046007257495867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P18136046007257495867

namespace A192973

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P18136046007257495867.Spec : Prop :=
  ∀ n, P18136046007257495867.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18136046007257495867.correct : P18136046007257495867.Spec := by
  sequence_tactic Tactics.keepers_merged [A192973] [A192973.P18136046007257495867.f1, A192973.P18136046007257495867.a, A192973.P13368377829101834098.a] []

end A192973

/-! ## A192973.P5311988954852957606

`4*n-2+a(n-1)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A192973.P5311988954852957606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (4 * n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A192973.P5311988954852957606

namespace A192973

/-- `4*n-2+a(n-1)+a(n-2)` -/
def P5311988954852957606.Spec : Prop :=
  ∀ n, P5311988954852957606.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5311988954852957606.correct : P5311988954852957606.Spec := by
  sequence_tactic Tactics.keepers_merged [A192973] [A192973.P5311988954852957606.a, A192973.P13368377829101834098.a] []

end A192973

/-! ## A192973.P7001859876672190832

`4*n-(2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A192973.P7001859876672190832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (4 * n : ℤ) - (2 - a (n - 1) - a (n - 2))

end

end A192973.P7001859876672190832

namespace A192973

/-- `4*n-(2-a(n-1)-a(n-2))` -/
def P7001859876672190832.Spec : Prop :=
  ∀ n, P7001859876672190832.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7001859876672190832.correct : P7001859876672190832.Spec := by
  sequence_tactic Tactics.keepers_merged [A192973] [A192973.P7001859876672190832.a, A192973.P13368377829101834098.a] []

end A192973

/-! ## A192973.P1461909591650185785

`∑[A182415(n)]`
-/

namespace A192973.P1461909591650185785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P1461909591650185785

namespace A192973

/-- `∑[A182415(n)]` -/
def P1461909591650185785.Spec : Prop :=
  ∀ n, P1461909591650185785.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1461909591650185785.correct : P1461909591650185785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P1461909591650185785.f1, A192973.P1461909591650185785.a, A192973.P13368377829101834098.a] [A182415, A182415.P17969464901256259987.a]

end A192973

/-! ## A192973.P10896395514480474226

`∑[A171237(n)-1]`
-/

namespace A192973.P10896395514480474226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P10896395514480474226

namespace A192973

/-- `∑[A171237(n)-1]` -/
def P10896395514480474226.Spec : Prop :=
  ∀ n, P10896395514480474226.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10896395514480474226.correct : P10896395514480474226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P10896395514480474226.f1, A192973.P10896395514480474226.a, A192973.P13368377829101834098.a] [A171237, A171237.P626281817406296960.a]

end A192973

/-! ## A192973.P15444595056774769796

`∑[A210677(n)+n]`
-/

namespace A192973.P15444595056774769796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P15444595056774769796

namespace A192973

/-- `∑[A210677(n)+n]` -/
def P15444595056774769796.Spec : Prop :=
  ∀ n, P15444595056774769796.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15444595056774769796.correct : P15444595056774769796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P15444595056774769796.f1, A192973.P15444595056774769796.a, A192973.P13368377829101834098.a] [A210677, A210677.P3032730701818167226.a]

end A192973

/-! ## A192973.P11881117784412274925

`A192755(n)+1+n`
-/

namespace A192973.P11881117784412274925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192755 n + 1 + (n : ℤ)

end

end A192973.P11881117784412274925

namespace A192973

/-- `A192755(n)+1+n` -/
def P11881117784412274925.Spec : Prop :=
  ∀ n, P11881117784412274925.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11881117784412274925.correct : P11881117784412274925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P11881117784412274925.a, A192973.P13368377829101834098.a] [A192755, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a]

end A192973

/-! ## A192973.P14938401393073203032

`∑[A022309(n+1)-3]`
-/

namespace A192973.P14938401393073203032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022309 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P14938401393073203032

namespace A192973

/-- `∑[A022309(n+1)-3]` -/
def P14938401393073203032.Spec : Prop :=
  ∀ n, P14938401393073203032.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14938401393073203032.correct : P14938401393073203032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P14938401393073203032.f1, A192973.P14938401393073203032.a, A192973.P13368377829101834098.a] [A022309, A022309.P16069793036239963023.a]

end A192973

/-! ## A192973.P6195860706562003894

`∑[A022095(n+1)-4]`
-/

namespace A192973.P6195860706562003894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P6195860706562003894

namespace A192973

/-- `∑[A022095(n+1)-4]` -/
def P6195860706562003894.Spec : Prop :=
  ∀ n, P6195860706562003894.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6195860706562003894.correct : P6195860706562003894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P6195860706562003894.f1, A192973.P6195860706562003894.a, A192973.P13368377829101834098.a] [A022095, A022095.P17672997871501638119.a]

end A192973

/-! ## A192973.P9449468703513168978

`∑[A210730(n)+1+n]`
-/

namespace A192973.P9449468703513168978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P9449468703513168978

namespace A192973

/-- `∑[A210730(n)+1+n]` -/
def P9449468703513168978.Spec : Prop :=
  ∀ n, P9449468703513168978.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9449468703513168978.correct : P9449468703513168978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P9449468703513168978.f1, A192973.P9449468703513168978.a, A192973.P13368377829101834098.a] [A210730, A210730.P6473718467525883520.a]

end A192973

/-! ## A192973.P1943486032004019807

`∑[A192964(n)+2*n]`
-/

namespace A192973.P1943486032004019807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192973.P1943486032004019807

namespace A192973

/-- `∑[A192964(n)+2*n]` -/
def P1943486032004019807.Spec : Prop :=
  ∀ n, P1943486032004019807.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1943486032004019807.correct : P1943486032004019807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P1943486032004019807.f1, A192973.P1943486032004019807.a, A192973.P13368377829101834098.a] [A192964, A192964.P13304285455171180663.a]

end A192973

/-! ## A192973.P4026452374772117171

`A192965(n+1)+∑[2*n]`
-/

namespace A192973.P4026452374772117171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192965 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192973.P4026452374772117171

namespace A192973

/-- `A192965(n+1)+∑[2*n]` -/
def P4026452374772117171.Spec : Prop :=
  ∀ n, P4026452374772117171.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4026452374772117171.correct : P4026452374772117171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P4026452374772117171.f1, A192973.P4026452374772117171.a, A192973.P13368377829101834098.a] [A192965, A192965.P7180532051949792776.a]

end A192973

/-! ## A192973.P17837600594026144820

`A192971(n)+A000045(n)`
-/

namespace A192973.P17837600594026144820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 n + A000045 n

end

end A192973.P17837600594026144820

namespace A192973

/-- `A192971(n)+A000045(n)` -/
def P17837600594026144820.Spec : Prop :=
  ∀ n, P17837600594026144820.a n = A192973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17837600594026144820.correct : P17837600594026144820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192973] [A192973.P17837600594026144820.a, A192973.P13368377829101834098.a] [A000045, A000045.P11838749114346432762.a, A192971, A192971.P18091524558000890712.a]

end A192973

/-! ## A192973.P6727591802397225531

`A192753(n)+A001611(n)`
-/

namespace A192973.P6727591802397225531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n + A001611 n

end

end A192973.P6727591802397225531

namespace A192973

/-- `A192753(n)+A001611(n)` -/
def P6727591802397225531.Spec : Prop :=
  ∀ n, P6727591802397225531.a n = A192973 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6727591802397225531.correct : P6727591802397225531.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192973] [A192973.P6727591802397225531.a, A192973.P13368377829101834098.a] [A001611, A001611.P16593652898942925329.a, A192753, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a, A000045, A000045.P11838749114346432762.a]

end A192973

/-!
# A192974: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192974, the canonical program `A192974.P15837824119155423725` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192974 has offset 0).

The definition of A192974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192974.P12190047959994918773

`A000045(n+7)+A000032(n+3)-2*n*(n+4)-17`
-/

namespace A192974.P12190047959994918773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 7) + A000032 (n + 3) - (2 * n * (n + 4) : ℤ) - 17

end

end A192974.P12190047959994918773

namespace A192974

/-- `A000045(n+7)+A000032(n+3)-2*n*(n+4)-17` -/
def P12190047959994918773.Spec : Prop :=
  ∀ n, P12190047959994918773.a n = A192974 n

end A192974

/-! ## A192974.P9677380856003770302

`A000045(n+6)+3*A000045(n+4)-(2*n²+8*n+17)`
-/

namespace A192974.P9677380856003770302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 6) + 3 * A000045 (n + 4) - (2 * n ^ 2 + 8 * n + 17 : ℤ)

end

end A192974.P9677380856003770302

namespace A192974

/-- `A000045(n+6)+3*A000045(n+4)-(2*n²+8*n+17)` -/
def P9677380856003770302.Spec : Prop :=
  ∀ n, P9677380856003770302.a n = A192974 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9677380856003770302.correct : P9677380856003770302.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P9677380856003770302.a, A192974.P15837824119155423725.a] [A000045, A000045.P11838749114346432762.a]

end A192974

/-! ## A192974.P14043511494614603710

`ogf((x+3x^3)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192974.P14043511494614603710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 3] [1, -4, 5, -1, -2, 1] n

end

end A192974.P14043511494614603710

namespace A192974

/-- `ogf((x+3x^3)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P14043511494614603710.Spec : Prop :=
  ∀ n, P14043511494614603710.a n = A192974 n

/-- Found by the tactic `generating_function`. -/
theorem P14043511494614603710.correct : P14043511494614603710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192974, Nat.add_sub_cancel, A192974.P14043511494614603710.a, A192974.P15837824119155423725.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192974

/-! ## A192974.P15837824119155423725

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=14, a(4)=37`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192974

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P15837824119155423725.Spec : Prop :=
  ∀ n, P15837824119155423725.a n = A192974 n

theorem P15837824119155423725.correct : P15837824119155423725.Spec := by
  intro n
  simp only [A192974]

end A192974

/-! ## A192974.P9208224310554629614

`A000045(n+7)+A000045(2*n+6)/A000045(n+3)-2*n*(n+4)-17`
-/

namespace A192974.P9208224310554629614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 7) : ℚ) + (A000045 (2 * n + 6) : ℚ) / (A000045 (n + 3) : ℚ) - (2 * n * (n + 4) : ℚ) - 17

end

end A192974.P9208224310554629614

namespace A192974

/-- `A000045(n+7)+A000045(2*n+6)/A000045(n+3)-2*n*(n+4)-17` -/
def P9208224310554629614.Spec : Prop :=
  ∀ n, P9208224310554629614.a n = (A192974 n : ℚ)

end A192974

/-! ## A192974.P16973285935559258756

`∑[∑[ogf((x+3x^3)/(1-2x+x^3))]]`
-/

namespace A192974.P16973285935559258756
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 3] [1, -2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192974.P16973285935559258756

namespace A192974

/-- `∑[∑[ogf((x+3x^3)/(1-2x+x^3))]]` -/
def P16973285935559258756.Spec : Prop :=
  ∀ n, P16973285935559258756.a n = A192974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16973285935559258756.correct : P16973285935559258756.Spec := by
  sequence_tactic Tactics.keepers_merged [A192974] [A192974.P16973285935559258756.f2, A192974.P16973285935559258756.f1, A192974.P16973285935559258756.a, A192974.P15837824119155423725.a] []

end A192974

/-! ## A192974.P3351169325201003422

`∑[∑[a(n-1)+a(n-2)+4]]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192974.P3351169325201003422
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192974.P3351169325201003422

namespace A192974

/-- `∑[∑[a(n-1)+a(n-2)+4]]` -/
def P3351169325201003422.Spec : Prop :=
  ∀ n, (P3351169325201003422.a n : ℤ) = A192974 n

end A192974

/-! ## A192974.P11569283135386849208

`∑[A192964(n+1)-2*n]`
-/

namespace A192974.P11569283135386849208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 (n + 1) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192974.P11569283135386849208

namespace A192974

/-- `∑[A192964(n+1)-2*n]` -/
def P11569283135386849208.Spec : Prop :=
  ∀ n, P11569283135386849208.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11569283135386849208.correct : P11569283135386849208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P11569283135386849208.f1, A192974.P11569283135386849208.a, A192974.P15837824119155423725.a] [A192964, A192964.P13304285455171180663.a]

end A192974

/-! ## A192974.P17606438995717618512

`A192389(n)+A163250(n)`
-/

namespace A192974.P17606438995717618512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192389 n + A163250 n

end

end A192974.P17606438995717618512

namespace A192974

/-- `A192389(n)+A163250(n)` -/
def P17606438995717618512.Spec : Prop :=
  ∀ n, P17606438995717618512.a n = A192974 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17606438995717618512.correct : P17606438995717618512.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P17606438995717618512.a, A192974.P15837824119155423725.a] [A163250, A163250.P709852108617925705.a, A192389, A192389.P359561817811140446.a, A000045, A000045.P11838749114346432762.a]

end A192974

/-! ## A192974.P2242137937773547244

`A192972(n)+A000071(n+1)`
-/

namespace A192974.P2242137937773547244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n + A000071 (n + 1)

end

end A192974.P2242137937773547244

namespace A192974

/-- `A192972(n)+A000071(n+1)` -/
def P2242137937773547244.Spec : Prop :=
  ∀ n, P2242137937773547244.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2242137937773547244.correct : P2242137937773547244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P2242137937773547244.a, A192974.P15837824119155423725.a] [A000071, A000071.P17543778731970887199.a, A192972, A192972.P1540591369796947621.a, A000045, A000045.P11838749114346432762.a]

end A192974

/-! ## A192974.P2402443666550586959

`A192976(n)+A019274(n+1)`
-/

namespace A192974.P2402443666550586959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192976 n + A019274 (n + 1)

end

end A192974.P2402443666550586959

namespace A192974

/-- `A192976(n)+A019274(n+1)` -/
def P2402443666550586959.Spec : Prop :=
  ∀ n, P2402443666550586959.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2402443666550586959.correct : P2402443666550586959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P2402443666550586959.a, A192974.P15837824119155423725.a] [A019274, A019274.P14139806031149399444.a, A192976, A192976.P11978037907667082293.a]

end A192974

/-! ## A192974.P12498644235135712367

`2*A192963(n)-A192953(n)`
-/

namespace A192974.P12498644235135712367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192963 n - A192953 n

end

end A192974.P12498644235135712367

namespace A192974

/-- `2*A192963(n)-A192953(n)` -/
def P12498644235135712367.Spec : Prop :=
  ∀ n, P12498644235135712367.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12498644235135712367.correct : P12498644235135712367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P12498644235135712367.a, A192974.P15837824119155423725.a] [A192953, A192953.P17417309066290700007.a, A192963, A192963.P4649034701834742543.a, A131300, A131300.P17416951020822195630.a]

end A192974

/-! ## A192974.P1565276152684044618

`∑[∑[A182415(n)]-A182415(n)]`
-/

namespace A192974.P1565276152684044618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192974.P1565276152684044618

namespace A192974

/-- `∑[∑[A182415(n)]-A182415(n)]` -/
def P1565276152684044618.Spec : Prop :=
  ∀ n, P1565276152684044618.a n = A192974 n

end A192974

/-! ## A192974.P5044860264928660211

`A192972(n)+∑[A212804(n)]-1`
-/

namespace A192974.P5044860264928660211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A192974.P5044860264928660211

namespace A192974

/-- `A192972(n)+∑[A212804(n)]-1` -/
def P5044860264928660211.Spec : Prop :=
  ∀ n, P5044860264928660211.a n = A192974 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5044860264928660211.correct : P5044860264928660211.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P5044860264928660211.f1, A192974.P5044860264928660211.a, A192974.P15837824119155423725.a] [A192972, A192972.P1540591369796947621.a, A212804, A212804.P11720252403142705008.a]

end A192974

/-! ## A192974.P8229869482818121717

`A192972(n)+A000045(n+1)-1`
-/

namespace A192974.P8229869482818121717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n + (A000045 (n + 1) - 1)

end

end A192974.P8229869482818121717

namespace A192974

/-- `A192972(n)+A000045(n+1)-1` -/
def P8229869482818121717.Spec : Prop :=
  ∀ n, P8229869482818121717.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8229869482818121717.correct : P8229869482818121717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P8229869482818121717.a, A192974.P15837824119155423725.a] [A000045, A000045.P11838749114346432762.a, A192972, A192972.P1540591369796947621.a]

end A192974

/-! ## A192974.P10407048325599575607

`A192976(n)+2*A000071(n+1)`
-/

namespace A192974.P10407048325599575607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192976 n + 2 * A000071 (n + 1)

end

end A192974.P10407048325599575607

namespace A192974

/-- `A192976(n)+2*A000071(n+1)` -/
def P10407048325599575607.Spec : Prop :=
  ∀ n, P10407048325599575607.a n = A192974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10407048325599575607.correct : P10407048325599575607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192974] [A192974.P10407048325599575607.a, A192974.P15837824119155423725.a] [A000071, A000071.P17543778731970887199.a, A192976, A192976.P11978037907667082293.a, A000045, A000045.P11838749114346432762.a]

end A192974

/-! ## A192974.P10898783936493850158

`A000071(n+2)+2*A163250(n)`
-/

namespace A192974.P10898783936493850158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + 2 * A163250 n

end

end A192974.P10898783936493850158

namespace A192974

/-- `A000071(n+2)+2*A163250(n)` -/
def P10898783936493850158.Spec : Prop :=
  ∀ n, P10898783936493850158.a n = A192974 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10898783936493850158.correct : P10898783936493850158.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P10898783936493850158.a, A192974.P15837824119155423725.a] [A000071, A000071.P17543778731970887199.a, A163250, A163250.P709852108617925705.a, A000045, A000045.P11838749114346432762.a]

end A192974

/-! ## A192974.P3942543715392224443

`A192972(n)+A019274(n+1)/2`
-/

namespace A192974.P3942543715392224443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192972 n : ℚ) + (A019274 (n + 1) : ℚ) / 2

end

end A192974.P3942543715392224443

namespace A192974

/-- `A192972(n)+A019274(n+1)/2` -/
def P3942543715392224443.Spec : Prop :=
  ∀ n, P3942543715392224443.a n = (A192974 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3942543715392224443.correct : P3942543715392224443.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P3942543715392224443.a, A192974.P15837824119155423725.a] [A019274, A019274.P14139806031149399444.a, A192972, A192972.P1540591369796947621.a]

end A192974

/-! ## A192974.P14572908169276401677

`A192755(n+1)-A000217(2*n+1)`
-/

namespace A192974.P14572908169276401677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192755 (n + 1) - A000217 (2 * n + 1)

end

end A192974.P14572908169276401677

namespace A192974

/-- `A192755(n+1)-A000217(2*n+1)` -/
def P14572908169276401677.Spec : Prop :=
  ∀ n, P14572908169276401677.a n = A192974 n

end A192974

/-! ## A192974.P2377451224093600915

`A192951(n)+A192972(n)-A192952(n)`
-/

namespace A192974.P2377451224093600915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192972 n - A192952 n)

end

end A192974.P2377451224093600915

namespace A192974

/-- `A192951(n)+A192972(n)-A192952(n)` -/
def P2377451224093600915.Spec : Prop :=
  ∀ n, P2377451224093600915.a n = A192974 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2377451224093600915.correct : P2377451224093600915.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192974] [A192974.P2377451224093600915.a, A192974.P15837824119155423725.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192972, A192972.P1540591369796947621.a, A000285, A000285.P4375140302630972773.a]

end A192974

/-!
# A192975: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192975, the canonical program `A192975.P2558519318076799681` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192975 has offset 0).

The definition of A192975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192975.P2997501956116509044

`ogf((1-2x+7x^2-2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192975.P2997501956116509044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 7, -2] [1, -3, 2, 1, -1] n

end

end A192975.P2997501956116509044

namespace A192975

/-- `ogf((1-2x+7x^2-2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P2997501956116509044.Spec : Prop :=
  ∀ n, P2997501956116509044.a n = A192975 n

/-- Found by the tactic `generating_function`. -/
theorem P2997501956116509044.correct : P2997501956116509044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192975, Nat.add_sub_cancel, A192975.P2997501956116509044.a, A192975.P2558519318076799681.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192975

/-! ## A192975.P8107013435977328980

`A000045(n+3)+3*A000032(n+2)-2*(2*n+5)`
-/

namespace A192975.P8107013435977328980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 3 * A000032 (n + 2) - (2 * (2 * n + 5) : ℤ)

end

end A192975.P8107013435977328980

namespace A192975

/-- `A000045(n+3)+3*A000032(n+2)-2*(2*n+5)` -/
def P8107013435977328980.Spec : Prop :=
  ∀ n, P8107013435977328980.a n = A192975 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8107013435977328980.correct : P8107013435977328980.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192975] [A192975.P8107013435977328980.a, A192975.P2558519318076799681.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192975

/-! ## A192975.P15217673091037185275

`4*A000045(n+3)+3*A000045(n+1)-2*(2*n+5)`
-/

namespace A192975.P15217673091037185275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 3) + 3 * A000045 (n + 1) - (2 * (2 * n + 5) : ℤ)

end

end A192975.P15217673091037185275

namespace A192975

/-- `4*A000045(n+3)+3*A000045(n+1)-2*(2*n+5)` -/
def P15217673091037185275.Spec : Prop :=
  ∀ n, P15217673091037185275.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15217673091037185275.correct : P15217673091037185275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P15217673091037185275.a, A192975.P2558519318076799681.a] [A000045, A000045.P11838749114346432762.a]

end A192975

/-! ## A192975.P2558519318076799681

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=8, a(3)=19`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192975

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P2558519318076799681.Spec : Prop :=
  ∀ n, P2558519318076799681.a n = A192975 n

theorem P2558519318076799681.correct : P2558519318076799681.Spec := by
  intro n
  simp only [A192975]

end A192975

/-! ## A192975.P5951467848223989919

`∑[a(n-1)+a(n-2)+4]` with `a(0)=1, a(1)=0, a(2)=7`
-/

namespace A192975.P5951467848223989919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 7] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192975.P5951467848223989919

namespace A192975

/-- `∑[a(n-1)+a(n-2)+4]` -/
def P5951467848223989919.Spec : Prop :=
  ∀ n, (P5951467848223989919.a n : ℤ) = A192975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5951467848223989919.correct : P5951467848223989919.Spec := by
  sequence_tactic Tactics.keepers_merged [A192975] [A192975.P5951467848223989919.f1, A192975.P5951467848223989919.a, A192975.P2558519318076799681.a] []

end A192975

/-! ## A192975.P15534025180286109826

`4*n-2+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A192975.P15534025180286109826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (4 * n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A192975.P15534025180286109826

namespace A192975

/-- `4*n-2+a(n-1)+a(n-2)` -/
def P15534025180286109826.Spec : Prop :=
  ∀ n, P15534025180286109826.a n = A192975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15534025180286109826.correct : P15534025180286109826.Spec := by
  sequence_tactic Tactics.keepers_merged [A192975] [A192975.P15534025180286109826.a, A192975.P2558519318076799681.a] []

end A192975

/-! ## A192975.P4942631145801508165

`4*n-(2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A192975.P4942631145801508165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (4 * n : ℤ) - (2 - a (n - 1) - a (n - 2))

end

end A192975.P4942631145801508165

namespace A192975

/-- `4*n-(2-a(n-1)-a(n-2))` -/
def P4942631145801508165.Spec : Prop :=
  ∀ n, P4942631145801508165.a n = A192975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4942631145801508165.correct : P4942631145801508165.Spec := by
  sequence_tactic Tactics.keepers_merged [A192975] [A192975.P4942631145801508165.a, A192975.P2558519318076799681.a] []

end A192975

/-! ## A192975.P16499029513338247190

`A192956(n)+A001891(n)`
-/

namespace A192975.P16499029513338247190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A001891 n

end

end A192975.P16499029513338247190

namespace A192975

/-- `A192956(n)+A001891(n)` -/
def P16499029513338247190.Spec : Prop :=
  ∀ n, P16499029513338247190.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16499029513338247190.correct : P16499029513338247190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P16499029513338247190.a, A192975.P2558519318076799681.a] [A001891, A001891.P1203612219658713837.a, A192956, A192956.P5250262210065637541.a]

end A192975

/-! ## A192975.P14120213199941992244

`A212804(n)+A192751(n)`
-/

namespace A192975.P14120213199941992244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A192751 n

end

end A192975.P14120213199941992244

namespace A192975

/-- `A212804(n)+A192751(n)` -/
def P14120213199941992244.Spec : Prop :=
  ∀ n, P14120213199941992244.a n = A192975 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14120213199941992244.correct : P14120213199941992244.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192975] [A192975.P14120213199941992244.a, A192975.P2558519318076799681.a] [A192751, A192751.P18364548189008274517.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A192975

/-! ## A192975.P11713854879217063562

`A192971(n)-A000045(n)`
-/

namespace A192975.P11713854879217063562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 n - A000045 n

end

end A192975.P11713854879217063562

namespace A192975

/-- `A192971(n)-A000045(n)` -/
def P11713854879217063562.Spec : Prop :=
  ∀ n, P11713854879217063562.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11713854879217063562.correct : P11713854879217063562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P11713854879217063562.a, A192975.P2558519318076799681.a] [A000045, A000045.P11838749114346432762.a, A192971, A192971.P18091524558000890712.a]

end A192975

/-! ## A192975.P5460444609478351939

`A192967(n)+A192747(n+1)`
-/

namespace A192975.P5460444609478351939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 n + A192747 (n + 1)

end

end A192975.P5460444609478351939

namespace A192975

/-- `A192967(n)+A192747(n+1)` -/
def P5460444609478351939.Spec : Prop :=
  ∀ n, P5460444609478351939.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5460444609478351939.correct : P5460444609478351939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P5460444609478351939.a, A192975.P2558519318076799681.a] [A192747, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a, A192967, A192967.P321848668491388483.a]

end A192975

/-! ## A192975.P14976318874738609058

`A023652(n+1)-A168674(n)`
-/

namespace A192975.P14976318874738609058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023652 (n + 1) - A168674 n

end

end A192975.P14976318874738609058

namespace A192975

/-- `A023652(n+1)-A168674(n)` -/
def P14976318874738609058.Spec : Prop :=
  ∀ n, P14976318874738609058.a n = A192975 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14976318874738609058.correct : P14976318874738609058.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192975] [A192975.P14976318874738609058.a, A192975.P2558519318076799681.a] [A023652, A023652.P9846762925165203096.a, A168674, A168674.P4972307837167662134.a, A000045, A000045.P11838749114346432762.a, A001610, A001610.P768124038299274592.a]

end A192975

/-! ## A192975.P11112575538227496202

`A192753(n)+2-A001611(n)`
-/

namespace A192975.P11112575538227496202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n + (2 - A001611 n)

end

end A192975.P11112575538227496202

namespace A192975

/-- `A192753(n)+2-A001611(n)` -/
def P11112575538227496202.Spec : Prop :=
  ∀ n, P11112575538227496202.a n = A192975 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11112575538227496202.correct : P11112575538227496202.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192975] [A192975.P11112575538227496202.a, A192975.P2558519318076799681.a] [A001611, A001611.P16593652898942925329.a, A192753, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a, A000045, A000045.P11838749114346432762.a]

end A192975

/-! ## A192975.P1972139298402012237

`A152163(n)+2*A001891(n)`
-/

namespace A192975.P1972139298402012237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + 2 * A001891 n

end

end A192975.P1972139298402012237

namespace A192975

/-- `A152163(n)+2*A001891(n)` -/
def P1972139298402012237.Spec : Prop :=
  ∀ n, P1972139298402012237.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1972139298402012237.correct : P1972139298402012237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P1972139298402012237.a, A192975.P2558519318076799681.a] [A001891, A001891.P1203612219658713837.a, A152163, A152163.P15912959983015136417.a]

end A192975

/-! ## A192975.P15678971653547111465

`2*A192956(n)-A152163(n)`
-/

namespace A192975.P15678971653547111465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192956 n - A152163 n

end

end A192975.P15678971653547111465

namespace A192975

/-- `2*A192956(n)-A152163(n)` -/
def P15678971653547111465.Spec : Prop :=
  ∀ n, P15678971653547111465.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15678971653547111465.correct : P15678971653547111465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P15678971653547111465.a, A192975.P2558519318076799681.a] [A152163, A152163.P15912959983015136417.a, A192956, A192956.P5250262210065637541.a]

end A192975

/-! ## A192975.P14631222780606334089

`A192951(n)+A192958(n)+n`
-/

namespace A192975.P14631222780606334089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192958 n + (n : ℤ))

end

end A192975.P14631222780606334089

namespace A192975

/-- `A192951(n)+A192958(n)+n` -/
def P14631222780606334089.Spec : Prop :=
  ∀ n, P14631222780606334089.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14631222780606334089.correct : P14631222780606334089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P14631222780606334089.a, A192975.P2558519318076799681.a] [A192951, A192951.P17679009694418664798.a, A192958, A192958.P1520078472035309085.a, A000285, A000285.P4375140302630972773.a]

end A192975

/-! ## A192975.P6087184174252470197

`Δ[A163250(n)]+Δ[A192957(n)]`
-/

namespace A192975.P6087184174252470197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A192975.P6087184174252470197

namespace A192975

/-- `Δ[A163250(n)]+Δ[A192957(n)]` -/
def P6087184174252470197.Spec : Prop :=
  ∀ n, P6087184174252470197.a n = A192975 n

end A192975

/-! ## A192975.P12762488043456967086

`∑[A182415(n)]-2*A000045(n)`
-/

namespace A192975.P12762488043456967086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A000045 n

end

end A192975.P12762488043456967086

namespace A192975

/-- `∑[A182415(n)]-2*A000045(n)` -/
def P12762488043456967086.Spec : Prop :=
  ∀ n, P12762488043456967086.a n = A192975 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12762488043456967086.correct : P12762488043456967086.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192975] [A192975.P12762488043456967086.f1, A192975.P12762488043456967086.a, A192975.P2558519318076799681.a] [A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192975

/-! ## A192975.P6309755702509646161

`A192973(n+1)-2*A000045(n)`
-/

namespace A192975.P6309755702509646161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192973 (n + 1) - 2 * A000045 n

end

end A192975.P6309755702509646161

namespace A192975

/-- `A192973(n+1)-2*A000045(n)` -/
def P6309755702509646161.Spec : Prop :=
  ∀ n, P6309755702509646161.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6309755702509646161.correct : P6309755702509646161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P6309755702509646161.a, A192975.P2558519318076799681.a] [A000045, A000045.P11838749114346432762.a, A192973, A192973.P13368377829101834098.a]

end A192975

/-! ## A192975.P4446101870386331162

`2*A192953(n+1)-A000032(n+1)`
-/

namespace A192975.P4446101870386331162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192953 (n + 1) - A000032 (n + 1)

end

end A192975.P4446101870386331162

namespace A192975

/-- `2*A192953(n+1)-A000032(n+1)` -/
def P4446101870386331162.Spec : Prop :=
  ∀ n, P4446101870386331162.a n = A192975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4446101870386331162.correct : P4446101870386331162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192975] [A192975.P4446101870386331162.a, A192975.P2558519318076799681.a] [A000032, A000032.P8352177345629330861.a, A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192975

/-!
# A192976: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192976, the canonical program `A192976.P11978037907667082293` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192976 has offset 0).

The definition of A192976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192976.P10841440497183933891

`A000045(n+4)+3*A000032(n+3)-(2*n²+8*n+15)`
-/

namespace A192976.P10841440497183933891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 3 * A000032 (n + 3) - (2 * n ^ 2 + 8 * n + 15 : ℤ)

end

end A192976.P10841440497183933891

namespace A192976

/-- `A000045(n+4)+3*A000032(n+3)-(2*n²+8*n+15)` -/
def P10841440497183933891.Spec : Prop :=
  ∀ n, P10841440497183933891.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10841440497183933891.correct : P10841440497183933891.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P10841440497183933891.a, A192976.P11978037907667082293.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192976

/-! ## A192976.P11168846479686292969

`4*A000045(n+4)+3*A000045(n+2)-(2*n²+8*n+15)`
-/

namespace A192976.P11168846479686292969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 4) + 3 * A000045 (n + 2) - (2 * n ^ 2 + 8 * n + 15 : ℤ)

end

end A192976.P11168846479686292969

namespace A192976

/-- `4*A000045(n+4)+3*A000045(n+2)-(2*n²+8*n+15)` -/
def P11168846479686292969.Spec : Prop :=
  ∀ n, P11168846479686292969.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11168846479686292969.correct : P11168846479686292969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P11168846479686292969.a, A192976.P11978037907667082293.a] [A000045, A000045.P11838749114346432762.a]

end A192976

/-! ## A192976.P1776880664266999278

`ogf((x-2x^2+7x^3-2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192976.P1776880664266999278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 7, -2] [1, -4, 5, -1, -2, 1] n

end

end A192976.P1776880664266999278

namespace A192976

/-- `ogf((x-2x^2+7x^3-2x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P1776880664266999278.Spec : Prop :=
  ∀ n, P1776880664266999278.a n = A192976 n

/-- Found by the tactic `generating_function`. -/
theorem P1776880664266999278.correct : P1776880664266999278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192976, Nat.add_sub_cancel, A192976.P1776880664266999278.a, A192976.P11978037907667082293.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192976

/-! ## A192976.P11978037907667082293

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=10, a(4)=29`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192976

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P11978037907667082293.Spec : Prop :=
  ∀ n, P11978037907667082293.a n = A192976 n

theorem P11978037907667082293.correct : P11978037907667082293.Spec := by
  intro n
  simp only [A192976]

end A192976

/-! ## A192976.P12716354191658410328

`A192957(n)+A163250(n)`
-/

namespace A192976.P12716354191658410328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n + A163250 n

end

end A192976.P12716354191658410328

namespace A192976

/-- `A192957(n)+A163250(n)` -/
def P12716354191658410328.Spec : Prop :=
  ∀ n, P12716354191658410328.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12716354191658410328.correct : P12716354191658410328.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P12716354191658410328.a, A192976.P11978037907667082293.a] [A163250, A163250.P709852108617925705.a, A192957, A192957.P14047798998843541460.a, A000045, A000045.P11838749114346432762.a]

end A192976

/-! ## A192976.P14135516950085565352

`A192972(n)-A000071(n+1)`
-/

namespace A192976.P14135516950085565352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n - A000071 (n + 1)

end

end A192976.P14135516950085565352

namespace A192976

/-- `A192972(n)-A000071(n+1)` -/
def P14135516950085565352.Spec : Prop :=
  ∀ n, P14135516950085565352.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14135516950085565352.correct : P14135516950085565352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P14135516950085565352.a, A192976.P11978037907667082293.a] [A000071, A000071.P17543778731970887199.a, A192972, A192972.P1540591369796947621.a, A000045, A000045.P11838749114346432762.a]

end A192976

/-! ## A192976.P1943720028386213381

`A192974(n)-A019274(n+1)`
-/

namespace A192976.P1943720028386213381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192974 n - A019274 (n + 1)

end

end A192976.P1943720028386213381

namespace A192976

/-- `A192974(n)-A019274(n+1)` -/
def P1943720028386213381.Spec : Prop :=
  ∀ n, P1943720028386213381.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1943720028386213381.correct : P1943720028386213381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P1943720028386213381.a, A192976.P11978037907667082293.a] [A019274, A019274.P14139806031149399444.a, A192974, A192974.P15837824119155423725.a]

end A192976

/-! ## A192976.P10628153518927992657

`A192955(n)+A192980(n)-n`
-/

namespace A192976.P10628153518927992657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 n + (A192980 n - (n : ℤ))

end

end A192976.P10628153518927992657

namespace A192976

/-- `A192955(n)+A192980(n)-n` -/
def P10628153518927992657.Spec : Prop :=
  ∀ n, P10628153518927992657.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10628153518927992657.correct : P10628153518927992657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P10628153518927992657.a, A192976.P11978037907667082293.a] [A192955, A192955.P1552245814087774324.a, A192980, A192980.P13154398871940206972.a]

end A192976

/-! ## A192976.P2833339666472743735

`A192963(n)+A192982(n)-n`
-/

namespace A192976.P2833339666472743735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192963 n + (A192982 n - (n : ℤ))

end

end A192976.P2833339666472743735

namespace A192976

/-- `A192963(n)+A192982(n)-n` -/
def P2833339666472743735.Spec : Prop :=
  ∀ n, P2833339666472743735.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2833339666472743735.correct : P2833339666472743735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P2833339666472743735.a, A192976.P11978037907667082293.a] [A192963, A192963.P4649034701834742543.a, A192982, A192982.P12608139304124315547.a]

end A192976

/-! ## A192976.P1011371927856461851

`A192972(n)+1-∑[A212804(n)]`
-/

namespace A192976.P1011371927856461851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192976.P1011371927856461851

namespace A192976

/-- `A192972(n)+1-∑[A212804(n)]` -/
def P1011371927856461851.Spec : Prop :=
  ∀ n, P1011371927856461851.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1011371927856461851.correct : P1011371927856461851.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P1011371927856461851.f1, A192976.P1011371927856461851.a, A192976.P11978037907667082293.a] [A192972, A192972.P1540591369796947621.a, A212804, A212804.P11720252403142705008.a]

end A192976

/-! ## A192976.P11718412354877268499

`A192951(n)+A192963(n)-n²`
-/

namespace A192976.P11718412354877268499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192963 n - (n ^ 2 : ℤ))

end

end A192976.P11718412354877268499

namespace A192976

/-- `A192951(n)+A192963(n)-n²` -/
def P11718412354877268499.Spec : Prop :=
  ∀ n, P11718412354877268499.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11718412354877268499.correct : P11718412354877268499.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P11718412354877268499.a, A192976.P11978037907667082293.a] [A192951, A192951.P17679009694418664798.a, A192963, A192963.P4649034701834742543.a, A000285, A000285.P4375140302630972773.a]

end A192976

/-! ## A192976.P10969769951130023121

`A192972(n)-(A000045(n+1)-1)`
-/

namespace A192976.P10969769951130023121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n - (A000045 (n + 1) - 1)

end

end A192976.P10969769951130023121

namespace A192976

/-- `A192972(n)-(A000045(n+1)-1)` -/
def P10969769951130023121.Spec : Prop :=
  ∀ n, P10969769951130023121.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10969769951130023121.correct : P10969769951130023121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P10969769951130023121.a, A192976.P11978037907667082293.a] [A000045, A000045.P11838749114346432762.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-! ## A192976.P7483769367109178514

`A192974(n)-2*A000071(n+1)`
-/

namespace A192976.P7483769367109178514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192974 n - 2 * A000071 (n + 1)

end

end A192976.P7483769367109178514

namespace A192976

/-- `A192974(n)-2*A000071(n+1)` -/
def P7483769367109178514.Spec : Prop :=
  ∀ n, P7483769367109178514.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7483769367109178514.correct : P7483769367109178514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P7483769367109178514.a, A192976.P11978037907667082293.a] [A000071, A000071.P17543778731970887199.a, A192974, A192974.P15837824119155423725.a, A000045, A000045.P11838749114346432762.a]

end A192976

/-! ## A192976.P5022387154389936888

`A192972(n)-A019274(n+1)/2`
-/

namespace A192976.P5022387154389936888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192972 n : ℚ) - (A019274 (n + 1) : ℚ) / 2

end

end A192976.P5022387154389936888

namespace A192976

/-- `A192972(n)-A019274(n+1)/2` -/
def P5022387154389936888.Spec : Prop :=
  ∀ n, P5022387154389936888.a n = (A192976 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5022387154389936888.correct : P5022387154389936888.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P5022387154389936888.a, A192976.P11978037907667082293.a] [A019274, A019274.P14139806031149399444.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-! ## A192976.P6039135528540480817

`A192952(n)+A192972(n)-A192951(n)`
-/

namespace A192976.P6039135528540480817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 n + (A192972 n - A192951 n)

end

end A192976.P6039135528540480817

namespace A192976

/-- `A192952(n)+A192972(n)-A192951(n)` -/
def P6039135528540480817.Spec : Prop :=
  ∀ n, P6039135528540480817.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6039135528540480817.correct : P6039135528540480817.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P6039135528540480817.a, A192976.P11978037907667082293.a] [A192951, A192951.P17679009694418664798.a, A192952, A192952.P9322582250482871052.a, A192972, A192972.P1540591369796947621.a, A000285, A000285.P4375140302630972773.a]

end A192976

/-! ## A192976.P16526921934598199296

`A192964(n)+A192972(n)-A192956(n)`
-/

namespace A192976.P16526921934598199296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + (A192972 n - A192956 n)

end

end A192976.P16526921934598199296

namespace A192976

/-- `A192964(n)+A192972(n)-A192956(n)` -/
def P16526921934598199296.Spec : Prop :=
  ∀ n, P16526921934598199296.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16526921934598199296.correct : P16526921934598199296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P16526921934598199296.a, A192976.P11978037907667082293.a] [A192956, A192956.P5250262210065637541.a, A192964, A192964.P13304285455171180663.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-! ## A192976.P12400959515562371475

`A192972(n)+A192972(n)-A192974(n)`
-/

namespace A192976.P12400959515562371475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n + (A192972 n - A192974 n)

end

end A192976.P12400959515562371475

namespace A192976

/-- `A192972(n)+A192972(n)-A192974(n)` -/
def P12400959515562371475.Spec : Prop :=
  ∀ n, P12400959515562371475.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12400959515562371475.correct : P12400959515562371475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P12400959515562371475.a, A192976.P11978037907667082293.a] [A192972, A192972.P1540591369796947621.a, A192974, A192974.P15837824119155423725.a]

end A192976

/-! ## A192976.P18049331629274728024

`A020695(n)+A192972(n)-∑[A000032(n)]`
-/

namespace A192976.P18049331629274728024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n + (A192972 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192976.P18049331629274728024

namespace A192976

/-- `A020695(n)+A192972(n)-∑[A000032(n)]` -/
def P18049331629274728024.Spec : Prop :=
  ∀ n, P18049331629274728024.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18049331629274728024.correct : P18049331629274728024.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P18049331629274728024.f1, A192976.P18049331629274728024.a, A192976.P11978037907667082293.a] [A000032, A000032.P8352177345629330861.a, A020695, A020695.P5292720263086745780.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-! ## A192976.P4082964964050435549

`A192972(n)-(∑[A000045(n)]-A000045(n))`
-/

namespace A192976.P4082964964050435549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n - (∑ j ∈ Finset.range (n + 1), f1 j - A000045 n)

end

end A192976.P4082964964050435549

namespace A192976

/-- `A192972(n)-(∑[A000045(n)]-A000045(n))` -/
def P4082964964050435549.Spec : Prop :=
  ∀ n, P4082964964050435549.a n = A192976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4082964964050435549.correct : P4082964964050435549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192976] [A192976.P4082964964050435549.f1, A192976.P4082964964050435549.a, A192976.P11978037907667082293.a] [A000045, A000045.P11838749114346432762.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-! ## A192976.P2884032124998992576

`A192972(n)-(∑[A000211(n)-2]-A020695(n))`
-/

namespace A192976.P2884032124998992576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192972 n - (∑ j ∈ Finset.range (n + 1), f1 j - A020695 n)

end

end A192976.P2884032124998992576

namespace A192976

/-- `A192972(n)-(∑[A000211(n)-2]-A020695(n))` -/
def P2884032124998992576.Spec : Prop :=
  ∀ n, P2884032124998992576.a n = A192976 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2884032124998992576.correct : P2884032124998992576.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192976] [A192976.P2884032124998992576.f1, A192976.P2884032124998992576.a, A192976.P11978037907667082293.a] [A000211, A000211.P1894842817277107205.a, A020695, A020695.P5292720263086745780.a, A192972, A192972.P1540591369796947621.a]

end A192976

/-!
# A192977: Number of times 9*n occurs in A068395.

The programs for A192977, there is no canonical definition to state claims against.
-/

/-! ## A192977.P2756211913170761893

`A269166(A286782(n+3))+A080133(n+1)`
-/

namespace A192977.P2756211913170761893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269166 (A286782 (n + 3)).toNat + A080133 (n + 1)

end

end A192977.P2756211913170761893

/-!
# A192978: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192978, the canonical program `A192978.P14549414284370388916` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192978 has offset 0).

The definition of A192978 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192978.P12902108638309475136

`A000032(n+5)-n*(n+5)-11`
-/

namespace A192978.P12902108638309475136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 5) - (n * (n + 5) : ℤ) - 11

end

end A192978.P12902108638309475136

namespace A192978

/-- `A000032(n+5)-n*(n+5)-11` -/
def P12902108638309475136.Spec : Prop :=
  ∀ n, P12902108638309475136.a n = A192978 n

end A192978

/-! ## A192978.P15887463007678961193

`A000045(n+6)+A000045(n+4)-(n²+5*n+11)`
-/

namespace A192978.P15887463007678961193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 6) + A000045 (n + 4) - (n ^ 2 + 5 * n + 11 : ℤ)

end

end A192978.P15887463007678961193

namespace A192978

/-- `A000045(n+6)+A000045(n+4)-(n²+5*n+11)` -/
def P15887463007678961193.Spec : Prop :=
  ∀ n, P15887463007678961193.a n = A192978 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15887463007678961193.correct : P15887463007678961193.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192978] [A192978.P15887463007678961193.a, A192978.P14549414284370388916.a] [A000045, A000045.P11838749114346432762.a]

end A192978

/-! ## A192978.P10926063271995785682

`ogf((x+x^3)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192978.P10926063271995785682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -4, 5, -1, -2, 1] n

end

end A192978.P10926063271995785682

namespace A192978

/-- `ogf((x+x^3)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P10926063271995785682.Spec : Prop :=
  ∀ n, P10926063271995785682.a n = A192978 n

/-- Found by the tactic `generating_function`. -/
theorem P10926063271995785682.correct : P10926063271995785682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192978, Nat.add_sub_cancel, A192978.P10926063271995785682.a, A192978.P14549414284370388916.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192978

/-! ## A192978.P14549414284370388916

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=12, a(4)=29`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192978

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P14549414284370388916.Spec : Prop :=
  ∀ n, P14549414284370388916.a n = A192978 n

theorem P14549414284370388916.correct : P14549414284370388916.Spec := by
  intro n
  simp only [A192978]

end A192978

/-! ## A192978.P16721227356215083672

`∑[∑[ogf((x+x^3)/(1-2x+x^3))]]`
-/

namespace A192978.P16721227356215083672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P16721227356215083672

namespace A192978

/-- `∑[∑[ogf((x+x^3)/(1-2x+x^3))]]` -/
def P16721227356215083672.Spec : Prop :=
  ∀ n, P16721227356215083672.a n = A192978 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16721227356215083672.correct : P16721227356215083672.Spec := by
  sequence_tactic Tactics.keepers_merged [A192978] [A192978.P16721227356215083672.f2, A192978.P16721227356215083672.f1, A192978.P16721227356215083672.a, A192978.P14549414284370388916.a] []

end A192978

/-! ## A192978.P16051868602112371646

`∑[∑[a(n-1)+a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A192978.P16051868602112371646
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P16051868602112371646

namespace A192978

/-- `∑[∑[a(n-1)+a(n-2)+2]]` -/
def P16051868602112371646.Spec : Prop :=
  ∀ n, (P16051868602112371646.a n : ℤ) = A192978 n

end A192978

/-! ## A192978.P6559972808158158915

`(1-n)²+a(n-1)+a(n-2)+n` with `a(0)=0, a(1)=1`
-/

namespace A192978.P6559972808158158915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)) + (n : ℤ)

end

end A192978.P6559972808158158915

namespace A192978

/-- `(1-n)²+a(n-1)+a(n-2)+n` -/
def P6559972808158158915.Spec : Prop :=
  ∀ n, P6559972808158158915.a n = A192978 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6559972808158158915.correct : P6559972808158158915.Spec := by
  sequence_tactic Tactics.keepers_merged [A192978] [A192978.P6559972808158158915.a, A192978.P14549414284370388916.a] []

end A192978

/-! ## A192978.P16569753214168765367

`a(n-1)+a(n-2)+n*(n-1)+1` with `a(0)=0, a(1)=1`
-/

namespace A192978.P16569753214168765367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (n : ℤ) * ((n : ℤ) - 1)) + 1

end

end A192978.P16569753214168765367

namespace A192978

/-- `a(n-1)+a(n-2)+n*(n-1)+1` -/
def P16569753214168765367.Spec : Prop :=
  ∀ n, P16569753214168765367.a n = A192978 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16569753214168765367.correct : P16569753214168765367.Spec := by
  sequence_tactic Tactics.keepers_merged [A192978] [A192978.P16569753214168765367.a, A192978.P14549414284370388916.a] []

end A192978

/-! ## A192978.P16732312167019105741

`∑[∑[A001610(n)]-n]`
-/

namespace A192978.P16732312167019105741
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P16732312167019105741

namespace A192978

/-- `∑[∑[A001610(n)]-n]` -/
def P16732312167019105741.Spec : Prop :=
  ∀ n, P16732312167019105741.a n = A192978 n

end A192978

/-! ## A192978.P11050995472785622982

`∑[∑[record[A000032(n)-2]]]`
-/

namespace A192978.P11050995472785622982
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P11050995472785622982

namespace A192978

/-- `∑[∑[record[A000032(n)-2]]]` -/
def P11050995472785622982.Spec : Prop :=
  ∀ n, P11050995472785622982.a n = A192978 n

end A192978

/-! ## A192978.P7722490962736717699

`∑[∑[A324015(n+1)-1]]`
-/

namespace A192978.P7722490962736717699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324015 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P7722490962736717699

namespace A192978

/-- `∑[∑[A324015(n+1)-1]]` -/
def P7722490962736717699.Spec : Prop :=
  ∀ n, P7722490962736717699.a n = A192978 n

end A192978

/-! ## A192978.P13332292955938577752

`∑[∑[A169985(n+1)-2]]`
-/

namespace A192978.P13332292955938577752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P13332292955938577752

namespace A192978

/-- `∑[∑[A169985(n+1)-2]]` -/
def P13332292955938577752.Spec : Prop :=
  ∀ n, P13332292955938577752.a n = A192978 n

end A192978

/-! ## A192978.P11323993019246583107

`A023537(n+1)-(n+1)²`
-/

namespace A192978.P11323993019246583107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A192978.P11323993019246583107

namespace A192978

/-- `A023537(n+1)-(n+1)²` -/
def P11323993019246583107.Spec : Prop :=
  ∀ n, P11323993019246583107.a n = A192978 n

end A192978

/-! ## A192978.P7570394432649484167

`∑[A066982(n+2)-(n+1)]`
-/

namespace A192978.P7570394432649484167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066982 (n + 2) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P7570394432649484167

namespace A192978

/-- `∑[A066982(n+2)-(n+1)]` -/
def P7570394432649484167.Spec : Prop :=
  ∀ n, P7570394432649484167.a n = A192978 n

end A192978

/-! ## A192978.P14332707933551992109

`∑[A206417(n+1)-2*n]`
-/

namespace A192978.P14332707933551992109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 1) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P14332707933551992109

namespace A192978

/-- `∑[A206417(n+1)-2*n]` -/
def P14332707933551992109.Spec : Prop :=
  ∀ n, P14332707933551992109.a n = A192978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14332707933551992109.correct : P14332707933551992109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192978] [A192978.P14332707933551992109.f1, A192978.P14332707933551992109.a, A192978.P14549414284370388916.a] [A206417, A206417.P2195007074502506346.a]

end A192978

/-! ## A192978.P5705270499660102728

`∑[∑[A000032(n+1)-2]+1]`
-/

namespace A192978.P5705270499660102728
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P5705270499660102728

namespace A192978

/-- `∑[∑[A000032(n+1)-2]+1]` -/
def P5705270499660102728.Spec : Prop :=
  ∀ n, P5705270499660102728.a n = A192978 n

end A192978

/-! ## A192978.P8799441138590827330

`∑[A027961(n+1)]-(n+1)²`
-/

namespace A192978.P8799441138590827330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A192978.P8799441138590827330

namespace A192978

/-- `∑[A027961(n+1)]-(n+1)²` -/
def P8799441138590827330.Spec : Prop :=
  ∀ n, P8799441138590827330.a n = A192978 n

end A192978

/-! ## A192978.P9941944599526504800

`∑[∑[A339572(2*n+1)]-n]`
-/

namespace A192978.P9941944599526504800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339572 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P9941944599526504800

namespace A192978

/-- `∑[∑[A339572(2*n+1)]-n]` -/
def P9941944599526504800.Spec : Prop :=
  ∀ n, P9941944599526504800.a n = A192978 n

end A192978

/-! ## A192978.P17310856133178478453

`∑[∑[A000204(n+1)]-Δ[n²]]`
-/

namespace A192978.P17310856133178478453
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192978.P17310856133178478453

namespace A192978

/-- `∑[∑[A000204(n+1)]-Δ[n²]]` -/
def P17310856133178478453.Spec : Prop :=
  ∀ n, P17310856133178478453.a n = A192978 n

end A192978

/-! ## A192978.P17855601378812902999

`A163250(n)+A001924(n)`
-/

namespace A192978.P17855601378812902999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n + A001924 n

end

end A192978.P17855601378812902999

namespace A192978

/-- `A163250(n)+A001924(n)` -/
def P17855601378812902999.Spec : Prop :=
  ∀ n, P17855601378812902999.a n = A192978 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17855601378812902999.correct : P17855601378812902999.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192978] [A192978.P17855601378812902999.a, A192978.P14549414284370388916.a] [A001924, A001924.P6748893244149044388.a, A163250, A163250.P709852108617925705.a, A000045, A000045.P11838749114346432762.a]

end A192978

/-!
# A192979: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192979, the canonical program `A192979.P5333389634435802646` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192979 has offset 0).

The definition of A192979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192979.P2343719215393617401

`ogf((1-2x+3x^2)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192979.P2343719215393617401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -3, 2, 1, -1] n

end

end A192979.P2343719215393617401

namespace A192979

/-- `ogf((1-2x+3x^2)/(1-3x+2x^2+x^3-x^4))` -/
def P2343719215393617401.Spec : Prop :=
  ∀ n, P2343719215393617401.a n = A192979 n

/-- Found by the tactic `generating_function`. -/
theorem P2343719215393617401.correct : P2343719215393617401.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192979, Nat.add_sub_cancel, A192979.P2343719215393617401.a, A192979.P5333389634435802646.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192979

/-! ## A192979.P6142810346755059335

`A000045(n+3)+A000032(n+2)-2*(n+2)`
-/

namespace A192979.P6142810346755059335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + A000032 (n + 2) - (2 * (n + 2) : ℤ)

end

end A192979.P6142810346755059335

namespace A192979

/-- `A000045(n+3)+A000032(n+2)-2*(n+2)` -/
def P6142810346755059335.Spec : Prop :=
  ∀ n, P6142810346755059335.a n = A192979 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6142810346755059335.correct : P6142810346755059335.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192979] [A192979.P6142810346755059335.a, A192979.P5333389634435802646.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192979

/-! ## A192979.P18347389929588899501

`2*A000045(n+3)+A000045(n+1)-2*(n+2)`
-/

namespace A192979.P18347389929588899501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 3) + A000045 (n + 1) - (2 * (n + 2) : ℤ)

end

end A192979.P18347389929588899501

namespace A192979

/-- `2*A000045(n+3)+A000045(n+1)-2*(n+2)` -/
def P18347389929588899501.Spec : Prop :=
  ∀ n, P18347389929588899501.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18347389929588899501.correct : P18347389929588899501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P18347389929588899501.a, A192979.P5333389634435802646.a] [A000045, A000045.P11838749114346432762.a]

end A192979

/-! ## A192979.P5333389634435802646

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192979

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P5333389634435802646.Spec : Prop :=
  ∀ n, P5333389634435802646.a n = A192979 n

theorem P5333389634435802646.correct : P5333389634435802646.Spec := by
  intro n
  simp only [A192979]

end A192979

/-! ## A192979.P2270004445685111923

`∑[ogf((1-2x+3x^2)/(1-2x+x^3))]`
-/

namespace A192979.P2270004445685111923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P2270004445685111923

namespace A192979

/-- `∑[ogf((1-2x+3x^2)/(1-2x+x^3))]` -/
def P2270004445685111923.Spec : Prop :=
  ∀ n, P2270004445685111923.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2270004445685111923.correct : P2270004445685111923.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P2270004445685111923.f1, A192979.P2270004445685111923.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P16091599199910820342

`∑[a(n-1)+a(n-2)+2]` with `a(0)=1, a(1)=0`
-/

namespace A192979.P16091599199910820342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P16091599199910820342

namespace A192979

/-- `∑[a(n-1)+a(n-2)+2]` -/
def P16091599199910820342.Spec : Prop :=
  ∀ n, (P16091599199910820342.a n : ℤ) = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16091599199910820342.correct : P16091599199910820342.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P16091599199910820342.f1, A192979.P16091599199910820342.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P12783896346136391451

`∑[2*a(n-1)-a(n-3)]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A192979.P12783896346136391451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P12783896346136391451

namespace A192979

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P12783896346136391451.Spec : Prop :=
  ∀ n, P12783896346136391451.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12783896346136391451.correct : P12783896346136391451.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P12783896346136391451.f1, A192979.P12783896346136391451.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P1609517931922145559

`2*(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A192979.P1609517931922145559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * ((n : ℤ) - 1) + (a (n - 1) + a (n - 2))

end

end A192979.P1609517931922145559

namespace A192979

/-- `2*(n-1)+a(n-1)+a(n-2)` -/
def P1609517931922145559.Spec : Prop :=
  ∀ n, P1609517931922145559.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1609517931922145559.correct : P1609517931922145559.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P1609517931922145559.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P13434499259884142009

`a(n-1)-(2*(1-n)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A192979.P13434499259884142009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (2 * (1 - (n : ℤ)) - a (n - 2))

end

end A192979.P13434499259884142009

namespace A192979

/-- `a(n-1)-(2*(1-n)-a(n-2))` -/
def P13434499259884142009.Spec : Prop :=
  ∀ n, P13434499259884142009.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13434499259884142009.correct : P13434499259884142009.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P13434499259884142009.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P1186609592356436632

`a(n-1)-2+a(n-2)+n+n` with `a(0)=1, a(1)=1`
-/

namespace A192979.P1186609592356436632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 2 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A192979.P1186609592356436632

namespace A192979

/-- `a(n-1)-2+a(n-2)+n+n` -/
def P1186609592356436632.Spec : Prop :=
  ∀ n, P1186609592356436632.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1186609592356436632.correct : P1186609592356436632.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P1186609592356436632.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P8783448335116988993

`a(n-1)-(2-a(n-2)-n-n)` with `a(0)=1, a(1)=1`
-/

namespace A192979.P8783448335116988993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (2 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A192979.P8783448335116988993

namespace A192979

/-- `a(n-1)-(2-a(n-2)-n-n)` -/
def P8783448335116988993.Spec : Prop :=
  ∀ n, P8783448335116988993.a n = A192979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8783448335116988993.correct : P8783448335116988993.Spec := by
  sequence_tactic Tactics.keepers_merged [A192979] [A192979.P8783448335116988993.a, A192979.P5333389634435802646.a] []

end A192979

/-! ## A192979.P10473681821071467887

`A192969(n)-n`
-/

namespace A192979.P10473681821071467887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - (n : ℤ)

end

end A192979.P10473681821071467887

namespace A192979

/-- `A192969(n)-n` -/
def P10473681821071467887.Spec : Prop :=
  ∀ n, P10473681821071467887.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10473681821071467887.correct : P10473681821071467887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P10473681821071467887.a, A192979.P5333389634435802646.a] [A192969, A192969.P7873228549813334430.a]

end A192979

/-! ## A192979.P9881782155953789217

`∑[A013655(n)-2]`
-/

namespace A192979.P9881782155953789217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P9881782155953789217

namespace A192979

/-- `∑[A013655(n)-2]` -/
def P9881782155953789217.Spec : Prop :=
  ∀ n, P9881782155953789217.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9881782155953789217.correct : P9881782155953789217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P9881782155953789217.f1, A192979.P9881782155953789217.a, A192979.P5333389634435802646.a] [A013655, A013655.P8111097168935384148.a]

end A192979

/-! ## A192979.P15213252586639172196

`A192761(n)+1-n`
-/

namespace A192979.P15213252586639172196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + (1 - (n : ℤ))

end

end A192979.P15213252586639172196

namespace A192979

/-- `A192761(n)+1-n` -/
def P15213252586639172196.Spec : Prop :=
  ∀ n, P15213252586639172196.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15213252586639172196.correct : P15213252586639172196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P15213252586639172196.a, A192979.P5333389634435802646.a] [A192761, A192761.P3688288370924065045.a]

end A192979

/-! ## A192979.P800045981783856717

`∑[A187890(n+2)-3]`
-/

namespace A192979.P800045981783856717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 2) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P800045981783856717

namespace A192979

/-- `∑[A187890(n+2)-3]` -/
def P800045981783856717.Spec : Prop :=
  ∀ n, P800045981783856717.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P800045981783856717.correct : P800045981783856717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P800045981783856717.f1, A192979.P800045981783856717.a, A192979.P5333389634435802646.a] [A187890, A187890.P3805988241375962523.a]

end A192979

/-! ## A192979.P12284443255600587176

`∑[A013915(n)-(n+2)]`
-/

namespace A192979.P12284443255600587176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013915 n - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P12284443255600587176

namespace A192979

/-- `∑[A013915(n)-(n+2)]` -/
def P12284443255600587176.Spec : Prop :=
  ∀ n, P12284443255600587176.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12284443255600587176.correct : P12284443255600587176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P12284443255600587176.f1, A192979.P12284443255600587176.a, A192979.P5333389634435802646.a] [A013915, A013915.P5526775988631183026.a, A013655, A013655.P8111097168935384148.a]

end A192979

/-! ## A192979.P3445885885591248118

`∑[A174562(2*(n+1))-2]`
-/

namespace A192979.P3445885885591248118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174562 (2 * (n + 1)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192979.P3445885885591248118

namespace A192979

/-- `∑[A174562(2*(n+1))-2]` -/
def P3445885885591248118.Spec : Prop :=
  ∀ n, P3445885885591248118.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3445885885591248118.correct : P3445885885591248118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P3445885885591248118.f1, A192979.P3445885885591248118.a, A192979.P5333389634435802646.a] [A174562, A174562.P13324836692451272266.a]

end A192979

/-! ## A192979.P2056576749111852628

`A022318(n+1)-(2*n+3)`
-/

namespace A192979.P2056576749111852628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022318 (n + 1) - (2 * n + 3 : ℤ)

end

end A192979.P2056576749111852628

namespace A192979

/-- `A022318(n+1)-(2*n+3)` -/
def P2056576749111852628.Spec : Prop :=
  ∀ n, P2056576749111852628.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2056576749111852628.correct : P2056576749111852628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P2056576749111852628.a, A192979.P5333389634435802646.a] [A022318, A022318.P6062539651723230646.a]

end A192979

/-! ## A192979.P7513540451055670796

`A192964(n)+A000045(n)`
-/

namespace A192979.P7513540451055670796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + A000045 n

end

end A192979.P7513540451055670796

namespace A192979

/-- `A192964(n)+A000045(n)` -/
def P7513540451055670796.Spec : Prop :=
  ∀ n, P7513540451055670796.a n = A192979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7513540451055670796.correct : P7513540451055670796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192979] [A192979.P7513540451055670796.a, A192979.P5333389634435802646.a] [A000045, A000045.P11838749114346432762.a, A192964, A192964.P13304285455171180663.a]

end A192979

/-! ## A192979.P8438248811917495537

`A210677(n)+A065220(n)`
-/

namespace A192979.P8438248811917495537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A065220 n

end

end A192979.P8438248811917495537

namespace A192979

/-- `A210677(n)+A065220(n)` -/
def P8438248811917495537.Spec : Prop :=
  ∀ n, P8438248811917495537.a n = A192979 n

end A192979

/-!
# A192980: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192980, the canonical program `A192980.P13154398871940206972` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192980 has offset 0).

The definition of A192980 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192980.P11413539570170560198

`A000045(n+4)+A000032(n+3)-(n²+3*n+7)`
-/

namespace A192980.P11413539570170560198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + A000032 (n + 3) - (n ^ 2 + 3 * n + 7 : ℤ)

end

end A192980.P11413539570170560198

namespace A192980

/-- `A000045(n+4)+A000032(n+3)-(n²+3*n+7)` -/
def P11413539570170560198.Spec : Prop :=
  ∀ n, P11413539570170560198.a n = A192980 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11413539570170560198.correct : P11413539570170560198.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192980] [A192980.P11413539570170560198.a, A192980.P13154398871940206972.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192980

/-! ## A192980.P6177603258378183927

`2*A000045(n+4)+A000045(n+2)-(n²+3*n+7)`
-/

namespace A192980.P6177603258378183927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 4) + A000045 (n + 2) - (n ^ 2 + 3 * n + 7 : ℤ)

end

end A192980.P6177603258378183927

namespace A192980

/-- `2*A000045(n+4)+A000045(n+2)-(n²+3*n+7)` -/
def P6177603258378183927.Spec : Prop :=
  ∀ n, P6177603258378183927.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6177603258378183927.correct : P6177603258378183927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P6177603258378183927.a, A192980.P13154398871940206972.a] [A000045, A000045.P11838749114346432762.a]

end A192980

/-! ## A192980.P2864885865425667228

`ogf((x-2x^2+3x^3)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192980.P2864885865425667228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 3] [1, -4, 5, -1, -2, 1] n

end

end A192980.P2864885865425667228

namespace A192980

/-- `ogf((x-2x^2+3x^3)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P2864885865425667228.Spec : Prop :=
  ∀ n, P2864885865425667228.a n = A192980 n

/-- Found by the tactic `generating_function`. -/
theorem P2864885865425667228.correct : P2864885865425667228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192980, Nat.add_sub_cancel, A192980.P2864885865425667228.a, A192980.P13154398871940206972.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192980

/-! ## A192980.P13154398871940206972

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6, a(4)=15`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192980

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P13154398871940206972.Spec : Prop :=
  ∀ n, P13154398871940206972.a n = A192980 n

theorem P13154398871940206972.correct : P13154398871940206972.Spec := by
  intro n
  simp only [A192980]

end A192980

/-! ## A192980.P14799955770228325477

`∑[∑[a(n-1)+a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A192980.P14799955770228325477
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192980.P14799955770228325477

namespace A192980

/-- `∑[∑[a(n-1)+a(n-2)+2]]` -/
def P14799955770228325477.Spec : Prop :=
  ∀ n, (P14799955770228325477.a n : ℤ) = A192980 n

end A192980

/-! ## A192980.P15066284819552049128

`(1-n)²+a(n-1)+a(n-2)+2-n` with `a(0)=0, a(1)=1`
-/

namespace A192980.P15066284819552049128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2)) + 2 - (n : ℤ)

end

end A192980.P15066284819552049128

namespace A192980

/-- `(1-n)²+a(n-1)+a(n-2)+2-n` -/
def P15066284819552049128.Spec : Prop :=
  ∀ n, P15066284819552049128.a n = A192980 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15066284819552049128.correct : P15066284819552049128.Spec := by
  sequence_tactic Tactics.keepers_merged [A192980] [A192980.P15066284819552049128.a, A192980.P13154398871940206972.a] []

end A192980

/-! ## A192980.P11129909815998284081

`(n-1)*(n-2)+a(n-1)+a(n-2)+1` with `a(0)=0, a(1)=1`
-/

namespace A192980.P11129909815998284081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) * ((n : ℤ) - 2) + (a (n - 1) + a (n - 2)) + 1

end

end A192980.P11129909815998284081

namespace A192980

/-- `(n-1)*(n-2)+a(n-1)+a(n-2)+1` -/
def P11129909815998284081.Spec : Prop :=
  ∀ n, P11129909815998284081.a n = A192980 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11129909815998284081.correct : P11129909815998284081.Spec := by
  sequence_tactic Tactics.keepers_merged [A192980] [A192980.P11129909815998284081.a, A192980.P13154398871940206972.a] []

end A192980

/-! ## A192980.P13006253659210520110

`A192970(n)+n-∑[n]`
-/

namespace A192980.P13006253659210520110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192970 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192980.P13006253659210520110

namespace A192980

/-- `A192970(n)+n-∑[n]` -/
def P13006253659210520110.Spec : Prop :=
  ∀ n, P13006253659210520110.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13006253659210520110.correct : P13006253659210520110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P13006253659210520110.f1, A192980.P13006253659210520110.a, A192980.P13154398871940206972.a] [A192970, A192970.P5984654360003705262.a]

end A192980

/-! ## A192980.P5026416911491592579

`∑[A192979(abs(1-n))]-1`
-/

namespace A192980.P5026416911491592579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192980.P5026416911491592579

namespace A192980

/-- `∑[A192979(abs(1-n))]-1` -/
def P5026416911491592579.Spec : Prop :=
  ∀ n, P5026416911491592579.a n = A192980 n

end A192980

/-! ## A192980.P17371578960303389807

`∑[A022318(n)]-(n+1)²`
-/

namespace A192980.P17371578960303389807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A192980.P17371578960303389807

namespace A192980

/-- `∑[A022318(n)]-(n+1)²` -/
def P17371578960303389807.Spec : Prop :=
  ∀ n, P17371578960303389807.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17371578960303389807.correct : P17371578960303389807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P17371578960303389807.f1, A192980.P17371578960303389807.a, A192980.P13154398871940206972.a] [A022318, A022318.P6062539651723230646.a]

end A192980

/-! ## A192980.P11614134202860246659

`A192761(n+1)-(n+1)²`
-/

namespace A192980.P11614134202860246659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A192980.P11614134202860246659

namespace A192980

/-- `A192761(n+1)-(n+1)²` -/
def P11614134202860246659.Spec : Prop :=
  ∀ n, P11614134202860246659.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11614134202860246659.correct : P11614134202860246659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P11614134202860246659.a, A192980.P13154398871940206972.a] [A192761, A192761.P3688288370924065045.a]

end A192980

/-! ## A192980.P15815499977582492055

`∑[∑[A013655(abs(1-n))-2]]`
-/

namespace A192980.P15815499977582492055
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 |1 - (n : ℤ)|.toNat - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192980.P15815499977582492055

namespace A192980

/-- `∑[∑[A013655(abs(1-n))-2]]` -/
def P15815499977582492055.Spec : Prop :=
  ∀ n, P15815499977582492055.a n = A192980 n

end A192980

/-! ## A192980.P15047941067726911569

`A192957(n)-A065220(n)`
-/

namespace A192980.P15047941067726911569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n - A065220 n

end

end A192980.P15047941067726911569

namespace A192980

/-- `A192957(n)-A065220(n)` -/
def P15047941067726911569.Spec : Prop :=
  ∀ n, P15047941067726911569.a n = A192980 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15047941067726911569.correct : P15047941067726911569.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192980] [A192980.P15047941067726911569.a, A192980.P13154398871940206972.a] [A065220, A065220.P6653459094866898540.a, A192957, A192957.P14047798998843541460.a, A000045, A000045.P11838749114346432762.a]

end A192980

/-! ## A192980.P3555764570198444557

`A192965(n)+A000071(n+1)`
-/

namespace A192980.P3555764570198444557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192965 n + A000071 (n + 1)

end

end A192980.P3555764570198444557

namespace A192980

/-- `A192965(n)+A000071(n+1)` -/
def P3555764570198444557.Spec : Prop :=
  ∀ n, P3555764570198444557.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3555764570198444557.correct : P3555764570198444557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P3555764570198444557.a, A192980.P13154398871940206972.a] [A000071, A000071.P17543778731970887199.a, A192965, A192965.P7180532051949792776.a, A000045, A000045.P11838749114346432762.a]

end A192980

/-! ## A192980.P2981116599200751810

`A192957(n)+n-A000045(n)`
-/

namespace A192980.P2981116599200751810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192957 n + ((n : ℤ) - A000045 n)

end

end A192980.P2981116599200751810

namespace A192980

/-- `A192957(n)+n-A000045(n)` -/
def P2981116599200751810.Spec : Prop :=
  ∀ n, P2981116599200751810.a n = A192980 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2981116599200751810.correct : P2981116599200751810.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192980] [A192980.P2981116599200751810.a, A192980.P13154398871940206972.a] [A000045, A000045.P11838749114346432762.a, A192957, A192957.P14047798998843541460.a]

end A192980

/-! ## A192980.P17916025755992358314

`A192970(n)+n-A000217(n)`
-/

namespace A192980.P17916025755992358314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192970 n + (n : ℤ) - A000217 n

end

end A192980.P17916025755992358314

namespace A192980

/-- `A192970(n)+n-A000217(n)` -/
def P17916025755992358314.Spec : Prop :=
  ∀ n, P17916025755992358314.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17916025755992358314.correct : P17916025755992358314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P17916025755992358314.a, A192980.P13154398871940206972.a] [A000217, A000217.P10269402890581615239.a, A192970, A192970.P5984654360003705262.a]

end A192980

/-! ## A192980.P9399785154849380145

`A163250(n)-A000071(n+1)+n`
-/

namespace A192980.P9399785154849380145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 n - A000071 (n + 1) + (n : ℤ)

end

end A192980.P9399785154849380145

namespace A192980

/-- `A163250(n)-A000071(n+1)+n` -/
def P9399785154849380145.Spec : Prop :=
  ∀ n, P9399785154849380145.a n = A192980 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9399785154849380145.correct : P9399785154849380145.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192980] [A192980.P9399785154849380145.a, A192980.P13154398871940206972.a] [A000071, A000071.P17543778731970887199.a, A163250, A163250.P709852108617925705.a, A000045, A000045.P11838749114346432762.a]

end A192980

/-! ## A192980.P14388610955399300321

`A192978(A028310(n)-1)+A000045(n)`
-/

namespace A192980.P14388610955399300321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 (A028310 n - 1).toNat + A000045 n

end

end A192980.P14388610955399300321

namespace A192980

/-- `A192978(A028310(n)-1)+A000045(n)` -/
def P14388610955399300321.Spec : Prop :=
  ∀ n, P14388610955399300321.a n = A192980 n

end A192980

/-! ## A192980.P7166469067182441239

`A192953(n)+A192955(n)-A192952(n)`
-/

namespace A192980.P7166469067182441239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192953 n + (A192955 n - A192952 n)

end

end A192980.P7166469067182441239

namespace A192980

/-- `A192953(n)+A192955(n)-A192952(n)` -/
def P7166469067182441239.Spec : Prop :=
  ∀ n, P7166469067182441239.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7166469067182441239.correct : P7166469067182441239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P7166469067182441239.a, A192980.P13154398871940206972.a] [A192952, A192952.P9322582250482871052.a, A192953, A192953.P17417309066290700007.a, A192955, A192955.P1552245814087774324.a, A131300, A131300.P17416951020822195630.a]

end A192980

/-! ## A192980.P2562007515039250416

`A192966(n)+A192966(n)-A192953(n)`
-/

namespace A192980.P2562007515039250416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192966 n + (A192966 n - A192953 n)

end

end A192980.P2562007515039250416

namespace A192980

/-- `A192966(n)+A192966(n)-A192953(n)` -/
def P2562007515039250416.Spec : Prop :=
  ∀ n, P2562007515039250416.a n = A192980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2562007515039250416.correct : P2562007515039250416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192980] [A192980.P2562007515039250416.a, A192980.P13154398871940206972.a] [A192953, A192953.P17417309066290700007.a, A192966, A192966.P5720599041917744151.a, A131300, A131300.P17416951020822195630.a]

end A192980

/-!
# A192981: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192981, the canonical program `A192981.P17637406634458714216` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192981 has offset 0).

The definition of A192981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192981.P461562970081880855

`ogf((1-3x+4x^2)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192981.P461562970081880855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -3, 2, 1, -1] n

end

end A192981.P461562970081880855

namespace A192981

/-- `ogf((1-3x+4x^2)/(1-3x+2x^2+x^3-x^4))` -/
def P461562970081880855.Spec : Prop :=
  ∀ n, P461562970081880855.a n = A192981 n

/-- Found by the tactic `generating_function`. -/
theorem P461562970081880855.correct : P461562970081880855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192981, Nat.add_sub_cancel, A192981.P461562970081880855.a, A192981.P17637406634458714216.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192981

/-! ## A192981.P9228996987486267165

`A000032(n+2)+A000045(n+1)-(2*n+3)`
-/

namespace A192981.P9228996987486267165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 2) + A000045 (n + 1) - (2 * n + 3 : ℤ)

end

end A192981.P9228996987486267165

namespace A192981

/-- `A000032(n+2)+A000045(n+1)-(2*n+3)` -/
def P9228996987486267165.Spec : Prop :=
  ∀ n, P9228996987486267165.a n = A192981 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9228996987486267165.correct : P9228996987486267165.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192981] [A192981.P9228996987486267165.a, A192981.P17637406634458714216.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192981

/-! ## A192981.P18109521109649077657

`A000045(n+3)+2*A000045(n+1)-(2*n+3)`
-/

namespace A192981.P18109521109649077657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 2 * A000045 (n + 1) - (2 * n + 3 : ℤ)

end

end A192981.P18109521109649077657

namespace A192981

/-- `A000045(n+3)+2*A000045(n+1)-(2*n+3)` -/
def P18109521109649077657.Spec : Prop :=
  ∀ n, P18109521109649077657.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18109521109649077657.correct : P18109521109649077657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P18109521109649077657.a, A192981.P17637406634458714216.a] [A000045, A000045.P11838749114346432762.a]

end A192981

/-! ## A192981.P17637406634458714216

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192981

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P17637406634458714216.Spec : Prop :=
  ∀ n, P17637406634458714216.a n = A192981 n

theorem P17637406634458714216.correct : P17637406634458714216.Spec := by
  intro n
  simp only [A192981]

end A192981

/-! ## A192981.P8022445547531500065

`∑[ogf((1-3x+4x^2)/(1-2x+x^3))]`
-/

namespace A192981.P8022445547531500065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P8022445547531500065

namespace A192981

/-- `∑[ogf((1-3x+4x^2)/(1-2x+x^3))]` -/
def P8022445547531500065.Spec : Prop :=
  ∀ n, P8022445547531500065.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8022445547531500065.correct : P8022445547531500065.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P8022445547531500065.f1, A192981.P8022445547531500065.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P1125940058475239901

`∑[a(n-1)+a(n-2)+2]` with `a(0)=1, a(1)=-1`
-/

namespace A192981.P1125940058475239901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P1125940058475239901

namespace A192981

/-- `∑[a(n-1)+a(n-2)+2]` -/
def P1125940058475239901.Spec : Prop :=
  ∀ n, P1125940058475239901.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1125940058475239901.correct : P1125940058475239901.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P1125940058475239901.f1, A192981.P1125940058475239901.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P828400662179149601

`∑[2*a(n-1)-a(n-3)]` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A192981.P828400662179149601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P828400662179149601

namespace A192981

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P828400662179149601.Spec : Prop :=
  ∀ n, P828400662179149601.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P828400662179149601.correct : P828400662179149601.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P828400662179149601.f1, A192981.P828400662179149601.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P11302822544839418978

`2*(a(n-1)+1)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A192981.P11302822544839418978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  2 * (a (n - 1) + 1) - a (n - 3)

end

end A192981.P11302822544839418978

namespace A192981

/-- `2*(a(n-1)+1)-a(n-3)` -/
def P11302822544839418978.Spec : Prop :=
  ∀ n, P11302822544839418978.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11302822544839418978.correct : P11302822544839418978.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P11302822544839418978.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P6857140096440558981

`2*a(n-1)-(a(n-3)-2)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A192981.P6857140096440558981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 2)

end

end A192981.P6857140096440558981

namespace A192981

/-- `2*a(n-1)-(a(n-3)-2)` -/
def P6857140096440558981.Spec : Prop :=
  ∀ n, P6857140096440558981.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6857140096440558981.correct : P6857140096440558981.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P6857140096440558981.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P7682189814705328190

`a(n-1)-3+a(n-2)+n+n` with `a(0)=1, a(1)=0`
-/

namespace A192981.P7682189814705328190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - 3 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A192981.P7682189814705328190

namespace A192981

/-- `a(n-1)-3+a(n-2)+n+n` -/
def P7682189814705328190.Spec : Prop :=
  ∀ n, P7682189814705328190.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7682189814705328190.correct : P7682189814705328190.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P7682189814705328190.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P14282632100290055738

`a(n-1)-(3-a(n-2)-n-n)` with `a(0)=1, a(1)=0`
-/

namespace A192981.P14282632100290055738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - (3 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A192981.P14282632100290055738

namespace A192981

/-- `a(n-1)-(3-a(n-2)-n-n)` -/
def P14282632100290055738.Spec : Prop :=
  ∀ n, P14282632100290055738.a n = A192981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14282632100290055738.correct : P14282632100290055738.Spec := by
  sequence_tactic Tactics.keepers_merged [A192981] [A192981.P14282632100290055738.a, A192981.P17637406634458714216.a] []

end A192981

/-! ## A192981.P1633513226898107364

`A030119(n)-n`
-/

namespace A192981.P1633513226898107364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 n - (n : ℤ)

end

end A192981.P1633513226898107364

namespace A192981

/-- `A030119(n)-n` -/
def P1633513226898107364.Spec : Prop :=
  ∀ n, P1633513226898107364.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1633513226898107364.correct : P1633513226898107364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P1633513226898107364.a, A192981.P17637406634458714216.a] [A030119, A030119.P11249973913337593535.a]

end A192981

/-! ## A192981.P10074026616754590011

`∑[A104449(n)-2]`
-/

namespace A192981.P10074026616754590011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P10074026616754590011

namespace A192981

/-- `∑[A104449(n)-2]` -/
def P10074026616754590011.Spec : Prop :=
  ∀ n, P10074026616754590011.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10074026616754590011.correct : P10074026616754590011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P10074026616754590011.f1, A192981.P10074026616754590011.a, A192981.P17637406634458714216.a] [A104449, A104449.P3916126840219185072.a]

end A192981

/-! ## A192981.P18396908104860595863

`A171516(n)-2*n`
-/

namespace A192981.P18396908104860595863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 n - (2 * n : ℤ)

end

end A192981.P18396908104860595863

namespace A192981

/-- `A171516(n)-2*n` -/
def P18396908104860595863.Spec : Prop :=
  ∀ n, P18396908104860595863.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18396908104860595863.correct : P18396908104860595863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P18396908104860595863.a, A192981.P17637406634458714216.a] [A171516, A171516.P3433251004724366765.a]

end A192981

/-! ## A192981.P11908597082099623712

`∑[Δ[A000285(n)]-2]`
-/

namespace A192981.P11908597082099623712
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P11908597082099623712

namespace A192981

/-- `∑[Δ[A000285(n)]-2]` -/
def P11908597082099623712.Spec : Prop :=
  ∀ n, P11908597082099623712.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11908597082099623712.correct : P11908597082099623712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P11908597082099623712.f2, A192981.P11908597082099623712.f1, A192981.P11908597082099623712.a, A192981.P17637406634458714216.a] [A000285, A000285.P4375140302630972773.a]

end A192981

/-! ## A192981.P14367918695578489821

`∑[Δ[A022308(n)]-2]`
-/

namespace A192981.P14367918695578489821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192981.P14367918695578489821

namespace A192981

/-- `∑[Δ[A022308(n)]-2]` -/
def P14367918695578489821.Spec : Prop :=
  ∀ n, P14367918695578489821.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14367918695578489821.correct : P14367918695578489821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P14367918695578489821.f2, A192981.P14367918695578489821.f1, A192981.P14367918695578489821.a, A192981.P17637406634458714216.a] [A022308, A022308.P3901341239502445022.a]

end A192981

/-! ## A192981.P7212781998705000030

`A022308(n+1)-2*(n+1)`
-/

namespace A192981.P7212781998705000030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 (n + 1) - (2 * (n + 1) : ℤ)

end

end A192981.P7212781998705000030

namespace A192981

/-- `A022308(n+1)-2*(n+1)` -/
def P7212781998705000030.Spec : Prop :=
  ∀ n, P7212781998705000030.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7212781998705000030.correct : P7212781998705000030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P7212781998705000030.a, A192981.P17637406634458714216.a] [A022308, A022308.P3901341239502445022.a]

end A192981

/-! ## A192981.P5663658293823699109

`A000285(n+1)-(2*n+3)`
-/

namespace A192981.P5663658293823699109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 (n + 1) - (2 * n + 3 : ℤ)

end

end A192981.P5663658293823699109

namespace A192981

/-- `A000285(n+1)-(2*n+3)` -/
def P5663658293823699109.Spec : Prop :=
  ∀ n, P5663658293823699109.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5663658293823699109.correct : P5663658293823699109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P5663658293823699109.a, A192981.P17637406634458714216.a] [A000285, A000285.P4375140302630972773.a]

end A192981

/-! ## A192981.P16234753100279223669

`A192953(n)+A152163(n)`
-/

namespace A192981.P16234753100279223669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192953 n + A152163 n

end

end A192981.P16234753100279223669

namespace A192981

/-- `A192953(n)+A152163(n)` -/
def P16234753100279223669.Spec : Prop :=
  ∀ n, P16234753100279223669.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16234753100279223669.correct : P16234753100279223669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P16234753100279223669.a, A192981.P17637406634458714216.a] [A152163, A152163.P15912959983015136417.a, A192953, A192953.P17417309066290700007.a, A131300, A131300.P17416951020822195630.a]

end A192981

/-! ## A192981.P18089096892223237845

`A192954(n)-A001911(n)`
-/

namespace A192981.P18089096892223237845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - A001911 n

end

end A192981.P18089096892223237845

namespace A192981

/-- `A192954(n)-A001911(n)` -/
def P18089096892223237845.Spec : Prop :=
  ∀ n, P18089096892223237845.a n = A192981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18089096892223237845.correct : P18089096892223237845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192981] [A192981.P18089096892223237845.a, A192981.P17637406634458714216.a] [A001911, A001911.P2299546665043418976.a, A192954, A192954.P6151483265708356681.a, A000045, A000045.P11838749114346432762.a]

end A192981

/-!
# A192982: Coefficient of x in the reduction by x^2 -> x+1 of the polynomial p(n,x) defined at Comments.

The programs for A192982, the canonical program `A192982.P12608139304124315547` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192982 has offset 0).

The definition of A192982 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192982.P5924555856001768897

`ogf((x-3x^2+4x^3)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A192982.P5924555856001768897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 4] [1, -4, 5, -1, -2, 1] n

end

end A192982.P5924555856001768897

namespace A192982

/-- `ogf((x-3x^2+4x^3)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P5924555856001768897.Spec : Prop :=
  ∀ n, P5924555856001768897.a n = A192982 n

/-- Found by the tactic `generating_function`. -/
theorem P5924555856001768897.correct : P5924555856001768897.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192982, Nat.add_sub_cancel, A192982.P5924555856001768897.a, A192982.P12608139304124315547.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192982

/-! ## A192982.P1390931306820557066

`A000032(n+3)+A000045(n+2)-(n²+2*n+5)`
-/

namespace A192982.P1390931306820557066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 3) + A000045 (n + 2) - (n ^ 2 + 2 * n + 5 : ℤ)

end

end A192982.P1390931306820557066

namespace A192982

/-- `A000032(n+3)+A000045(n+2)-(n²+2*n+5)` -/
def P1390931306820557066.Spec : Prop :=
  ∀ n, P1390931306820557066.a n = A192982 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1390931306820557066.correct : P1390931306820557066.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192982] [A192982.P1390931306820557066.a, A192982.P12608139304124315547.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192982

/-! ## A192982.P10921567775224360215

`A000045(n+4)+2*A000045(n+2)-(n²+2*n+5)`
-/

namespace A192982.P10921567775224360215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + 2 * A000045 (n + 2) - (n ^ 2 + 2 * n + 5 : ℤ)

end

end A192982.P10921567775224360215

namespace A192982

/-- `A000045(n+4)+2*A000045(n+2)-(n²+2*n+5)` -/
def P10921567775224360215.Spec : Prop :=
  ∀ n, P10921567775224360215.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10921567775224360215.correct : P10921567775224360215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P10921567775224360215.a, A192982.P12608139304124315547.a] [A000045, A000045.P11838749114346432762.a]

end A192982

/-! ## A192982.P12608139304124315547

`4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=8`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192982

/-- `4*a(n-1)-5*a(n-2)+a(n-3)+2*a(n-4)-a(n-5)` -/
def P12608139304124315547.Spec : Prop :=
  ∀ n, P12608139304124315547.a n = A192982 n

theorem P12608139304124315547.correct : P12608139304124315547.Spec := by
  intro n
  simp only [A192982]

end A192982

/-! ## A192982.P15693940761175943615

`(2-n)²+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192982.P15693940761175943615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 - (n : ℤ)) ^ 2 + (a (n - 1) + a (n - 2))

end

end A192982.P15693940761175943615

namespace A192982

/-- `(2-n)²+a(n-1)+a(n-2)` -/
def P15693940761175943615.Spec : Prop :=
  ∀ n, P15693940761175943615.a n = A192982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15693940761175943615.correct : P15693940761175943615.Spec := by
  sequence_tactic Tactics.keepers_merged [A192982] [A192982.P15693940761175943615.a, A192982.P12608139304124315547.a] []

end A192982

/-! ## A192982.P2724507951337968626

`∑[∑[a(n-1)+a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=-1`
-/

namespace A192982.P2724507951337968626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 2) + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192982.P2724507951337968626

namespace A192982

/-- `∑[∑[a(n-1)+a(n-2)+2]]` -/
def P2724507951337968626.Spec : Prop :=
  ∀ n, P2724507951337968626.a n = A192982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2724507951337968626.correct : P2724507951337968626.Spec := by
  sequence_tactic Tactics.keepers_merged [A192982] [A192982.P2724507951337968626.f2, A192982.P2724507951337968626.f1, A192982.P2724507951337968626.a, A192982.P12608139304124315547.a] []

end A192982

/-! ## A192982.P15181643799934726102

`2-n+(n-1)*(n-2)+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192982.P15181643799934726102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 - (n : ℤ) + (((n : ℤ) - 1) * ((n : ℤ) - 2) + (a (n - 1) + a (n - 2)))

end

end A192982.P15181643799934726102

namespace A192982

/-- `2-n+(n-1)*(n-2)+a(n-1)+a(n-2)` -/
def P15181643799934726102.Spec : Prop :=
  ∀ n, P15181643799934726102.a n = A192982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15181643799934726102.correct : P15181643799934726102.Spec := by
  sequence_tactic Tactics.keepers_merged [A192982] [A192982.P15181643799934726102.a, A192982.P12608139304124315547.a] []

end A192982

/-! ## A192982.P856948032409176874

`∑[A192981(abs(1-n))]`
-/

namespace A192982.P856948032409176874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192982.P856948032409176874

namespace A192982

/-- `∑[A192981(abs(1-n))]` -/
def P856948032409176874.Spec : Prop :=
  ∀ n, P856948032409176874.a n = A192982 n

end A192982

/-! ## A192982.P1227986936290333436

`A053311(n)-(n+1)²`
-/

namespace A192982.P1227986936290333436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053311 n - ((n + 1) ^ 2 : ℤ)

end

end A192982.P1227986936290333436

namespace A192982

/-- `A053311(n)-(n+1)²` -/
def P1227986936290333436.Spec : Prop :=
  ∀ n, P1227986936290333436.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1227986936290333436.correct : P1227986936290333436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P1227986936290333436.a, A192982.P12608139304124315547.a] [A053311, A053311.P9778916155767506881.a]

end A192982

/-! ## A192982.P12082834496124297598

`A192981(n+1)-n²`
-/

namespace A192982.P12082834496124297598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192981 (n + 1) - (n ^ 2 : ℤ)

end

end A192982.P12082834496124297598

namespace A192982

/-- `A192981(n+1)-n²` -/
def P12082834496124297598.Spec : Prop :=
  ∀ n, P12082834496124297598.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12082834496124297598.correct : P12082834496124297598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P12082834496124297598.a, A192982.P12608139304124315547.a] [A192981, A192981.P17637406634458714216.a]

end A192982

/-! ## A192982.P9554950873104606065

`∑[A022308(n)-2*n]`
-/

namespace A192982.P9554950873104606065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192982.P9554950873104606065

namespace A192982

/-- `∑[A022308(n)-2*n]` -/
def P9554950873104606065.Spec : Prop :=
  ∀ n, P9554950873104606065.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9554950873104606065.correct : P9554950873104606065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P9554950873104606065.f1, A192982.P9554950873104606065.a, A192982.P12608139304124315547.a] [A022308, A022308.P3901341239502445022.a]

end A192982

/-! ## A192982.P3044739408094989282

`A192951(n)+n-n²`
-/

namespace A192982.P3044739408094989282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + ((n : ℤ) - (n ^ 2 : ℤ))

end

end A192982.P3044739408094989282

namespace A192982

/-- `A192951(n)+n-n²` -/
def P3044739408094989282.Spec : Prop :=
  ∀ n, P3044739408094989282.a n = A192982 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3044739408094989282.correct : P3044739408094989282.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192982] [A192982.P3044739408094989282.a, A192982.P12608139304124315547.a] [A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192982

/-! ## A192982.P13815251215399938105

`A192966(n)+n-∑[n]`
-/

namespace A192982.P13815251215399938105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192966 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A192982.P13815251215399938105

namespace A192982

/-- `A192966(n)+n-∑[n]` -/
def P13815251215399938105.Spec : Prop :=
  ∀ n, P13815251215399938105.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13815251215399938105.correct : P13815251215399938105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P13815251215399938105.f1, A192982.P13815251215399938105.a, A192982.P12608139304124315547.a] [A192966, A192966.P5720599041917744151.a]

end A192982

/-! ## A192982.P2383522555533014823

`∑[A000285(n)-Δ[n²]]`
-/

namespace A192982.P2383522555533014823
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192982.P2383522555533014823

namespace A192982

/-- `∑[A000285(n)-Δ[n²]]` -/
def P2383522555533014823.Spec : Prop :=
  ∀ n, P2383522555533014823.a n = A192982 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2383522555533014823.correct : P2383522555533014823.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192982] [A192982.P2383522555533014823.f2, A192982.P2383522555533014823.f1, A192982.P2383522555533014823.a, A192982.P12608139304124315547.a] [A000285, A000285.P4375140302630972773.a]

end A192982

/-! ## A192982.P7208959629201582839

`∑[A104449(n+1)]-(n+1)²`
-/

namespace A192982.P7208959629201582839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A192982.P7208959629201582839

namespace A192982

/-- `∑[A104449(n+1)]-(n+1)²` -/
def P7208959629201582839.Spec : Prop :=
  ∀ n, P7208959629201582839.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7208959629201582839.correct : P7208959629201582839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P7208959629201582839.f1, A192982.P7208959629201582839.a, A192982.P12608139304124315547.a] [A104449, A104449.P3916126840219185072.a]

end A192982

/-! ## A192982.P11550901232682076310

`A030119(n+1)-(n+1)²+n`
-/

namespace A192982.P11550901232682076310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 (n + 1) - ((n + 1) ^ 2 : ℤ) + (n : ℤ)

end

end A192982.P11550901232682076310

namespace A192982

/-- `A030119(n+1)-(n+1)²+n` -/
def P11550901232682076310.Spec : Prop :=
  ∀ n, P11550901232682076310.a n = A192982 n

end A192982

/-! ## A192982.P1565987278079352519

`A014283(n)+A001891(n)`
-/

namespace A192982.P1565987278079352519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014283 n + A001891 n

end

end A192982.P1565987278079352519

namespace A192982

/-- `A014283(n)+A001891(n)` -/
def P1565987278079352519.Spec : Prop :=
  ∀ n, P1565987278079352519.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1565987278079352519.correct : P1565987278079352519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P1565987278079352519.a, A192982.P12608139304124315547.a] [A001891, A001891.P1203612219658713837.a, A014283, A014283.P650192608423277431.a, A000045, A000045.P11838749114346432762.a]

end A192982

/-! ## A192982.P6791434207878715821

`A000045(n)+A001891(n)-n²`
-/

namespace A192982.P6791434207878715821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A001891 n - (n ^ 2 : ℤ))

end

end A192982.P6791434207878715821

namespace A192982

/-- `A000045(n)+A001891(n)-n²` -/
def P6791434207878715821.Spec : Prop :=
  ∀ n, P6791434207878715821.a n = A192982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6791434207878715821.correct : P6791434207878715821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192982] [A192982.P6791434207878715821.a, A192982.P12608139304124315547.a] [A000045, A000045.P11838749114346432762.a, A001891, A001891.P1203612219658713837.a]

end A192982

/-! ## A192982.P12474465152458386175

`A027181(n)-(A001595(n)+n²)`
-/

namespace A192982.P12474465152458386175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027181 n - (A001595 n + (n ^ 2 : ℤ))

end

end A192982.P12474465152458386175

namespace A192982

/-- `A027181(n)-(A001595(n)+n²)` -/
def P12474465152458386175.Spec : Prop :=
  ∀ n, P12474465152458386175.a n = A192982 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12474465152458386175.correct : P12474465152458386175.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192982] [A192982.P12474465152458386175.a, A192982.P12608139304124315547.a] [A001595, A001595.P7415644279485961533.a, A027181, A027181.P222487844041274355.a, A000032, A000032.P8352177345629330861.a]

end A192982

/-! ## A192982.P1228026473199857323

`A001924(n)+A104161(n)-n²`
-/

namespace A192982.P1228026473199857323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + (A104161 n - (n ^ 2 : ℤ))

end

end A192982.P1228026473199857323

namespace A192982

/-- `A001924(n)+A104161(n)-n²` -/
def P1228026473199857323.Spec : Prop :=
  ∀ n, P1228026473199857323.a n = A192982 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1228026473199857323.correct : P1228026473199857323.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192982] [A192982.P1228026473199857323.a, A192982.P12608139304124315547.a] [A001924, A001924.P6748893244149044388.a, A104161, A104161.P5632195011433953415.a]

end A192982

/-!
# A192983: a(n) is the number of pairs (g, h) of elements of the symmetric group S_n such that g and h have conjugates that commute.

The programs for A192983, there is no canonical definition to state claims against.
-/

/-! ## A192983.P13967603536858928299

`A000010(∑[∑[A294240(n)]])`
-/

namespace A192983.P13967603536858928299
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294240 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192983.P13967603536858928299

/-!
# A192984: In repeated iterations of function m->m/3 if m == 0 (mod 3), m->4m+a if 4m+a == 0 (mod 3) where a = 1 or 2, a(n) is maximum value achieved if starting from n.

The programs for A192984, there is no canonical definition to state claims against.
-/

/-! ## A192984.P7206613975158500402

`A066711(2^A281205(n+1))`
-/

namespace A192984.P7206613975158500402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066711 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A281205 (n + 1) : ℤ))).toNat

end

end A192984.P7206613975158500402

/-! ## A192984.P3957045404499938047

`9*A141575(A019576(n+1))`
-/

namespace A192984.P3957045404499938047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A141575 (A019576 (n + 1)).toNat

end

end A192984.P3957045404499938047

/-! ## A192984.P14946441045962712836

`9*A008982(A229694(n+1))`
-/

namespace A192984.P14946441045962712836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A008982 (A229694 (n + 1)).toNat

end

end A192984.P14946441045962712836

/-!
# A192985: E.g.f. satisfies: A(x) = 1 + x*Sum_{n>=0} (A(x)^n - 1)^n/n!.

The programs for A192985, there is no canonical definition to state claims against.
-/

/-! ## A192985.P16255554077126937277

`A004277(A097861(n)*A177447(n))`
-/

namespace A192985.P16255554077126937277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A097861 n * A177447 n).toNat

end

end A192985.P16255554077126937277

/-!
# A192986: Numerator of Sum_{i=0..n-1} B(i)/B(n), where B(i) = A000110(i) are the Bell numbers.

The programs for A192986, there is no canonical definition to state claims against.
-/

/-! ## A192986.P16528954376809650979

`A005001(n)/A000110(n)*A192987(n)`
-/

namespace A192986.P16528954376809650979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005001 n : ℚ) / (A000110 n : ℚ) * (A192987 n : ℚ)

end

end A192986.P16528954376809650979

/-! ## A192986.P360898452889670844

`A005001(n)/gcd(A005001(n+1), A005001(n))`
-/

namespace A192986.P360898452889670844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005001 n : ℚ) / (Int.gcd (A005001 (n + 1)) (A005001 n) : ℚ)

end

end A192986.P360898452889670844

/-! ## A192986.P11487340235558542849

`lcm(A005001(n), A292935(n))/A000110(n)`
-/

namespace A192986.P11487340235558542849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A005001 n) (A292935 n) : ℚ) / (A000110 n : ℚ)

end

end A192986.P11487340235558542849

/-!
# A192987: Denominator of Sum_{i=0..n-1} B(i)/B(n), where B(i) = A000110(i) are the Bell numbers.

The programs for A192987, there is no canonical definition to state claims against.
-/

/-! ## A192987.P16195477158861377418

`A000110(n)/gcd(A000110(n), A005001(n))`
-/

namespace A192987.P16195477158861377418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000110 n : ℚ) / (Int.gcd (A000110 n) (A005001 n) : ℚ)

end

end A192987.P16195477158861377418

/-! ## A192987.P2938505494549590881

`A356168(A000110(n))`
-/

namespace A192987.P2938505494549590881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356168 (A000110 n).toNat

end

end A192987.P2938505494549590881

/-!
# A192988: Smallest number whose representation requires n pentagonal numbers with greedy algorithm.

The programs for A192988, the canonical program `A192988.P9105911531517081517` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192988 has offset 1).

The definition of A192988 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192988.P9105911531517081517

`ceil(a(n-1)/3)*(3*ceil(a(n-1)/3)-1)/2+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192988

/-- `ceil(a(n-1)/3)*(3*ceil(a(n-1)/3)-1)/2+a(n-1)` -/
def P9105911531517081517.Spec : Prop :=
  ∀ n, P9105911531517081517.a n = (A192988 (n + 1) : ℚ)

end A192988

/-!
# A192989: Expansion of e.g.f.: exp((1+x)^3 - 1).

The programs for A192989, there is no canonical definition to state claims against.
-/

/-! ## A192989.P15873895879081086130

`A294042(∑[n+3]+n+3)`
-/

namespace A192989.P15873895879081086130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A192989.P15873895879081086130

/-! ## A192989.P16557201677997520963

`record[A294042(abs(A046691(n)))]`
-/

namespace A192989.P16557201677997520963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192989.P16557201677997520963

/-! ## A192989.P8985300674126930199

`record[A294042(A038722(A167499(n)))]`
-/

namespace A192989.P8985300674126930199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (A038722 (A167499 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192989.P8985300674126930199

/-! ## A192989.P15515067904686393789

`record[A294042(A001105(n)%A000124(n))]`
-/

namespace A192989.P15515067904686393789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294042 (Int.tmod (A001105 n) (A000124 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192989.P15515067904686393789

/-! ## A192989.P9572585305200121495

`record[C(A294042(n), A322280(n+2))]`
-/

namespace A192989.P9572585305200121495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A294042 n).toNat (A322280 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192989.P9572585305200121495

/-!
# A192990: Pyramid P(n, t, d) read by planes and rows, for 0 <= t+d <= n: number of ways n triples can sit in a row so that exactly t triples are together and exactly d triples are separated into a couple and a loner.

The programs for A192990, there is no canonical definition to state claims against.
-/

/-! ## A192990.P5303247121078075084

`A057577(n)%A128209(A000110(n))`
-/

namespace A192990.P5303247121078075084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057577 n) (A128209 (A000110 n).toNat)

end

end A192990.P5303247121078075084

/-! ## A192990.P8284830899962848937

`and(A046523(A296770(n)), A213228(n))`
-/

namespace A192990.P8284830899962848937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A046523 (A296770 n).toNat) (A213228 n)

end

end A192990.P8284830899962848937

/-! ## A192990.P12373307648916367522

`A116453(n+1)%A217282(p?[A346076(n)])`
-/

namespace A192990.P12373307648916367522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A116453 (n + 1)) (A217282 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat)

end

end A192990.P12373307648916367522

/-!
# A192991: Semiprimes times powers of 2.

The programs for A192991, the canonical program `A192991.P6454324773504590281` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192991 has offset 1).

The definition of A192991 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8293 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192991.P6454324773504590281

`eq[2, A087039((2*n-(n-1))/A006530(2*n-(n-1)))]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A192991

/-- `eq[2, A087039((2*n-(n-1))/A006530(2*n-(n-1)))]+1` -/
def P6454324773504590281.Spec : Prop :=
  ∀ n, (P6454324773504590281.a n : ℤ) = A192991 (n + 1)

theorem P6454324773504590281.correct : P6454324773504590281.Spec := by
  intro n
  simp only [A192991, Nat.add_sub_cancel]

end A192991

/-! ## A192991.P1115670244419470628

`eq[2, A087039(A052126(1+n))]+1`
-/

namespace A192991.P1115670244419470628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087039 (A052126 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A192991.P1115670244419470628

namespace A192991

/-- `eq[2, A087039(A052126(1+n))]+1` -/
def P1115670244419470628.Spec : Prop :=
  ∀ n, (P1115670244419470628.a n : ℤ) = A192991 (n + 1)

end A192991

/-! ## A192991.P14072198863020416889

`eq[1, val(A181821(n+1), 5)]+1`
-/

namespace A192991.P14072198863020416889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181821 (n + 1)).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A192991.P14072198863020416889

namespace A192991

/-- `eq[1, val(A181821(n+1), 5)]+1` -/
def P14072198863020416889.Spec : Prop :=
  ∀ n, (P14072198863020416889.a n : ℤ) = A192991 (n + 1)

end A192991

/-! ## A192991.P10296659337620616625

`eq[1, val(A181821(A028310(n)), 5)]`
-/

namespace A192991.P10296659337620616625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181821 (A028310 n).toNat).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192991.P10296659337620616625

namespace A192991

/-- `eq[1, val(A181821(A028310(n)), 5)]` -/
def P10296659337620616625.Spec : Prop :=
  ∀ n, (P10296659337620616625.a n : ℤ) = A192991 (n + 1)

end A192991

/-! ## A192991.P11724517945817024280

`A014681(eq[1, val(A181821(n+1), 5)])`
-/

namespace A192991.P11724517945817024280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181821 (n + 1)).toNat 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A192991.P11724517945817024280

namespace A192991

/-- `A014681(eq[1, val(A181821(n+1), 5)])` -/
def P11724517945817024280.Spec : Prop :=
  ∀ n, P11724517945817024280.a n = A192991 (n + 1)

end A192991

/-! ## A192991.P16934828989061911512

`1+A192992(n+1)`
-/

namespace A192991.P16934828989061911512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A192992 (n + 1)

end

end A192991.P16934828989061911512

namespace A192991

/-- `1+A192992(n+1)` -/
def P16934828989061911512.Spec : Prop :=
  ∀ n, P16934828989061911512.a n = A192991 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16934828989061911512.correct : P16934828989061911512.Spec := by
  intro n
  simp only [A192991, Nat.add_sub_cancel, A192991.P16934828989061911512.a, A192991.P6454324773504590281.f1, A192991.P6454324773504590281.f2, A192991.P6454324773504590281.a, A006530, A006530.P7497384957521200611.a, A087039, A087039.P14824364840686743514.a, A192992, A192992.P2079071965465918628.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A052126, A052126.P1944428405920482243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192991

/-! ## A192991.P3253121285285030749

`A014681(A192992(n+1))`
-/

namespace A192991.P3253121285285030749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A192992 (n + 1)).toNat

end

end A192991.P3253121285285030749

namespace A192991

/-- `A014681(A192992(n+1))` -/
def P3253121285285030749.Spec : Prop :=
  ∀ n, P3253121285285030749.a n = A192991 (n + 1)

end A192991

/-!
# A192992: Odd n > 1 such that n+1 is a semiprime times a power of two.

The programs for A192992, the canonical program `A192992.P2079071965465918628` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192992 has offset 1).

The definition of A192992 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A192991, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A192992.P2079071965465918628

`A192991(n+1)-1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A192992

/-- `A192991(n+1)-1` -/
def P2079071965465918628.Spec : Prop :=
  ∀ n, P2079071965465918628.a n = A192992 (n + 1)

theorem P2079071965465918628.correct : P2079071965465918628.Spec := by
  intro n
  simp only [A192992, Nat.add_sub_cancel]

end A192992

/-! ## A192992.P11191444732515212598

`lt[3, A329647(3*(n+1))]`
-/

namespace A192992.P11191444732515212598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329647 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A192992.P11191444732515212598

namespace A192992

/-- `lt[3, A329647(3*(n+1))]` -/
def P11191444732515212598.Spec : Prop :=
  ∀ n, (P11191444732515212598.a n : ℤ) = A192992 (n + 1)

end A192992

/-! ## A192992.P199079400415200867

`eq[1, val(A181821(1+n), 5)]`
-/

namespace A192992.P199079400415200867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181821 (1 + n)).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192992.P199079400415200867

namespace A192992

/-- `eq[1, val(A181821(1+n), 5)]` -/
def P199079400415200867.Spec : Prop :=
  ∀ n, (P199079400415200867.a n : ℤ) = A192992 (n + 1)

end A192992

/-! ## A192992.P4107434481354420849

`lt[A001222(n+1)%3, val(n+1, 2)]`
-/

namespace A192992.P4107434481354420849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001222 (n + 1)) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A192992.P4107434481354420849

namespace A192992

/-- `lt[A001222(n+1)%3, val(n+1, 2)]` -/
def P4107434481354420849.Spec : Prop :=
  ∀ n, (P4107434481354420849.a n : ℤ) = A192992 (n + 1)

end A192992

/-! ## A192992.P12658939680874208604

`lt[xor(3, A087436(n+1)+1), val(n+1, 2)]`
-/

namespace A192992.P12658939680874208604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A087436 (n + 1) + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A192992.P12658939680874208604

namespace A192992

/-- `lt[xor(3, A087436(n+1)+1), val(n+1, 2)]` -/
def P12658939680874208604.Spec : Prop :=
  ∀ n, (P12658939680874208604.a n : ℤ) = A192992 (n + 1)

end A192992

/-! ## A192992.P11654214951340092026

`A014681(A192991(n+1))`
-/

namespace A192992.P11654214951340092026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A192991 (n + 1)).toNat

end

end A192992.P11654214951340092026

namespace A192992

/-- `A014681(A192991(n+1))` -/
def P11654214951340092026.Spec : Prop :=
  ∀ n, P11654214951340092026.a n = A192992 (n + 1)

end A192992

/-! ## A192992.P10929644572202529986

`record[A192991(A133310(n))-1]`
-/

namespace A192992.P10929644572202529986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192991 (A133310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192992.P10929644572202529986

namespace A192992

/-- `record[A192991(A133310(n))-1]` -/
def P10929644572202529986.Spec : Prop :=
  ∀ n, P10929644572202529986.a n = A192992 (n + 1)

end A192992

/-! ## A192992.P14327522784544409397

`A023444(A192991(n+1)+1)`
-/

namespace A192992.P14327522784544409397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A192991 (n + 1) + 1).toNat

end

end A192992.P14327522784544409397

namespace A192992

/-- `A023444(A192991(n+1)+1)` -/
def P14327522784544409397.Spec : Prop :=
  ∀ n, P14327522784544409397.a n = A192992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14327522784544409397.correct : P14327522784544409397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192992] [A192992.P14327522784544409397.a, A192992.P2079071965465918628.a] [A023444, A023444.P8712163668128210297.a, A192991, A192991.P6454324773504590281.f1, A192991.P6454324773504590281.f2, A192991.P6454324773504590281.a, A006530, A006530.P7497384957521200611.a, A087039, A087039.P14824364840686743514.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A052126, A052126.P1944428405920482243.a]

end A192992

/-! ## A192992.P4293316924658609829

`A289207(A192991(n+1)+1)`
-/

namespace A192992.P4293316924658609829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A192991 (n + 1) + 1).toNat

end

end A192992.P4293316924658609829

namespace A192992

/-- `A289207(A192991(n+1)+1)` -/
def P4293316924658609829.Spec : Prop :=
  ∀ n, P4293316924658609829.a n = A192992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4293316924658609829.correct : P4293316924658609829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192992] [A192992.P4293316924658609829.a, A192992.P2079071965465918628.a] [A192991, A192991.P6454324773504590281.f1, A192991.P6454324773504590281.f2, A192991.P6454324773504590281.a, A289207, A289207.P330536298103613015.a, A006530, A006530.P7497384957521200611.a, A087039, A087039.P14824364840686743514.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A052126, A052126.P1944428405920482243.a]

end A192992

/-! ## A192992.P6548673979356990073

`eq[2, A087039(A052126(n+1))]`
-/

namespace A192992.P6548673979356990073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087039 (A052126 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A192992.P6548673979356990073

namespace A192992

/-- `eq[2, A087039(A052126(n+1))]` -/
def P6548673979356990073.Spec : Prop :=
  ∀ n, (P6548673979356990073.a n : ℤ) = A192992 (n + 1)

end A192992

/-!
# A192993: Numbers that are in more than one way the concatenation of the decimal representation of two nonzero squares.

The programs for A192993, there is no canonical definition to state claims against.
-/

/-! ## A192993.P13485983122458725306

`A038670(A387051(n))`
-/

namespace A192993.P13485983122458725306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038670 (A387051 n).toNat

end

end A192993.P13485983122458725306

/-!
# A192995: Number of n X n symmetric 0..1 arrays with each element equal to at least two horizontal or vertical neighbors and with new values 0..1 introduced in lower triangular row major order.

The programs for A192995, there is no canonical definition to state claims against.
-/

/-! ## A192995.P325616841587213766

`A192840(n+1)+A057427(n)`
-/

namespace A192995.P325616841587213766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192840 (n + 1) + A057427 n

end

end A192995.P325616841587213766

/-! ## A192995.P13436559703442037484

`A192840(n+1)+char[A083362(n)]`
-/

namespace A192995.P13436559703442037484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083362 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192840 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192995.P13436559703442037484

/-! ## A192995.P17196167013812948296

`A192840(n+1)+char[A242971(n)]`
-/

namespace A192995.P17196167013812948296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242971 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192840 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192995.P17196167013812948296

/-! ## A192995.P1221318584039687853

`A192840(n+1)+A040000(n)-1`
-/

namespace A192995.P1221318584039687853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192840 (n + 1) + A040000 n - 1

end

end A192995.P1221318584039687853

/-! ## A192995.P3908960749907091557

`A192840(n+1)+A004273(n)%2`
-/

namespace A192995.P3908960749907091557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192840 (n + 1) + Int.tmod (A004273 n) 2

end

end A192995.P3908960749907091557

/-!
# A192996: Number of n X n symmetric 0..2 arrays with each element equal to at least two horizontal or vertical neighbors and with new values 0..2 introduced in lower triangular row major order.

The programs for A192996, there is no canonical definition to state claims against.
-/

/-! ## A192996.P6862159937008287846

`ceil(A211050(n+1)/2)`
-/

namespace A192996.P6862159937008287846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A211050 (n + 1) : ℚ) / 2⌉

end

end A192996.P6862159937008287846

/-! ## A192996.P9856207010990908441

`round(A211050(n+1)/A040000(n))`
-/

namespace A192996.P9856207010990908441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A211050 (n + 1) : ℚ) / (A040000 n : ℚ))

end

end A192996.P9856207010990908441

/-! ## A192996.P3659660057262092131

`(A211050(n+1)+A057427(n))/2`
-/

namespace A192996.P3659660057262092131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211050 (n + 1) + A057427 n : ℚ) / 2

end

end A192996.P3659660057262092131

/-! ## A192996.P3221127141457123724

`(A211050(n+1)-A057428(n))/2`
-/

namespace A192996.P3221127141457123724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211050 (n + 1) - A057428 n : ℚ) / 2

end

end A192996.P3221127141457123724

/-! ## A192996.P13365365091296469786

`(A211050(n+1)+A001221(A000961(n+1)))/2`
-/

namespace A192996.P13365365091296469786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211050 (n + 1) + A001221 (A000961 (n + 1)).toNat : ℚ) / 2

end

end A192996.P13365365091296469786

/-!
# A192997: Number of n X n symmetric 0..3 arrays with each element equal to at least two horizontal or vertical neighbors and with new values 0..3 introduced in lower triangular row major order.

The programs for A192997, there is no canonical definition to state claims against.
-/

/-! ## A192997.P86101261914505896

`A192996(n+1)+A192842(n+1)`
-/

namespace A192997.P86101261914505896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192996 (n + 1) + A192842 (n + 1)

end

end A192997.P86101261914505896

/-! ## A192997.P11449401059935804551

`A192842(n+1)+ceil(A211050(n+1)/2)`
-/

namespace A192997.P11449401059935804551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192842 (n + 1) + ⌈(A211050 (n + 1) : ℚ) / 2⌉

end

end A192997.P11449401059935804551

/-! ## A192997.P1478265721204908553

`A192842(n+1)+round(A211050(n+1)/A040000(n))`
-/

namespace A192997.P1478265721204908553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192842 (n + 1) + SequenceMachineLib.roundAway ((A211050 (n + 1) : ℚ) / (A040000 n : ℚ))

end

end A192997.P1478265721204908553

/-! ## A192997.P10136505435443801265

`A192842(n+1)+(A211050(n+1)+A057427(n))/2`
-/

namespace A192997.P10136505435443801265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192842 (n + 1) : ℚ) + (A211050 (n + 1) + A057427 n : ℚ) / 2

end

end A192997.P10136505435443801265

/-! ## A192997.P863694465660654150

`A192998(n+1)-A192843(n+1)`
-/

namespace A192997.P863694465660654150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192998 (n + 1) - A192843 (n + 1)

end

end A192997.P863694465660654150

/-!
# A192998: Number of n X n symmetric 0..4 arrays with each element equal to at least two horizontal or vertical neighbors and with new values 0..4 introduced in lower triangular row major order.

The programs for A192998, there is no canonical definition to state claims against.
-/

/-! ## A192998.P3842077587766815350

`A192997(n+1)+A192843(n+1)`
-/

namespace A192998.P3842077587766815350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192997 (n + 1) + A192843 (n + 1)

end

end A192998.P3842077587766815350

/-! ## A192998.P2391812201683187942

`A192999(n+1)-A192844(n+1)`
-/

namespace A192998.P2391812201683187942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192999 (n + 1) - A192844 (n + 1)

end

end A192998.P2391812201683187942

/-! ## A192998.P6123838341019074460

`A192842(n+1)+A192996(n+1)+A192843(n+1)`
-/

namespace A192998.P6123838341019074460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192842 (n + 1) + (A192996 (n + 1) + A192843 (n + 1))

end

end A192998.P6123838341019074460

/-! ## A192998.P14328474884453296005

`A192843(n+1)+A192842(n+1)+ceil(A211050(n+1)/2)`
-/

namespace A192998.P14328474884453296005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192843 (n + 1) + (A192842 (n + 1) + ⌈(A211050 (n + 1) : ℚ) / 2⌉)

end

end A192998.P14328474884453296005

/-! ## A192998.P15299056689058221934

`A192843(n+1)+A192842(n+1)+(A211050(n+1)+A057427(n))/2`
-/

namespace A192998.P15299056689058221934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192843 (n + 1) + A192842 (n + 1) : ℚ) + (A211050 (n + 1) + A057427 n : ℚ) / 2

end

end A192998.P15299056689058221934

/-!
# A192999: Number of n X n symmetric 0..5 arrays with each element equal to at least two horizontal or vertical neighbors and with new values 0..5 introduced in lower triangular row major order.

The programs for A192999, there is no canonical definition to state claims against.
-/

/-! ## A192999.P13602187407854727487

`A192998(n+1)+A192844(n+1)`
-/

namespace A192999.P13602187407854727487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192998 (n + 1) + A192844 (n + 1)

end

end A192999.P13602187407854727487

/-! ## A192999.P2986627874119247025

`A192844(n+1)+A192997(n+1)+A192843(n+1)`
-/

namespace A192999.P2986627874119247025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192844 (n + 1) + (A192997 (n + 1) + A192843 (n + 1))

end

end A192999.P2986627874119247025

/-! ## A192999.P14377632197010052960

`A192844(n+1)+A192842(n+1)+A192996(n+1)+A192843(n+1)`
-/

namespace A192999.P14377632197010052960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192844 (n + 1) + (A192842 (n + 1) + (A192996 (n + 1) + A192843 (n + 1)))

end

end A192999.P14377632197010052960

