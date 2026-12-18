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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A119301: Triangle read by rows: T(n,k) = binomial(3*n-k,n-k).

The programs for A119301, the canonical program `A119301.P12632438556985540727` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119301 has offset 0).

The definition of A119301 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(3*row(n)-col(n), row(n)-col(n))` (program `A119301.P12632438556985540727`, by `A119301.P12632438556985540727.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119301.P12632438556985540727

`C(3*row(n)-col(n), row(n)-col(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119301

/-- `C(3*row(n)-col(n), row(n)-col(n))` -/
def P12632438556985540727.Spec : Prop :=
  ∀ n, (P12632438556985540727.a n : ℤ) = A119301 n

theorem P12632438556985540727.correct : P12632438556985540727.Spec := by
  intro n
  simp only [A119301]

end A119301

/-! ## A119301.P2252977505407981584

`C(A131894(n+1), A025581(n))`
-/

namespace A119301.P2252977505407981584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A131894 (n + 1)).toNat (A025581 n).toNat

end

end A119301.P2252977505407981584

namespace A119301

/-- `C(A131894(n+1), A025581(n))` -/
def P2252977505407981584.Spec : Prop :=
  ∀ n, (P2252977505407981584.a n : ℤ) = A119301 n

end A119301

/-! ## A119301.P15196473536642206749

`A046899(A292564(A114327(n)+n))`
-/

namespace A119301.P15196473536642206749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 (A292564 (A114327 n + (n : ℤ)).toNat).toNat

end

end A119301.P15196473536642206749

namespace A119301

/-- `A046899(A292564(A114327(n)+n))` -/
def P15196473536642206749.Spec : Prop :=
  ∀ n, P15196473536642206749.a n = A119301 n

end A119301

/-! ## A119301.P15103021191686009873

`A092392(record[xor(1, n)+round(sqrt(n+1))²]-(n-C(∑[char[∑[n+1]]], 2)+2))`
-/

namespace A119301.P15103021191686009873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2 : ℤ) + 2)).toNat

end

end A119301.P15103021191686009873

namespace A119301

/-- `A092392(record[xor(1, n)+round(sqrt(n+1))²]-(n-C(∑[char[∑[n+1]]], 2)+2))` -/
def P15103021191686009873.Spec : Prop :=
  ∀ n, P15103021191686009873.a n = A119301 n

end A119301

/-! ## A119301.P7886572412934475030

`A054142(A245300(A061579(n)))`
-/

namespace A119301.P7886572412934475030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054142 (A245300 (A061579 n).toNat).toNat

end

end A119301.P7886572412934475030

namespace A119301

/-- `A054142(A245300(A061579(n)))` -/
def P7886572412934475030.Spec : Prop :=
  ∀ n, P7886572412934475030.a n = A119301 n

end A119301

/-! ## A119301.P759102320900855964

`A100100(∑[char[∑[n]]]²+C(comp[∑[n]]-n, 2)+n)`
-/

namespace A119301.P759102320900855964
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100100 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n))

end

end A119301.P759102320900855964

namespace A119301

/-- `A100100(∑[char[∑[n]]]²+C(comp[∑[n]]-n, 2)+n)` -/
def P759102320900855964.Spec : Prop :=
  ∀ n, P759102320900855964.a n = A119301 n

end A119301

/-! ## A119301.P13834143138970634966

`A349727(A292565(n+1))`
-/

namespace A119301.P13834143138970634966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349727 (A292565 (n + 1)).toNat

end

end A119301.P13834143138970634966

namespace A119301

/-- `A349727(A292565(n+1))` -/
def P13834143138970634966.Spec : Prop :=
  ∀ n, P13834143138970634966.a n = A119301 n

end A119301

/-! ## A119301.P13155293446445967918

`A264772(A245300(n)+A002262(n))`
-/

namespace A119301.P13155293446445967918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264772 (A245300 n + A002262 n).toNat

end

end A119301.P13155293446445967918

namespace A119301

/-- `A264772(A245300(n)+A002262(n))` -/
def P13155293446445967918.Spec : Prop :=
  ∀ n, P13155293446445967918.a n = A119301 n

end A119301

/-!
# A119303: Expansion of (1 - 3x)/(1 - x + 2x^2 - x^3).

The programs for A119303, the canonical program `A119303.P2044450058520417188` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119303 has offset 0).

The definition of A119303 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x)/(1-x+2x^2-x^3))` (program `A119303.P2044450058520417188`, by `A119303.P2044450058520417188.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119303.P2044450058520417188

`ogf((1-3x)/(1-x+2x^2-x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119303

/-- `ogf((1-3x)/(1-x+2x^2-x^3))` -/
def P2044450058520417188.Spec : Prop :=
  ∀ n, P2044450058520417188.a n = A119303 n

theorem P2044450058520417188.correct : P2044450058520417188.Spec := by
  intro n
  simp only [A119303]

end A119303

/-! ## A119303.P16273093180995537427

`a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=-2, a(2)=-4`
-/

namespace A119303.P16273093180995537427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, -4] fun n a =>
  a (n - 1) - 2 * a (n - 2) + a (n - 3)

end

end A119303.P16273093180995537427

namespace A119303

/-- `a(n-1)-2*a(n-2)+a(n-3)` -/
def P16273093180995537427.Spec : Prop :=
  ∀ n, P16273093180995537427.a n = A119303 n

/-- Found by the tactic `generating_function`. -/
theorem P16273093180995537427.correct : P16273093180995537427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119303, Nat.add_sub_cancel, A119303.P16273093180995537427.a, A119303.P2044450058520417188.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A119303

/-! ## A119303.P681771293883388764

`a(n-4)-(a(n-2)+a(n-3))` with `a(0)=1, a(1)=-2, a(2)=-4, a(3)=1`
-/

namespace A119303.P681771293883388764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, -4, 1] fun n a =>
  a (n - 4) - (a (n - 2) + a (n - 3))

end

end A119303.P681771293883388764

namespace A119303

/-- `a(n-4)-(a(n-2)+a(n-3))` -/
def P681771293883388764.Spec : Prop :=
  ∀ n, P681771293883388764.a n = A119303 n

/-- Found by the tactic `generating_function`. -/
theorem P681771293883388764.correct : P681771293883388764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119303, Nat.add_sub_cancel, A119303.P681771293883388764.a, A119303.P2044450058520417188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119303

/-! ## A119303.P6782466869040300417

`a(n-4)-a(n-2)-a(n-3)` with `a(0)=1, a(1)=-2, a(2)=-4, a(3)=1`
-/

namespace A119303.P6782466869040300417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, -4, 1] fun n a =>
  a (n - 4) - a (n - 2) - a (n - 3)

end

end A119303.P6782466869040300417

namespace A119303

/-- `a(n-4)-a(n-2)-a(n-3)` -/
def P6782466869040300417.Spec : Prop :=
  ∀ n, P6782466869040300417.a n = A119303 n

/-- Found by the tactic `generating_function`. -/
theorem P6782466869040300417.correct : P6782466869040300417.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119303, Nat.add_sub_cancel, A119303.P6782466869040300417.a, A119303.P2044450058520417188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119303

/-! ## A119303.P12589450734421445880

`A078712(Δ[n²])`
-/

namespace A119303.P12589450734421445880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078712 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A119303.P12589450734421445880

namespace A119303

/-- `A078712(Δ[n²])` -/
def P12589450734421445880.Spec : Prop :=
  ∀ n, P12589450734421445880.a n = A119303 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12589450734421445880.correct : P12589450734421445880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A119303] [A119303.P12589450734421445880.f1, A119303.P12589450734421445880.a, A119303.P2044450058520417188.a] [A078712, A078712.P12805588641227863902.a]

end A119303

/-! ## A119303.P2163529586452664995

`A077954(n+1)-A166117(n)`
-/

namespace A119303.P2163529586452664995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077954 (n + 1) - A166117 n

end

end A119303.P2163529586452664995

namespace A119303

/-- `A077954(n+1)-A166117(n)` -/
def P2163529586452664995.Spec : Prop :=
  ∀ n, P2163529586452664995.a n = A119303 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2163529586452664995.correct : P2163529586452664995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119303, Nat.add_sub_cancel, A119303.P2163529586452664995.a, A119303.P2044450058520417188.a, A077954, A077954.P4046842851712022795.a, A166117, A166117.P9360193813016274329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3] [1, -1, 2, -1] [1] [1, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -1, 2, -1] [1] [1, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119303

/-! ## A119303.P3252384989733606188

`2*A078013(2*n+1)-A247917(2*n+1)`
-/

namespace A119303.P3252384989733606188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078013 (2 * n + 1) - A247917 (2 * n + 1)

end

end A119303.P3252384989733606188

namespace A119303

/-- `2*A078013(2*n+1)-A247917(2*n+1)` -/
def P3252384989733606188.Spec : Prop :=
  ∀ n, P3252384989733606188.a n = A119303 n

end A119303

/-! ## A119303.P1964716848982142252

`A078019(n)+A078019(n)-A166117(n+1)`
-/

namespace A119303.P1964716848982142252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078019 n + (A078019 n - A166117 (n + 1))

end

end A119303.P1964716848982142252

namespace A119303

/-- `A078019(n)+A078019(n)-A166117(n+1)` -/
def P1964716848982142252.Spec : Prop :=
  ∀ n, P1964716848982142252.a n = A119303 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1964716848982142252.correct : P1964716848982142252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119303, Nat.add_sub_cancel, A119303.P1964716848982142252.a, A119303.P2044450058520417188.a, A078019, A078019.P15369969717425726583.a, A166117, A166117.P9360193813016274329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3] [1, -1, 2, -1] [1] [1, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -1, 2, -1] [1] [1, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119303

/-! ## A119303.P12908246504373538310

`∑[-A078712(A005843(n+1))]`
-/

namespace A119303.P12908246504373538310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A078712 (A005843 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119303.P12908246504373538310

namespace A119303

/-- `∑[-A078712(A005843(n+1))]` -/
def P12908246504373538310.Spec : Prop :=
  ∀ n, P12908246504373538310.a n = A119303 n

end A119303

/-! ## A119303.P575171318130678215

`A001945(2*n+1)-A001608(2*n+1)`
-/

namespace A119303.P575171318130678215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001945 (2 * n + 1) - A001608 (2 * n + 1)

end

end A119303.P575171318130678215

namespace A119303

/-- `A001945(2*n+1)-A001608(2*n+1)` -/
def P575171318130678215.Spec : Prop :=
  ∀ n, P575171318130678215.a n = A119303 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P575171318130678215.correct : P575171318130678215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A119303] [A119303.P575171318130678215.a, A119303.P2044450058520417188.a] [A001608, A001608.P2790496269249641655.a, A001945, A001945.P17638672492670160984.a, A078712, A078712.P12805588641227863902.a]

end A119303

/-!
# A119304: Triangle read by rows: T(n,k) = binomial(4n-k,n-k), 0 <= k <= n.

The programs for A119304, the canonical program `A119304.P8339424477527890010` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119304 has offset 0).

The definition of A119304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(4*row(n)-col(n), row(n)-col(n))` (program `A119304.P8339424477527890010`, by `A119304.P8339424477527890010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119304.P8339424477527890010

`C(4*row(n)-col(n), row(n)-col(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119304

/-- `C(4*row(n)-col(n), row(n)-col(n))` -/
def P8339424477527890010.Spec : Prop :=
  ∀ n, (P8339424477527890010.a n : ℤ) = A119304 n

theorem P8339424477527890010.correct : P8339424477527890010.Spec := by
  intro n
  simp only [A119304]

end A119304

/-! ## A119304.P4956205213881672858

`C(A294317(A292564(n)), A025581(n))`
-/

namespace A119304.P4956205213881672858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A294317 (A292564 n).toNat).toNat (A025581 n).toNat

end

end A119304.P4956205213881672858

namespace A119304

/-- `C(A294317(A292564(n)), A025581(n))` -/
def P4956205213881672858.Spec : Prop :=
  ∀ n, (P4956205213881672858.a n : ℤ) = A119304 n

end A119304

/-! ## A119304.P15704056475443344984

`C(A131873(1+n), A025581(n))`
-/

namespace A119304.P15704056475443344984
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A131873 (1 + n)).toNat (A025581 n).toNat

end

end A119304.P15704056475443344984

namespace A119304

/-- `C(A131873(1+n), A025581(n))` -/
def P15704056475443344984.Spec : Prop :=
  ∀ n, (P15704056475443344984.a n : ℤ) = A119304 n

end A119304

/-!
# A119306: Expansion of (1-4*x)/(1-x*(1-x)^3).

The programs for A119306, the canonical program `A119306.P886598184993855997` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119306 has offset 0).

The definition of A119306 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x)/(1-x+3x^2-3x^3+x^4))` (program `A119306.P886598184993855997`, by `A119306.P886598184993855997.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119306.P886598184993855997

`ogf((1-4x)/(1-x+3x^2-3x^3+x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119306

/-- `ogf((1-4x)/(1-x+3x^2-3x^3+x^4))` -/
def P886598184993855997.Spec : Prop :=
  ∀ n, P886598184993855997.a n = A119306 n

theorem P886598184993855997.correct : P886598184993855997.Spec := by
  intro n
  simp only [A119306]

end A119306

/-! ## A119306.P12763434152700857760

`a(n-1)-3*a(n-2)+3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=-3, a(2)=-6, a(3)=6`
-/

namespace A119306.P12763434152700857760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3, -6, 6] fun n a =>
  a (n - 1) - 3 * a (n - 2) + 3 * a (n - 3) - a (n - 4)

end

end A119306.P12763434152700857760

namespace A119306

/-- `a(n-1)-3*a(n-2)+3*a(n-3)-a(n-4)` -/
def P12763434152700857760.Spec : Prop :=
  ∀ n, P12763434152700857760.a n = A119306 n

/-- Found by the tactic `generating_function`. -/
theorem P12763434152700857760.correct : P12763434152700857760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119306, Nat.add_sub_cancel, A119306.P12763434152700857760.a, A119306.P886598184993855997.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119306

/-!
# A119307: Triangle read by rows: T(n, k) = Sum_{j=0..n} C(j, k)*C(j, n - k).

The programs for A119307, there is no canonical definition to state claims against.
-/

/-! ## A119307.P6190881095010099801

`A342438(A180959(n))`
-/

namespace A119307.P6190881095010099801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342438 (A180959 n).toNat

end

end A119307.P6190881095010099801

/-! ## A119307.P1514292505570969764

`A120067(A132787(n+1))`
-/

namespace A119307.P1514292505570969764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120067 (A132787 (n + 1)).toNat

end

end A119307.P1514292505570969764

/-! ## A119307.P14080527600836161539

`A089657(A181370(n+1))`
-/

namespace A119307.P14080527600836161539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089657 (A181370 (n + 1)).toNat

end

end A119307.P14080527600836161539

/-! ## A119307.P8601755765671392440

`A100862(n)+A035062(A100862(n))`
-/

namespace A119307.P8601755765671392440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100862 n + A035062 (A100862 n).toNat

end

end A119307.P8601755765671392440

/-!
# A119308: Triangle for first differences of Catalan numbers.

The programs for A119308, there is no canonical definition to state claims against.
-/

/-! ## A119308.P3369368498575466722

`A108838(2+n)-A001263(n+1)`
-/

namespace A119308.P3369368498575466722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108838 (2 + n) - A001263 (n + 1)

end

end A119308.P3369368498575466722

/-! ## A119308.P4629570849270118969

`A108838(n+2)-A090181(A014132(n+1))`
-/

namespace A119308.P4629570849270118969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108838 (n + 2) - A090181 (A014132 (n + 1)).toNat

end

end A119308.P4629570849270118969

/-! ## A119308.P4214812329956572577

`A108838(n+2)+A014473(n)-A132789(n+1)`
-/

namespace A119308.P4214812329956572577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108838 (n + 2) + (A014473 n - A132789 (n + 1))

end

end A119308.P4214812329956572577

/-! ## A119308.P9402142288399980235

`A108838(n+2)-A103371(n)/A004736(n+1)`
-/

namespace A119308.P9402142288399980235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) : ℚ) - (A103371 n : ℚ) / (A004736 (n + 1) : ℚ)

end

end A119308.P9402142288399980235

/-! ## A119308.P7905532448339615409

`A108838(n+2)-A132813(n)/A002260(n+1)`
-/

namespace A119308.P7905532448339615409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) : ℚ) - (A132813 n : ℚ) / (A002260 (n + 1) : ℚ)

end

end A119308.P7905532448339615409

/-! ## A119308.P4473102688210298630

`A108838(n+2)-A114656(n+1)/A130321(n)`
-/

namespace A119308.P4473102688210298630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) : ℚ) - (A114656 (n + 1) : ℚ) / (A130321 n : ℚ)

end

end A119308.P4473102688210298630

/-! ## A119308.P9947893673429658712

`A108838(n+2)-gcd(A155537(n+1), A174124(n))`
-/

namespace A119308.P9947893673429658712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108838 (n + 2) - (Int.gcd (A155537 (n + 1)) (A174124 n) : ℤ)

end

end A119308.P9947893673429658712

/-! ## A119308.P8980922131653784733

`A108838(n+2)-A132812(n+1)/A002024(n+1)`
-/

namespace A119308.P8980922131653784733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) : ℚ) - (A132812 (n + 1) : ℚ) / (A002024 (n + 1) : ℚ)

end

end A119308.P8980922131653784733

/-! ## A119308.P10095737280315598076

`A108838(n+2)-sqrt(A174158(n+1))`
-/

namespace A119308.P10095737280315598076
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) : ℝ) - Real.sqrt (A174158 (n + 1) : ℝ)

end

end A119308.P10095737280315598076

/-! ## A119308.P1202549957533017101

`A108838(n+2)-gcd(A114656(n+1), A174346(n+1))`
-/

namespace A119308.P1202549957533017101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108838 (n + 2) - (Int.gcd (A114656 (n + 1)) (A174346 (n + 1)) : ℤ)

end

end A119308.P1202549957533017101

/-!
# A119309: a(n) = binomial(2*n,n) * 6^n.

The programs for A119309, the canonical program `A119309.P9691047403375510349` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119309 has offset 0).

The definition of A119309 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*n, n)*6^n` (program `A119309.P9691047403375510349`, by `A119309.P9691047403375510349.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119309.P9691047403375510349

`C(2*n, n)*6^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119309

/-- `C(2*n, n)*6^n` -/
def P9691047403375510349.Spec : Prop :=
  ∀ n, (P9691047403375510349.a n : ℤ) = A119309 n

theorem P9691047403375510349.correct : P9691047403375510349.Spec := by
  intro n
  simp only [A119309]

end A119309

/-! ## A119309.P5415247906500526611

`2^n*A098658(n)`
-/

namespace A119309.P5415247906500526611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A098658 n

end

end A119309.P5415247906500526611

namespace A119309

/-- `2^n*A098658(n)` -/
def P5415247906500526611.Spec : Prop :=
  ∀ n, P5415247906500526611.a n = A119309 n

end A119309

/-! ## A119309.P12848153866635789657

`3^n*A059304(n)`
-/

namespace A119309.P12848153866635789657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A059304 n

end

end A119309.P12848153866635789657

namespace A119309

/-- `3^n*A059304(n)` -/
def P12848153866635789657.Spec : Prop :=
  ∀ n, P12848153866635789657.a n = A119309 n

end A119309

/-! ## A119309.P6077086979516396839

`6^n*A000984(n)`
-/

namespace A119309.P6077086979516396839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℤ) * A000984 n

end

end A119309.P6077086979516396839

namespace A119309

/-- `6^n*A000984(n)` -/
def P6077086979516396839.Spec : Prop :=
  ∀ n, P6077086979516396839.a n = A119309 n

/-- Found by the tactic `unfold_references`. -/
theorem P6077086979516396839.correct : P6077086979516396839.Spec := by
  intro n
  simp only [A119309, Nat.add_sub_cancel, A119309.P6077086979516396839.a, A119309.P9691047403375510349.a, A000984, A000984.P7946844122574426130.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A119309

/-! ## A119309.P7120868110075847692

`6*(4-2/n)*a(n-1)` with `a(0)=1`
-/

namespace A119309.P7120868110075847692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  6 * ((4 - 2 / (n : ℚ)) * a (n - 1))

end

end A119309.P7120868110075847692

namespace A119309

/-- `6*(4-2/n)*a(n-1)` -/
def P7120868110075847692.Spec : Prop :=
  ∀ n, P7120868110075847692.a n = (A119309 n : ℚ)

end A119309

/-! ## A119309.P15427130262791153626

`6*2*(2-n^(-1))*a(n-1)` with `a(0)=1`
-/

namespace A119309.P15427130262791153626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  6 * (2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * a (n - 1)))

end

end A119309.P15427130262791153626

namespace A119309

/-- `6*2*(2-n^(-1))*a(n-1)` -/
def P15427130262791153626.Spec : Prop :=
  ∀ n, P15427130262791153626.a n = (A119309 n : ℚ)

end A119309

/-! ## A119309.P14786931540037767020

`(n+1)*A156128(n)`
-/

namespace A119309.P14786931540037767020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A156128 n

end

end A119309.P14786931540037767020

namespace A119309

/-- `(n+1)*A156128(n)` -/
def P14786931540037767020.Spec : Prop :=
  ∀ n, P14786931540037767020.a n = A119309 n

end A119309

/-! ## A119309.P7805203157490921002

`(n+1)*6^n*A000108(n)`
-/

namespace A119309.P7805203157490921002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((6 ^ n : ℤ) * A000108 n)

end

end A119309.P7805203157490921002

namespace A119309

/-- `(n+1)*6^n*A000108(n)` -/
def P7805203157490921002.Spec : Prop :=
  ∀ n, P7805203157490921002.a n = A119309 n

end A119309

/-! ## A119309.P2901856895531130163

`A000108(n)*A053469(n+1)`
-/

namespace A119309.P2901856895531130163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A053469 (n + 1)

end

end A119309.P2901856895531130163

namespace A119309

/-- `A000108(n)*A053469(n+1)` -/
def P2901856895531130163.Spec : Prop :=
  ∀ n, P2901856895531130163.a n = A119309 n

end A119309

/-! ## A119309.P14454947154917095041

`A000079(n)*A103978(2*n)`
-/

namespace A119309.P14454947154917095041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A103978 (2 * n)

end

end A119309.P14454947154917095041

namespace A119309

/-- `A000079(n)*A103978(2*n)` -/
def P14454947154917095041.Spec : Prop :=
  ∀ n, P14454947154917095041.a n = A119309 n

end A119309

/-!
# A119310: Alphabetical value of n in its Roman numerals-based representation.

The programs for A119310, there is no canonical definition to state claims against.
-/

/-! ## A119310.P17638267698992025179

`∑{digits}[A061493(1+n), A285511(A003587(#))]`
-/

namespace A119310.P17638267698992025179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A285511 (A003587 x).toNat).sum

end

end A119310.P17638267698992025179

/-!
# A119311: Smallest number having at least n divisors and a prime power as n-th divisor.

The programs for A119311, there is no canonical definition to state claims against.
-/

/-! ## A119311.P3453717229060525242

`fo[A222084(n+1)-1]+1`
-/

namespace A119311.P3453717229060525242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222084 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A119311.P3453717229060525242

/-!
# A119312: Smallest number having at least n divisors and a squarefree n-th divisor.

The programs for A119312, there is no canonical definition to state claims against.
-/

/-! ## A119312.P7081223092000014844

`A007947(A214799(n+1))*A272084(n+1)`
-/

namespace A119312.P7081223092000014844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A214799 (n + 1)).toNat * A272084 (n + 1)

end

end A119312.P7081223092000014844

/-! ## A119312.P9340311170187735054

`A109832(A023028(n+11)-A058294(n+1))`
-/

namespace A119312.P9340311170187735054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109832 (A023028 (n + 11) - A058294 (n + 1)).toNat

end

end A119312.P9340311170187735054

/-! ## A119312.P9682657482773681709

`A225652(p?[A225633(3*n)])`
-/

namespace A119312.P9682657482773681709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225633 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225652 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A119312.P9682657482773681709

/-! ## A119312.P9771384024802568453

`A046523(A114492(n²+n))`
-/

namespace A119312.P9771384024802568453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A114492 (n ^ 2 + n)).toNat

end

end A119312.P9771384024802568453

/-! ## A119312.P5330402773358721776

`A100071(∑[char[A004198(((n+1)*(20-6*(n+1)+28*(n+1)²)+6*(n+1)%2)/48)]])`
-/

namespace A119312.P5330402773358721776
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004198 (SequenceMachineLib.roundAway (((n + 1 : ℤ) * (20 - (6 * (n + 1) : ℤ) + (28 * (n + 1) ^ 2 : ℤ)) + ((6 * ((n + 1) % 2) : ℕ) : ℤ) : ℚ) / 48)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100071 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119312.P5330402773358721776

/-!
# A119313: Numbers with a prime as third-smallest divisor.

The programs for A119313, the canonical program `A119313.P2499739147224313022` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119313 has offset 1).

The definition of A119313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119313.P7959677132843070609

`comp[A119314(1+n)-1]+1`
-/

namespace A119313.P7959677132843070609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A119313.P7959677132843070609

namespace A119313

/-- `comp[A119314(1+n)-1]+1` -/
def P7959677132843070609.Spec : Prop :=
  ∀ n, (P7959677132843070609.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P2499739147224313022

`∪[A080364(n+1), A397805(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A119313

/-- `∪[A080364(n+1), A397805(n+1)]` -/
def P2499739147224313022.Spec : Prop :=
  ∀ n, (P2499739147224313022.a n : ℤ) = A119313 (n + 1)

theorem P2499739147224313022.correct : P2499739147224313022.Spec := by
  intro n
  simp only [A119313, Nat.add_sub_cancel]

end A119313

/-! ## A119313.P4913103126713245578

`filter[A119316(1+n), A066247(#)]`
-/

namespace A119313.P4913103126713245578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A119313.P4913103126713245578

namespace A119313

/-- `filter[A119316(1+n), A066247(#)]` -/
def P4913103126713245578.Spec : Prop :=
  ∀ n, P4913103126713245578.a n = A119313 (n + 1)

end A119313

/-! ## A119313.P7195728019937565343

`filter[A119316(n+1), A202238(#)]`
-/

namespace A119313.P7195728019937565343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A119313.P7195728019937565343

namespace A119313

/-- `filter[A119316(n+1), A202238(#)]` -/
def P7195728019937565343.Spec : Prop :=
  ∀ n, P7195728019937565343.a n = A119313 (n + 1)

end A119313

/-! ## A119313.P10681408033772592602

`filter[A119316(n+2), A005171(#)]`
-/

namespace A119313.P10681408033772592602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A119313.P10681408033772592602

namespace A119313

/-- `filter[A119316(n+2), A005171(#)]` -/
def P10681408033772592602.Spec : Prop :=
  ∀ n, P10681408033772592602.a n = A119313 (n + 1)

end A119313

/-! ## A119313.P5400188962222550297

`∩[A002808(n+1), A119316(n+1)]`
-/

namespace A119313.P5400188962222550297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P5400188962222550297

namespace A119313

/-- `∩[A002808(n+1), A119316(n+1)]` -/
def P5400188962222550297.Spec : Prop :=
  ∀ n, (P5400188962222550297.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P1706260195191159248

`∩[A024619(n+1), A119316(n+1)]`
-/

namespace A119313.P1706260195191159248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P1706260195191159248

namespace A119313

/-- `∩[A024619(n+1), A119316(n+1)]` -/
def P1706260195191159248.Spec : Prop :=
  ∀ n, (P1706260195191159248.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P11076496303067841663

`∩[A119316(n+1), A268388(n+1)]`
-/

namespace A119313.P11076496303067841663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268388 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P11076496303067841663

namespace A119313

/-- `∩[A119316(n+1), A268388(n+1)]` -/
def P11076496303067841663.Spec : Prop :=
  ∀ n, (P11076496303067841663.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P17285337762596780859

`∩[A080257(n+1), A119316(n+1)]`
-/

namespace A119313.P17285337762596780859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P17285337762596780859

namespace A119313

/-- `∩[A080257(n+1), A119316(n+1)]` -/
def P17285337762596780859.Spec : Prop :=
  ∀ n, (P17285337762596780859.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P3340842861678083614

`∩[A119316(n+1), A343311(n+1)]`
-/

namespace A119313.P3340842861678083614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P3340842861678083614

namespace A119313

/-- `∩[A119316(n+1), A343311(n+1)]` -/
def P3340842861678083614.Spec : Prop :=
  ∀ n, (P3340842861678083614.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P5821423844428102717

`filter[A119316(n+1), A143731(#)]`
-/

namespace A119313.P5821423844428102717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A119313.P5821423844428102717

namespace A119313

/-- `filter[A119316(n+1), A143731(#)]` -/
def P5821423844428102717.Spec : Prop :=
  ∀ n, P5821423844428102717.a n = A119313 (n + 1)

end A119313

/-! ## A119313.P17935303744908846869

`eq[0, A005171(A292269(n+1))]+1`
-/

namespace A119313.P17935303744908846869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A292269 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119313.P17935303744908846869

namespace A119313

/-- `eq[0, A005171(A292269(n+1))]+1` -/
def P17935303744908846869.Spec : Prop :=
  ∀ n, (P17935303744908846869.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P6088387016806400359

`eq[2, A000005(A292269(A028310(n)))]`
-/

namespace A119313.P6088387016806400359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A292269 (A028310 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119313.P6088387016806400359

namespace A119313

/-- `eq[2, A000005(A292269(A028310(n)))]` -/
def P6088387016806400359.Spec : Prop :=
  ∀ n, (P6088387016806400359.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P3645341858457210596

`∩[A119316(n+1), A348718(n+1)]`
-/

namespace A119313.P3645341858457210596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348718 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P3645341858457210596

namespace A119313

/-- `∩[A119316(n+1), A348718(n+1)]` -/
def P3645341858457210596.Spec : Prop :=
  ∀ n, (P3645341858457210596.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P5979391660226309836

`∩[A111774(n+1), A119316(n+1)]`
-/

namespace A119313.P5979391660226309836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119313.P5979391660226309836

namespace A119313

/-- `∩[A111774(n+1), A119316(n+1)]` -/
def P5979391660226309836.Spec : Prop :=
  ∀ n, (P5979391660226309836.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P7933339593009772463

`record[gcd(A027749(n+9), A136181(n+8))]`
-/

namespace A119313.P7933339593009772463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027749 (n + 9)) (A136181 (n + 8))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119313.P7933339593009772463

namespace A119313

/-- `record[gcd(A027749(n+9), A136181(n+8))]` -/
def P7933339593009772463.Spec : Prop :=
  ∀ n, (P7933339593009772463.a n : ℤ) = A119313 (n + 1)

end A119313

/-! ## A119313.P7695055991288036537

`eq[2, A001222(A292269(n+1)²)]+1`
-/

namespace A119313.P7695055991288036537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A292269 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119313.P7695055991288036537

namespace A119313

/-- `eq[2, A001222(A292269(n+1)²)]+1` -/
def P7695055991288036537.Spec : Prop :=
  ∀ n, (P7695055991288036537.a n : ℤ) = A119313 (n + 1)

end A119313

/-!
# A119314: Complement of A119313.

The programs for A119314, the canonical program `A119314.P15642922305793884357` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119314 has offset 1).

The definition of A119314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5049 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119314.P2255313536216965574

`∪[A000961(n+1), A119315(n+1)]`
-/

namespace A119314.P2255313536216965574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P2255313536216965574

namespace A119314

/-- `∪[A000961(n+1), A119315(n+1)]` -/
def P2255313536216965574.Spec : Prop :=
  ∀ n, (P2255313536216965574.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P3856254103368292025

`∪[A008578(n+1), A119315(n+1)]`
-/

namespace A119314.P3856254103368292025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P3856254103368292025

namespace A119314

/-- `∪[A008578(n+1), A119315(n+1)]` -/
def P3856254103368292025.Spec : Prop :=
  ∀ n, (P3856254103368292025.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P3415896996278324038

`∪[A033946(n+1), A119315(n+1)]`
-/

namespace A119314.P3415896996278324038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P3415896996278324038

namespace A119314

/-- `∪[A033946(n+1), A119315(n+1)]` -/
def P3415896996278324038.Spec : Prop :=
  ∀ n, (P3415896996278324038.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P4743332506792061801

`∪[A046022(n+1), A119315(n+1)]`
-/

namespace A119314.P4743332506792061801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P4743332506792061801

namespace A119314

/-- `∪[A046022(n+1), A119315(n+1)]` -/
def P4743332506792061801.Spec : Prop :=
  ∀ n, (P4743332506792061801.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P6270118295141212020

`∪[A067126(n+1), A119315(n+1)]`
-/

namespace A119314.P6270118295141212020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P6270118295141212020

namespace A119314

/-- `∪[A067126(n+1), A119315(n+1)]` -/
def P6270118295141212020.Spec : Prop :=
  ∀ n, (P6270118295141212020.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P12030215113884475110

`∪[A074583(n+1), A119315(n+1)]`
-/

namespace A119314.P12030215113884475110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P12030215113884475110

namespace A119314

/-- `∪[A074583(n+1), A119315(n+1)]` -/
def P12030215113884475110.Spec : Prop :=
  ∀ n, (P12030215113884475110.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P83786602411005789

`∪[A084400(n+1), A119315(n+1)]`
-/

namespace A119314.P83786602411005789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P83786602411005789

namespace A119314

/-- `∪[A084400(n+1), A119315(n+1)]` -/
def P83786602411005789.Spec : Prop :=
  ∀ n, (P83786602411005789.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P13564528182495137749

`∪[A115975(n+1), A119315(n+1)]`
-/

namespace A119314.P13564528182495137749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P13564528182495137749

namespace A119314

/-- `∪[A115975(n+1), A119315(n+1)]` -/
def P13564528182495137749.Spec : Prop :=
  ∀ n, (P13564528182495137749.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P12605102524604246251

`∪[A119315(n+1), A164336(n+1)]`
-/

namespace A119314.P12605102524604246251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P12605102524604246251

namespace A119314

/-- `∪[A119315(n+1), A164336(n+1)]` -/
def P12605102524604246251.Spec : Prop :=
  ∀ n, (P12605102524604246251.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P11283437931454187686

`∪[A119315(n+1), A166684(n+1)]`
-/

namespace A119314.P11283437931454187686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P11283437931454187686

namespace A119314

/-- `∪[A119315(n+1), A166684(n+1)]` -/
def P11283437931454187686.Spec : Prop :=
  ∀ n, (P11283437931454187686.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P4105689660203924898

`∪[A119315(n+1), A174090(n+1)]`
-/

namespace A119314.P4105689660203924898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P4105689660203924898

namespace A119314

/-- `∪[A119315(n+1), A174090(n+1)]` -/
def P4105689660203924898.Spec : Prop :=
  ∀ n, (P4105689660203924898.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P9671480387945052668

`∪[A119315(n+1), A235868(n+1)]`
-/

namespace A119314.P9671480387945052668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P9671480387945052668

namespace A119314

/-- `∪[A119315(n+1), A235868(n+1)]` -/
def P9671480387945052668.Spec : Prop :=
  ∀ n, (P9671480387945052668.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P16350840171154377403

`∪[A119315(n+1), A284696(n+1)]`
-/

namespace A119314.P16350840171154377403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P16350840171154377403

namespace A119314

/-- `∪[A119315(n+1), A284696(n+1)]` -/
def P16350840171154377403.Spec : Prop :=
  ∀ n, (P16350840171154377403.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P1815521253204172363

`∪[A119315(n+1), A375270(n+1)]`
-/

namespace A119314.P1815521253204172363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375270 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P1815521253204172363

namespace A119314

/-- `∪[A119315(n+1), A375270(n+1)]` -/
def P1815521253204172363.Spec : Prop :=
  ∀ n, (P1815521253204172363.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P1340896446621726237

`∪[record[A006530(n+1)], A119315(n+1)]`
-/

namespace A119314.P1340896446621726237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A119314.P1340896446621726237

namespace A119314

/-- `∪[record[A006530(n+1)], A119315(n+1)]` -/
def P1340896446621726237.Spec : Prop :=
  ∀ n, (P1340896446621726237.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P15642922305793884357

`comp[A119313(n+1)-1]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A119314

/-- `comp[A119313(n+1)-1]+1` -/
def P15642922305793884357.Spec : Prop :=
  ∀ n, (P15642922305793884357.a n : ℤ) = A119314 (n + 1)

theorem P15642922305793884357.correct : P15642922305793884357.Spec := by
  intro n
  simp only [A119314, Nat.add_sub_cancel]

end A119314

/-! ## A119314.P13469052081048616543

`eq[1, A005171(A292269(n+1))]+1`
-/

namespace A119314.P13469052081048616543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A292269 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119314.P13469052081048616543

namespace A119314

/-- `eq[1, A005171(A292269(n+1))]+1` -/
def P13469052081048616543.Spec : Prop :=
  ∀ n, (P13469052081048616543.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P16827974902041345747

`eq[char[A119313(n+1)], A000007(n)]`
-/

namespace A119314.P16827974902041345747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A119314.P16827974902041345747

namespace A119314

/-- `eq[char[A119313(n+1)], A000007(n)]` -/
def P16827974902041345747.Spec : Prop :=
  ∀ n, (P16827974902041345747.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P253707098859628613

`eq[char[A119313(n+1)], A000038(n)]`
-/

namespace A119314.P253707098859628613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A119314.P253707098859628613

namespace A119314

/-- `eq[char[A119313(n+1)], A000038(n)]` -/
def P253707098859628613.Spec : Prop :=
  ∀ n, (P253707098859628613.a n : ℤ) = A119314 (n + 1)

end A119314

/-! ## A119314.P14510121076919318935

`∪[A119315(n+1), A323520(n+1)]`
-/

namespace A119314.P14510121076919318935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119314.P14510121076919318935

namespace A119314

/-- `∪[A119315(n+1), A323520(n+1)]` -/
def P14510121076919318935.Spec : Prop :=
  ∀ n, (P14510121076919318935.a n : ℤ) = A119314 (n + 1)

end A119314

/-!
# A119315: Numbers with composite numbers as third divisors.

The programs for A119315, the canonical program `A119315.P8342286643790542504` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119315 has offset 1).

The definition of A119315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6698 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119315.P7569488655715500905

`lt[0, A355453(1+n)]+1`
-/

namespace A119315.P7569488655715500905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355453 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A119315.P7569488655715500905

namespace A119315

/-- `lt[0, A355453(1+n)]+1` -/
def P7569488655715500905.Spec : Prop :=
  ∀ n, (P7569488655715500905.a n : ℤ) = A119315 (n + 1)

end A119315

/-! ## A119315.P3788809751769877151

`eq[1, A355453(n+1)]+1`
-/

namespace A119315.P3788809751769877151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355453 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119315.P3788809751769877151

namespace A119315

/-- `eq[1, A355453(n+1)]+1` -/
def P3788809751769877151.Spec : Prop :=
  ∀ n, (P3788809751769877151.a n : ℤ) = A119315 (n + 1)

end A119315

/-! ## A119315.P11766493116671432776

`filter[A344180(n), A355453(#)]`
-/

namespace A119315.P11766493116671432776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P11766493116671432776

namespace A119315

/-- `filter[A344180(n), A355453(#)]` -/
def P11766493116671432776.Spec : Prop :=
  ∀ n, P11766493116671432776.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P10791092320577951426

`filter[A013929(n+1), A355453(#)]`
-/

namespace A119315.P10791092320577951426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P10791092320577951426

namespace A119315

/-- `filter[A013929(n+1), A355453(#)]` -/
def P10791092320577951426.Spec : Prop :=
  ∀ n, P10791092320577951426.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P16495953360315420872

`filter[A305980(n+1), A355453(#)]`
-/

namespace A119315.P16495953360315420872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P16495953360315420872

namespace A119315

/-- `filter[A305980(n+1), A355453(#)]` -/
def P16495953360315420872.Spec : Prop :=
  ∀ n, P16495953360315420872.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P8342286643790542504

`filter[A119314(n+1), A066247(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A119315

/-- `filter[A119314(n+1), A066247(#)]` -/
def P8342286643790542504.Spec : Prop :=
  ∀ n, P8342286643790542504.a n = A119315 (n + 1)

theorem P8342286643790542504.correct : P8342286643790542504.Spec := by
  intro n
  simp only [A119315, Nat.add_sub_cancel]

end A119315

/-! ## A119315.P272441322650769875

`filter[A119314(n+1), A319710(#)]`
-/

namespace A119315.P272441322650769875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A119315.P272441322650769875

namespace A119315

/-- `filter[A119314(n+1), A319710(#)]` -/
def P272441322650769875.Spec : Prop :=
  ∀ n, P272441322650769875.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P6204033147746784145

`filter[A119314(n+1), A355453(#)]`
-/

namespace A119315.P6204033147746784145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P6204033147746784145

namespace A119315

/-- `filter[A119314(n+1), A355453(#)]` -/
def P6204033147746784145.Spec : Prop :=
  ∀ n, P6204033147746784145.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P12015596401708777465

`filter[A119314(n+2), A005171(#)]`
-/

namespace A119315.P12015596401708777465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A119315.P12015596401708777465

namespace A119315

/-- `filter[A119314(n+2), A005171(#)]` -/
def P12015596401708777465.Spec : Prop :=
  ∀ n, P12015596401708777465.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P17396591660607711054

`filter[A119314(n+2), A087049(#)]`
-/

namespace A119315.P17396591660607711054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A119315.P17396591660607711054

namespace A119315

/-- `filter[A119314(n+2), A087049(#)]` -/
def P17396591660607711054.Spec : Prop :=
  ∀ n, P17396591660607711054.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P2670484334344643929

`∩[A013929(n+1), A119314(n+1)]`
-/

namespace A119315.P2670484334344643929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119315.P2670484334344643929

namespace A119315

/-- `∩[A013929(n+1), A119314(n+1)]` -/
def P2670484334344643929.Spec : Prop :=
  ∀ n, (P2670484334344643929.a n : ℤ) = A119315 (n + 1)

end A119315

/-! ## A119315.P8932576792819861480

`filter[A283050(n+1), A355453(#)]`
-/

namespace A119315.P8932576792819861480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P8932576792819861480

namespace A119315

/-- `filter[A283050(n+1), A355453(#)]` -/
def P8932576792819861480.Spec : Prop :=
  ∀ n, P8932576792819861480.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P7540257551379440482

`∩[A119314(n+1), A283050(n+1)]`
-/

namespace A119315.P7540257551379440482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119315.P7540257551379440482

namespace A119315

/-- `∩[A119314(n+1), A283050(n+1)]` -/
def P7540257551379440482.Spec : Prop :=
  ∀ n, (P7540257551379440482.a n : ℤ) = A119315 (n + 1)

end A119315

/-! ## A119315.P11864871177014943302

`filter[A162966(n+1), A355453(#)]`
-/

namespace A119315.P11864871177014943302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P11864871177014943302

namespace A119315

/-- `filter[A162966(n+1), A355453(#)]` -/
def P11864871177014943302.Spec : Prop :=
  ∀ n, P11864871177014943302.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P3521648672292111935

`filter[A354360(n+1), A355453(#)]`
-/

namespace A119315.P3521648672292111935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354360 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P3521648672292111935

namespace A119315

/-- `filter[A354360(n+1), A355453(#)]` -/
def P3521648672292111935.Spec : Prop :=
  ∀ n, P3521648672292111935.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P8702595104525795134

`filter[A389462(n+1), A355453(#)]`
-/

namespace A119315.P8702595104525795134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P8702595104525795134

namespace A119315

/-- `filter[A389462(n+1), A355453(#)]` -/
def P8702595104525795134.Spec : Prop :=
  ∀ n, P8702595104525795134.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P16730787102187985461

`∩[A119314(n+1), A389462(n+1)]`
-/

namespace A119315.P16730787102187985461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119315.P16730787102187985461

namespace A119315

/-- `∩[A119314(n+1), A389462(n+1)]` -/
def P16730787102187985461.Spec : Prop :=
  ∀ n, (P16730787102187985461.a n : ℤ) = A119315 (n + 1)

end A119315

/-! ## A119315.P5841745479207833164

`filter[A002808(n+1), A355453(#)]`
-/

namespace A119315.P5841745479207833164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P5841745479207833164

namespace A119315

/-- `filter[A002808(n+1), A355453(#)]` -/
def P5841745479207833164.Spec : Prop :=
  ∀ n, P5841745479207833164.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P3628708527316198972

`filter[A018252(n+1), A355453(#)]`
-/

namespace A119315.P3628708527316198972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A119315.P3628708527316198972

namespace A119315

/-- `filter[A018252(n+1), A355453(#)]` -/
def P3628708527316198972.Spec : Prop :=
  ∀ n, P3628708527316198972.a n = A119315 (n + 1)

end A119315

/-! ## A119315.P16083857101692746733

`∩[A002808(n+1), A119314(n+1)]`
-/

namespace A119315.P16083857101692746733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119314 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119315.P16083857101692746733

namespace A119315

/-- `∩[A002808(n+1), A119314(n+1)]` -/
def P16083857101692746733.Spec : Prop :=
  ∀ n, (P16083857101692746733.a n : ℤ) = A119315 (n + 1)

end A119315

/-!
# A119316: Noncomposites and numbers whose 3rd smallest divisor is prime; complement of A119315.

The programs for A119316, the canonical program `A119316.P5178070184389265738` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119316 has offset 1).

The definition of A119316 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119316.P7401124905628865610

`eq[0, A355453(1+n)]+1`
-/

namespace A119316.P7401124905628865610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355453 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119316.P7401124905628865610

namespace A119316

/-- `eq[0, A355453(1+n)]+1` -/
def P7401124905628865610.Spec : Prop :=
  ∀ n, (P7401124905628865610.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P5178070184389265738

`comp[A119315(1+n)-1]+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A119316

/-- `comp[A119315(1+n)-1]+1` -/
def P5178070184389265738.Spec : Prop :=
  ∀ n, (P5178070184389265738.a n : ℤ) = A119316 (n + 1)

theorem P5178070184389265738.correct : P5178070184389265738.Spec := by
  intro n
  simp only [A119316, Nat.add_sub_cancel]

end A119316

/-! ## A119316.P16215753617854429182

`∪[A119313(1+n), A260442(n)]`
-/

namespace A119316.P16215753617854429182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P16215753617854429182

namespace A119316

/-- `∪[A119313(1+n), A260442(n)]` -/
def P16215753617854429182.Spec : Prop :=
  ∀ n, (P16215753617854429182.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P17616467099613131289

`∪[A003277(n+1), A119313(n+1)]`
-/

namespace A119316.P17616467099613131289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P17616467099613131289

namespace A119316

/-- `∪[A003277(n+1), A119313(n+1)]` -/
def P17616467099613131289.Spec : Prop :=
  ∀ n, (P17616467099613131289.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P5212348347105980489

`∪[A005117(n+1), A119313(n+1)]`
-/

namespace A119316.P5212348347105980489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P5212348347105980489

namespace A119316

/-- `∪[A005117(n+1), A119313(n+1)]` -/
def P5212348347105980489.Spec : Prop :=
  ∀ n, (P5212348347105980489.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P5673309593187796558

`∪[A008578(n+1), A119313(n+1)]`
-/

namespace A119316.P5673309593187796558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P5673309593187796558

namespace A119316

/-- `∪[A008578(n+1), A119313(n+1)]` -/
def P5673309593187796558.Spec : Prop :=
  ∀ n, (P5673309593187796558.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P11789946700997024615

`∪[A015919(n+1), A119313(n+1)]`
-/

namespace A119316.P11789946700997024615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P11789946700997024615

namespace A119316

/-- `∪[A015919(n+1), A119313(n+1)]` -/
def P11789946700997024615.Spec : Prop :=
  ∀ n, (P11789946700997024615.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P17179648357145358854

`∪[A073485(n+1), A119313(n+1)]`
-/

namespace A119316.P17179648357145358854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P17179648357145358854

namespace A119316

/-- `∪[A073485(n+1), A119313(n+1)]` -/
def P17179648357145358854.Spec : Prop :=
  ∀ n, (P17179648357145358854.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P14520602987431526657

`∪[A077620(n+1), A119313(n+1)]`
-/

namespace A119316.P14520602987431526657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P14520602987431526657

namespace A119316

/-- `∪[A077620(n+1), A119313(n+1)]` -/
def P14520602987431526657.Spec : Prop :=
  ∀ n, (P14520602987431526657.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P8606286928781906308

`∪[A087246(n+1), A119313(n+1)]`
-/

namespace A119316.P8606286928781906308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P8606286928781906308

namespace A119316

/-- `∪[A087246(n+1), A119313(n+1)]` -/
def P8606286928781906308.Spec : Prop :=
  ∀ n, (P8606286928781906308.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P17993560251082647475

`∪[A097605(n+1), A119313(n+1)]`
-/

namespace A119316.P17993560251082647475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P17993560251082647475

namespace A119316

/-- `∪[A097605(n+1), A119313(n+1)]` -/
def P17993560251082647475.Spec : Prop :=
  ∀ n, (P17993560251082647475.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P16965157504221385121

`∪[A119313(n+1), A143578(n+1)]`
-/

namespace A119316.P16965157504221385121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P16965157504221385121

namespace A119316

/-- `∪[A119313(n+1), A143578(n+1)]` -/
def P16965157504221385121.Spec : Prop :=
  ∀ n, (P16965157504221385121.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P9539288441473937998

`∪[A119313(n+1), A187731(n+1)]`
-/

namespace A119316.P9539288441473937998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P9539288441473937998

namespace A119316

/-- `∪[A119313(n+1), A187731(n+1)]` -/
def P9539288441473937998.Spec : Prop :=
  ∀ n, (P9539288441473937998.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P10312565816855878748

`∪[A119313(n+1), A235050(n+1)]`
-/

namespace A119316.P10312565816855878748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P10312565816855878748

namespace A119316

/-- `∪[A119313(n+1), A235050(n+1)]` -/
def P10312565816855878748.Spec : Prop :=
  ∀ n, (P10312565816855878748.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P17790740234770681061

`∪[A340076(n+1), A119313(n+1)]`
-/

namespace A119316.P17790740234770681061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P17790740234770681061

namespace A119316

/-- `∪[A340076(n+1), A119313(n+1)]` -/
def P17790740234770681061.Spec : Prop :=
  ∀ n, (P17790740234770681061.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P2013422421203200505

`∪[record[A006530(n+1)], A119313(n+1)]`
-/

namespace A119316.P2013422421203200505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A119316.P2013422421203200505

namespace A119316

/-- `∪[record[A006530(n+1)], A119313(n+1)]` -/
def P2013422421203200505.Spec : Prop :=
  ∀ n, (P2013422421203200505.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P880871148030695027

`lt[A328162(n+1), 3]+1`
-/

namespace A119316.P880871148030695027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328162 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A119316.P880871148030695027

namespace A119316

/-- `lt[A328162(n+1), 3]+1` -/
def P880871148030695027.Spec : Prop :=
  ∀ n, (P880871148030695027.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P71883162993954134

`eq[1, A292269(A292269(n+1))]+1`
-/

namespace A119316.P71883162993954134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (A292269 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A119316.P71883162993954134

namespace A119316

/-- `eq[1, A292269(A292269(n+1))]+1` -/
def P71883162993954134.Spec : Prop :=
  ∀ n, (P71883162993954134.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P6838281121570489222

`eq[A028310(n)-n, A355453(A028310(n))]`
-/

namespace A119316.P6838281121570489222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355453 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119316.P6838281121570489222

namespace A119316

/-- `eq[A028310(n)-n, A355453(A028310(n))]` -/
def P6838281121570489222.Spec : Prop :=
  ∀ n, (P6838281121570489222.a n : ℤ) = A119316 (n + 1)

end A119316

/-! ## A119316.P14006349328043801164

`∪[A005180(n+1), A119313(n+1)]`
-/

namespace A119316.P14006349328043801164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119316.P14006349328043801164

namespace A119316

/-- `∪[A005180(n+1), A119313(n+1)]` -/
def P14006349328043801164.Spec : Prop :=
  ∀ n, (P14006349328043801164.a n : ℤ) = A119316 (n + 1)

end A119316

/-!
# A119317: n-th divisor of A087134(n), the smallest number whose n-th divisor is prime (for n > 1).

The programs for A119317, there is no canonical definition to state claims against.
-/

/-! ## A119317.P14244358153150268168

`A006530(A087134(n+1)/A087134(A226764(n+4)))`
-/

namespace A119317.P14244358153150268168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((A087134 (n + 1) : ℚ) / (A087134 (A226764 (n + 4)).toNat : ℚ))).toNat

end

end A119317.P14244358153150268168

/-! ## A119317.P5835398042873193626

`A006530(∏{p}[A087134(n+1), #])`
-/

namespace A119317.P5835398042873193626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087134 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A119317.P5835398042873193626

/-! ## A119317.P12363084315457867782

`A034699(∏{p}[A087134(n+1), #])`
-/

namespace A119317.P12363084315457867782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087134 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A119317.P12363084315457867782

/-! ## A119317.P11189493317160889534

`A006530(A087134(n+1))`
-/

namespace A119317.P11189493317160889534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A087134 (n + 1)).toNat

end

end A119317.P11189493317160889534

/-! ## A119317.P10305382429610213884

`A002034(A087134(n+1))`
-/

namespace A119317.P10305382429610213884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A087134 (n + 1)).toNat

end

end A119317.P10305382429610213884

/-!
# A119318: n-th divisor of A119311(n), the smallest number such that the n-th divisor is a prime power.

The programs for A119318, there is no canonical definition to state claims against.
-/

/-! ## A119318.P18031701243239415066

`A034699(A119311(n+1))`
-/

namespace A119318.P18031701243239415066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A119311 (n + 1)).toNat

end

end A119318.P18031701243239415066

/-!
# A119320: Difference between 10^n and the largest n-digit semiprime.

The programs for A119320, there is no canonical definition to state claims against.
-/

/-! ## A119320.P811406357672390215

`10^(n+1)-A098450(n+1)`
-/

namespace A119320.P811406357672390215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℤ) - A098450 (n + 1)

end

end A119320.P811406357672390215

/-! ## A119320.P758890315302299946

`A011557(n+1)%A098450(n+1)`
-/

namespace A119320.P758890315302299946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011557 (n + 1)) (A098450 (n + 1))

end

end A119320.P758890315302299946

/-! ## A119320.P185421071237219322

`A017934(2*(n+1))%A098450(n+1)`
-/

namespace A119320.P185421071237219322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017934 (2 * (n + 1))) (A098450 (n + 1))

end

end A119320.P185421071237219322

/-!
# A119321: Hypotenuse of primitive Pythagorean triangles sorted on inradius (A020888), then on hypotenuse.

The programs for A119321, there is no canonical definition to state claims against.
-/

/-! ## A119321.P8660577131368934662

`A196394(n+1)-(A196393(n+1)+A185284(A198321(n)))`
-/

namespace A119321.P8660577131368934662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196394 (n + 1) - (A196393 (n + 1) + A185284 (A198321 n).toNat)

end

end A119321.P8660577131368934662

/-! ## A119321.P2367969299995673782

`A196394(n+1)-A196393(n+1)/A356157(A220220(n+1))`
-/

namespace A119321.P2367969299995673782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196394 (n + 1) : ℚ) - (A196393 (n + 1) : ℚ) / (A356157 (A220220 (n + 1)).toNat : ℚ)

end

end A119321.P2367969299995673782

/-! ## A119321.P12830823067498786888

`A196394(n+1)-A196393(n+1)/A204127(A335412(n+3))`
-/

namespace A119321.P12830823067498786888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196394 (n + 1) : ℚ) - (A196393 (n + 1) : ℚ) / (A204127 (A335412 (n + 3)).toNat : ℚ)

end

end A119321.P12830823067498786888

/-! ## A119321.P11865357972114987525

`A196394(n+1)-A196393(n+1)%A001844(A304489(n+1))`
-/

namespace A119321.P11865357972114987525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196394 (n + 1) - Int.tmod (A196393 (n + 1)) (A001844 (A304489 (n + 1)).toNat)

end

end A119321.P11865357972114987525

/-! ## A119321.P17934949989008001421

`A196394(n+1)-A196393(n+1)%A196372(2*n+3)`
-/

namespace A119321.P17934949989008001421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196394 (n + 1) - Int.tmod (A196393 (n + 1)) (A196372 (2 * n + 3))

end

end A119321.P17934949989008001421

/-!
# A119322: Inradius of primitive Pythagorean triangles sorted on hypotenuse (A020882), then on inradius.

The programs for A119322, there is no canonical definition to state claims against.
-/

/-! ## A119322.P16117171402598054168

`A057229(n)/A020886(A187829(n+1))`
-/

namespace A119322.P16117171402598054168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057229 n : ℚ) / (A020886 (A187829 (n + 1)).toNat : ℚ)

end

end A119322.P16117171402598054168

/-! ## A119322.P405842847449473893

`A020886(n+1)-A118759(A081804(n+1))`
-/

namespace A119322.P405842847449473893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020886 (n + 1) - A118759 (A081804 (n + 1)).toNat

end

end A119322.P405842847449473893

/-! ## A119322.P15627800225361988768

`A020886(n+1)-A020882(A187829(n+1))`
-/

namespace A119322.P15627800225361988768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020886 (n + 1) - A020882 (A187829 (n + 1)).toNat

end

end A119322.P15627800225361988768

/-! ## A119322.P4740918149862066373

`A020886(A187829(n+1))-A081804(n+1)`
-/

namespace A119322.P4740918149862066373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020886 (A187829 (n + 1)).toNat - A081804 (n + 1)

end

end A119322.P4740918149862066373

/-! ## A119322.P2879137537805543636

`A020886(A187829(n+1))%A020882(n+1)`
-/

namespace A119322.P2879137537805543636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020886 (A187829 (n + 1)).toNat) (A020882 (n + 1))

end

end A119322.P2879137537805543636

/-!
# A119323: a(n) is the least prime p such that n*p#-1 is prime.

The programs for A119323, there is no canonical definition to state claims against.
-/

/-! ## A119323.P7342532474207634711

`A000040(A001222(A284464(2*n+1)+3))`
-/

namespace A119323.P7342532474207634711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A001222 (A284464 (2 * n + 1) + 3).toNat).toNat

end

end A119323.P7342532474207634711

/-! ## A119323.P11957179524907116965

`p?[gcd(A018937(n+1), A225434(n))]`
-/

namespace A119323.P11957179524907116965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A018937 (n + 1)) (A225434 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A119323.P11957179524907116965

/-! ## A119323.P15670545661644726546

`A020483(A063730(n)^A000120(n))`
-/

namespace A119323.P15670545661644726546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020483 (SequenceMachineLib.roundAway ((A063730 n : ℚ) ^ (A000120 n : ℤ))).toNat

end

end A119323.P15670545661644726546

/-! ## A119323.P10564464270686445122

`p?[gcd(A028246(n+1), A147706(n+1))]`
-/

namespace A119323.P10564464270686445122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028246 (n + 1)) (A147706 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A119323.P10564464270686445122

/-! ## A119323.P7078544205343110136

`A046027(A338062(n+1)+A074048(n))`
-/

namespace A119323.P7078544205343110136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046027 (A338062 (n + 1) + A074048 n).toNat

end

end A119323.P7078544205343110136

/-!
# A119325: Define a(1) = A119323(1), then a(n+1) = A119323(i) > a(n) with the least i.

The programs for A119325, there is no canonical definition to state claims against.
-/

/-! ## A119325.P4925367054510808558

`A119324(2*(n+1))`
-/

namespace A119325.P4925367054510808558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119324 (2 * (n + 1))

end

end A119325.P4925367054510808558

/-! ## A119325.P4577312871085594945

`record[A119323(A119324(n+1))]`
-/

namespace A119325.P4577312871085594945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119323 (A119324 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119325.P4577312871085594945

/-!
# A119326: Number triangle T(n,k) = Sum_{j=0..n-k} C(k,2j)*C(n-k,2j).

The programs for A119326, the canonical program `A119326.P11212187026244178102` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119326 has offset 0).

The definition of A119326 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119326.P11212187026244178102

`(A098593(n)+A007318(n))/2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A119326

/-- `(A098593(n)+A007318(n))/2` -/
def P11212187026244178102.Spec : Prop :=
  ∀ n, P11212187026244178102.a n = (A119326 n : ℚ)

end A119326

/-! ## A119326.P760745662640336872

`(A098593(n)+Δ[A102363(n)])/2`
-/

namespace A119326.P760745662640336872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098593 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A119326.P760745662640336872

namespace A119326

/-- `(A098593(n)+Δ[A102363(n)])/2` -/
def P760745662640336872.Spec : Prop :=
  ∀ n, P760745662640336872.a n = (A119326 n : ℚ)

end A119326

/-! ## A119326.P16791507541448220287

`A014682(A098593(n)+A007318(n))`
-/

namespace A119326.P16791507541448220287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A098593 n + A007318 n).toNat

end

end A119326.P16791507541448220287

namespace A119326

/-- `A014682(A098593(n)+A007318(n))` -/
def P16791507541448220287.Spec : Prop :=
  ∀ n, P16791507541448220287.a n = A119326 n

end A119326

/-! ## A119326.P5796640515285339999

`A004526(A098593(n)+A007318(n))`
-/

namespace A119326.P5796640515285339999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A098593 n + A007318 n).toNat

end

end A119326.P5796640515285339999

namespace A119326

/-- `A004526(A098593(n)+A007318(n))` -/
def P5796640515285339999.Spec : Prop :=
  ∀ n, P5796640515285339999.a n = A119326 n

end A119326

/-! ## A119326.P12949099702278270180

`A006370(A098593(n)+A007318(n))`
-/

namespace A119326.P12949099702278270180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A098593 n + A007318 n).toNat

end

end A119326.P12949099702278270180

namespace A119326

/-- `A006370(A098593(n)+A007318(n))` -/
def P12949099702278270180.Spec : Prop :=
  ∀ n, P12949099702278270180.a n = A119326 n

end A119326

/-! ## A119326.P1601155282784959036

`A026741(A098593(n)+A007318(n))`
-/

namespace A119326.P1601155282784959036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A098593 n + A007318 n).toNat

end

end A119326.P1601155282784959036

namespace A119326

/-- `A026741(A098593(n)+A007318(n))` -/
def P1601155282784959036.Spec : Prop :=
  ∀ n, P1601155282784959036.a n = A119326 n

end A119326

/-! ## A119326.P8980528903030684015

`A289435(A098593(n)+A007318(n))`
-/

namespace A119326.P8980528903030684015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289435 (A098593 n + A007318 n).toNat

end

end A119326.P8980528903030684015

namespace A119326

/-- `A289435(A098593(n)+A007318(n))` -/
def P8980528903030684015.Spec : Prop :=
  ∀ n, P8980528903030684015.a n = A119326 n

end A119326

/-! ## A119326.P2364206305840087362

`A289436(A098593(n)+A007318(n))`
-/

namespace A119326.P2364206305840087362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289436 (A098593 n + A007318 n).toNat

end

end A119326.P2364206305840087362

namespace A119326

/-- `A289436(A098593(n)+A007318(n))` -/
def P2364206305840087362.Spec : Prop :=
  ∀ n, P2364206305840087362.a n = A119326 n

end A119326

/-! ## A119326.P13268464633561285290

`A001057(A098593(n)+A007318(n)-1)`
-/

namespace A119326.P13268464633561285290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A098593 n + A007318 n - 1).toNat

end

end A119326.P13268464633561285290

namespace A119326

/-- `A001057(A098593(n)+A007318(n)-1)` -/
def P13268464633561285290.Spec : Prop :=
  ∀ n, P13268464633561285290.a n = A119326 n

end A119326

/-!
# A119327: Expansion of (1-4x+12x^2-16x^3+8x^4)/(1-x)^5.

The programs for A119327, the canonical program `A119327.P13126675522747056635` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119327 has offset 0).

The definition of A119327 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x+12x^2-16x^3+8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` (program `A119327.P13126675522747056635`, by `A119327.P13126675522747056635.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119327.P13126675522747056635

`ogf((1-4x+12x^2-16x^3+8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119327

/-- `ogf((1-4x+12x^2-16x^3+8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13126675522747056635.Spec : Prop :=
  ∀ n, P13126675522747056635.a n = A119327 n

theorem P13126675522747056635.correct : P13126675522747056635.Spec := by
  intro n
  simp only [A119327]

end A119327

/-! ## A119327.P14281202255656379580

`Δ[(n-1)^3]+C(n, 4)`
-/

namespace A119327.P14281202255656379580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose n 4 : ℤ)

end

end A119327.P14281202255656379580

namespace A119327

/-- `Δ[(n-1)^3]+C(n, 4)` -/
def P14281202255656379580.Spec : Prop :=
  ∀ n, P14281202255656379580.a n = A119327 n

/-- Found by the tactic `generating_function`. -/
theorem P14281202255656379580.correct : P14281202255656379580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119327, Nat.add_sub_cancel, A119327.P14281202255656379580.f1, A119327.P14281202255656379580.a, A119327.P13126675522747056635.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A119327

/-! ## A119327.P5506360493368211860

`A000332(n)+Δ[(n-1)^3]`
-/

namespace A119327.P5506360493368211860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + (f1 (n + 1) - f1 n)

end

end A119327.P5506360493368211860

namespace A119327

/-- `A000332(n)+Δ[(n-1)^3]` -/
def P5506360493368211860.Spec : Prop :=
  ∀ n, P5506360493368211860.a n = A119327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5506360493368211860.correct : P5506360493368211860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A119327] [A119327.P5506360493368211860.f1, A119327.P5506360493368211860.a, A119327.P13126675522747056635.a] [A000332, A000332.P5946310388023661265.a]

end A119327

/-! ## A119327.P477159433800053873

`C(n, 4)-(1-A271740(n)+n)`
-/

namespace A119327.P477159433800053873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 4 : ℤ) - (1 - A271740 n + (n : ℤ))

end

end A119327.P477159433800053873

namespace A119327

/-- `C(n, 4)-(1-A271740(n)+n)` -/
def P477159433800053873.Spec : Prop :=
  ∀ n, P477159433800053873.a n = A119327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P477159433800053873.correct : P477159433800053873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A119327] [A119327.P477159433800053873.a, A119327.P13126675522747056635.a] [A271740, A271740.P6949473724138630553.a]

end A119327

/-! ## A119327.P12109203548552840562

`A006522(n)+n*(5*n-3)/2`
-/

namespace A119327.P12109203548552840562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006522 n : ℚ) + ((n : ℤ) * ((5 * n : ℤ) - 3) : ℚ) / 2

end

end A119327.P12109203548552840562

namespace A119327

/-- `A006522(n)+n*(5*n-3)/2` -/
def P12109203548552840562.Spec : Prop :=
  ∀ n, P12109203548552840562.a n = (A119327 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12109203548552840562.correct : P12109203548552840562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119327, Nat.add_sub_cancel, A119327.P12109203548552840562.a, A119327.P13126675522747056635.a, A006522, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 12, -16, 8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 10, -9, 4] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119327

/-! ## A119327.P1647125019342953379

`A005476(n)+A006522(n)-n`
-/

namespace A119327.P1647125019342953379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005476 n + (A006522 n - (n : ℤ))

end

end A119327.P1647125019342953379

namespace A119327

/-- `A005476(n)+A006522(n)-n` -/
def P1647125019342953379.Spec : Prop :=
  ∀ n, P1647125019342953379.a n = A119327 n

end A119327

/-! ## A119327.P4345733365440068123

`Δ[A007531(n)+A000389(n)]+1`
-/

namespace A119327.P4345733365440068123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n + A000389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A119327.P4345733365440068123

namespace A119327

/-- `Δ[A007531(n)+A000389(n)]+1` -/
def P4345733365440068123.Spec : Prop :=
  ∀ n, P4345733365440068123.a n = A119327 n

end A119327

/-! ## A119327.P15437350117497721221

`A016921(A161680(n))+A000332(n)`
-/

namespace A119327.P15437350117497721221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (A161680 n).toNat + A000332 n

end

end A119327.P15437350117497721221

namespace A119327

/-- `A016921(A161680(n))+A000332(n)` -/
def P15437350117497721221.Spec : Prop :=
  ∀ n, P15437350117497721221.a n = A119327 n

end A119327

/-! ## A119327.P9940442936733873208

`A119326(∑[n+5]+5)`
-/

namespace A119327.P9940442936733873208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119326 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A119327.P9940442936733873208

namespace A119327

/-- `A119326(∑[n+5]+5)` -/
def P9940442936733873208.Spec : Prop :=
  ∀ n, P9940442936733873208.a n = A119327 n

end A119327

/-!
# A119328: Number triangle T(n,k)=sum{i=0..n, (-1)^(n-i)*C(n,i)*sum{j=0..i-k, C(k,2j)*C(i-k,2j)}}.

The programs for A119328, the canonical program `A119328.P1948439715581766516` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119328 has offset 0).

The definition of A119328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119328.P1948439715581766516

`ceil(A097807(n)/2*A122542(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A119328

/-- `ceil(A097807(n)/2*A122542(n))` -/
def P1948439715581766516.Spec : Prop :=
  ∀ n, P1948439715581766516.a n = A119328 n

theorem P1948439715581766516.correct : P1948439715581766516.Spec := by
  intro n
  simp only [A119328]

end A119328

/-! ## A119328.P3041626922619416065

`A004525(A122542(n))*A097807(n)`
-/

namespace A119328.P3041626922619416065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A122542 n).toNat * A097807 n

end

end A119328.P3041626922619416065

namespace A119328

/-- `A004525(A122542(n))*A097807(n)` -/
def P3041626922619416065.Spec : Prop :=
  ∀ n, P3041626922619416065.a n = A119328 n

end A119328

/-! ## A119328.P1860408056605399408

`A004525(A122542(abs(1-n)+1))/A097807(n)`
-/

namespace A119328.P1860408056605399408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004525 (A122542 (|1 - (n : ℤ)| + 1).toNat).toNat : ℚ) / (A097807 n : ℚ)

end

end A119328.P1860408056605399408

namespace A119328

/-- `A004525(A122542(abs(1-n)+1))/A097807(n)` -/
def P1860408056605399408.Spec : Prop :=
  ∀ n, P1860408056605399408.a n = (A119328 n : ℚ)

end A119328

/-! ## A119328.P4819937423846604703

`A004525(A122542(n))/A097807(n)^A033999(n)`
-/

namespace A119328.P4819937423846604703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004525 (A122542 n).toNat : ℚ) / (A097807 n : ℚ) ^ (A033999 n : ℤ)

end

end A119328.P4819937423846604703

namespace A119328

/-- `A004525(A122542(n))/A097807(n)^A033999(n)` -/
def P4819937423846604703.Spec : Prop :=
  ∀ n, P4819937423846604703.a n = (A119328 n : ℚ)

end A119328

/-!
# A119329: Number triangle T(n,k)=sum{j=0..n-k, C(k,2j)C(n-k,2j)*2^j}.

The programs for A119329, there is no canonical definition to state claims against.
-/

/-! ## A119329.P14225548753757636869

`3-2*∏{p}[A016116(n), #-A119326(n)]`
-/

namespace A119329.P14225548753757636869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - 2 * (∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - A119326 n))

end

end A119329.P14225548753757636869

/-! ## A119329.P8884633177465698262

`(A098593(n)+A007318(n))%(A269303(n+3)+n+1)-1`
-/

namespace A119329.P8884633177465698262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098593 n + A007318 n) (A269303 (n + 3) + (n + 1 : ℤ)) - 1

end

end A119329.P8884633177465698262

/-! ## A119329.P9889784038814577628

`A272269(A119326(n))+A119326(n)`
-/

namespace A119329.P9889784038814577628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272269 (A119326 n).toNat + A119326 n

end

end A119329.P9889784038814577628

/-! ## A119329.P5948203981671644156

`A105356(A119326(n)^A119326(n+4))`
-/

namespace A119329.P5948203981671644156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (SequenceMachineLib.roundAway ((A119326 n : ℚ) ^ (A119326 (n + 4) : ℤ))).toNat

end

end A119329.P5948203981671644156

/-! ## A119329.P9339084873534555240

`A004273(A119326(n)%A347850(2*n+5))`
-/

namespace A119329.P9339084873534555240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (Int.tmod (A119326 n) (A347850 (2 * n + 5))).toNat

end

end A119329.P9339084873534555240

/-!
# A119330: Expansion of (1-x)^2/((1-x)^4-2x^4).

The programs for A119330, the canonical program `A119330.P5686165316048851339` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119330 has offset 0).

The definition of A119330 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-4x+6x^2-4x^3-x^4))` (program `A119330.P5686165316048851339`, by `A119330.P5686165316048851339.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119330.P5686165316048851339

`ogf((1-2x+x^2)/(1-4x+6x^2-4x^3-x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119330

/-- `ogf((1-2x+x^2)/(1-4x+6x^2-4x^3-x^4))` -/
def P5686165316048851339.Spec : Prop :=
  ∀ n, P5686165316048851339.a n = A119330 n

theorem P5686165316048851339.correct : P5686165316048851339.Spec := by
  intro n
  simp only [A119330]

end A119330

/-! ## A119330.P12868878672313972445

`4*a(n-1)-6*a(n-2)+4*a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A119330.P12868878672313972445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) + a (n - 4)

end

end A119330.P12868878672313972445

namespace A119330

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)+a(n-4)` -/
def P12868878672313972445.Spec : Prop :=
  ∀ n, P12868878672313972445.a n = A119330 n

/-- Found by the tactic `generating_function`. -/
theorem P12868878672313972445.correct : P12868878672313972445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119330, Nat.add_sub_cancel, A119330.P12868878672313972445.a, A119330.P5686165316048851339.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119330

/-! ## A119330.P3574134442354857371

`∑[A097081(n)]`
-/

namespace A119330.P3574134442354857371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097081 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119330.P3574134442354857371

namespace A119330

/-- `∑[A097081(n)]` -/
def P3574134442354857371.Spec : Prop :=
  ∀ n, P3574134442354857371.a n = A119330 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3574134442354857371.correct : P3574134442354857371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119330, Nat.add_sub_cancel, A119330.P3574134442354857371.f1, A119330.P3574134442354857371.a, A119330.P5686165316048851339.a, A097081, A097081.P10614382462665051394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2, 1] [1, -4, 6, -4, -1] [1, -1] [1, -5, 10, -10, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119330

/-! ## A119330.P8915634164295273739

`∑[A093406(A004271(n+1)-n)]`
-/

namespace A119330.P8915634164295273739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093406 (A004271 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119330.P8915634164295273739

namespace A119330

/-- `∑[A093406(A004271(n+1)-n)]` -/
def P8915634164295273739.Spec : Prop :=
  ∀ n, P8915634164295273739.a n = A119330 n

end A119330

/-! ## A119330.P17281715942442871802

`A097081(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A119330.P17281715942442871802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097081 n + a (A028310 n - 1).toNat

end

end A119330.P17281715942442871802

namespace A119330

/-- `A097081(n)+a(A028310(n)-1)` -/
def P17281715942442871802.Spec : Prop :=
  ∀ n, P17281715942442871802.a n = A119330 n

end A119330

/-! ## A119330.P11871605815678792913

`A097081(n)+a(A004273(n)-n)` with `a(0)=1`
-/

namespace A119330.P11871605815678792913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097081 n + a (A004273 n - (n : ℤ)).toNat

end

end A119330.P11871605815678792913

namespace A119330

/-- `A097081(n)+a(A004273(n)-n)` -/
def P11871605815678792913.Spec : Prop :=
  ∀ n, P11871605815678792913.a n = A119330 n

end A119330

/-! ## A119330.P17456472729236820611

`A097081(n)+A000040(n+1)%2*a(n-1)` with `a(0)=1`
-/

namespace A119330.P17456472729236820611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097081 n + Int.tmod (A000040 (n + 1)) 2 * a (n - 1)

end

end A119330.P17456472729236820611

namespace A119330

/-- `A097081(n)+A000040(n+1)%2*a(n-1)` -/
def P17456472729236820611.Spec : Prop :=
  ∀ n, P17456472729236820611.a n = A119330 n

end A119330

/-! ## A119330.P1938279372003113045

`a(n-1)+A159075(A312450(n))+A097081(n)` with `a(0)=1`
-/

namespace A119330.P1938279372003113045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A159075 (A312450 n).toNat + A097081 n)

end

end A119330.P1938279372003113045

namespace A119330

/-- `a(n-1)+A159075(A312450(n))+A097081(n)` -/
def P1938279372003113045.Spec : Prop :=
  ∀ n, P1938279372003113045.a n = A119330 n

end A119330

/-! ## A119330.P5497327676527363951

`∑{#}[n, C(n, #)*A119332(#)]`
-/

namespace A119330.P5497327676527363951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A119332 k

end

end A119330.P5497327676527363951

namespace A119330

/-- `∑{#}[n, C(n, #)*A119332(#)]` -/
def P5497327676527363951.Spec : Prop :=
  ∀ n, P5497327676527363951.a n = A119330 n

end A119330

/-!
# A119331: Number triangle T(n,k)=sum{i=0..n, (-1)^(n-i)*C(n,i)*sum{j=0..i-k, C(k,2j)*C(i-k,2j)*2^j}}.

The programs for A119331, there is no canonical definition to state claims against.
-/

/-! ## A119331.P4803821189511883967

`A119328(n)+A011731(A022171(n))`
-/

namespace A119331.P4803821189511883967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 n + A011731 (A022171 n).toNat

end

end A119331.P4803821189511883967

/-! ## A119331.P14018717838243241116

`A119328(n)+A055641(A022112(n))`
-/

namespace A119331.P14018717838243241116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 n + A055641 (A022112 n).toNat

end

end A119331.P14018717838243241116

/-! ## A119331.P2448494352420723951

`A119328(n)+A016389(A086645(n))`
-/

namespace A119331.P2448494352420723951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 n + A016389 (A086645 n).toNat

end

end A119331.P2448494352420723951

/-! ## A119331.P5314371001901129210

`A119328(n)+A018843(A131063(n))`
-/

namespace A119331.P5314371001901129210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 n + A018843 (A131063 n).toNat

end

end A119331.P5314371001901129210

/-! ## A119331.P4222300091145139247

`A119328(n)+A055641(A231908(n+1))`
-/

namespace A119331.P4222300091145139247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 n + A055641 (A231908 (n + 1)).toNat

end

end A119331.P4222300091145139247

/-!
# A119332: Expansion of (1+x)/(1-2x^4).

The programs for A119332, the canonical program `A119332.P8049384746216734533` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119332 has offset 0).

The definition of A119332 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-2x^4))` (program `A119332.P8049384746216734533`, by `A119332.P8049384746216734533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119332.P8049384746216734533

`ogf((1+x)/(1-2x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119332

/-- `ogf((1+x)/(1-2x^4))` -/
def P8049384746216734533.Spec : Prop :=
  ∀ n, P8049384746216734533.a n = A119332 n

theorem P8049384746216734533.correct : P8049384746216734533.Spec := by
  intro n
  simp only [A119332]

end A119332

/-! ## A119332.P7933388572401337295

`2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A119332.P7933388572401337295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  2 * a (n - 4)

end

end A119332.P7933388572401337295

namespace A119332

/-- `2*a(n-4)` -/
def P7933388572401337295.Spec : Prop :=
  ∀ n, (P7933388572401337295.a n : ℤ) = A119332 n

/-- Found by the tactic `generating_function`. -/
theorem P7933388572401337295.correct : P7933388572401337295.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119332, Nat.add_sub_cancel, A119332.P7933388572401337295.a, A119332.P8049384746216734533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119332

/-! ## A119332.P1992739168107969650

`and(2, 2+n)^round(n/4)`
-/

namespace A119332.P1992739168107969650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 2 (2 + n) : ℚ) ^ (SequenceMachineLib.roundAway ((n : ℚ) / 4) : ℤ)

end

end A119332.P1992739168107969650

namespace A119332

/-- `and(2, 2+n)^round(n/4)` -/
def P1992739168107969650.Spec : Prop :=
  ∀ n, P1992739168107969650.a n = (A119332 n : ℚ)

end A119332

/-! ## A119332.P14463988923312202679

`(2-and(2, n))^round(n/4)`
-/

namespace A119332.P14463988923312202679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.land 2 n : ℤ) : ℚ) ^ (SequenceMachineLib.roundAway ((n : ℚ) / 4) : ℤ)

end

end A119332.P14463988923312202679

namespace A119332

/-- `(2-and(2, n))^round(n/4)` -/
def P14463988923312202679.Spec : Prop :=
  ∀ n, P14463988923312202679.a n = (A119332 n : ℚ)

end A119332

/-! ## A119332.P615900990240798492

`a(n-4)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A119332.P615900990240798492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  a (n - 4) + a (n - 4)

end

end A119332.P615900990240798492

namespace A119332

/-- `a(n-4)+a(n-4)` -/
def P615900990240798492.Spec : Prop :=
  ∀ n, (P615900990240798492.a n : ℤ) = A119332 n

/-- Found by the tactic `generating_function`. -/
theorem P615900990240798492.correct : P615900990240798492.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119332, Nat.add_sub_cancel, A119332.P615900990240798492.a, A119332.P8049384746216734533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119332

/-! ## A119332.P10916635054232510607

`2^floor(n/4)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A119332.P10916635054232510607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 4⌋ : ℤ) - a (n - 2)

end

end A119332.P10916635054232510607

namespace A119332

/-- `2^floor(n/4)-a(n-2)` -/
def P10916635054232510607.Spec : Prop :=
  ∀ n, P10916635054232510607.a n = (A119332 n : ℚ)

end A119332

/-! ## A119332.P13727422450790108092

`a(n-4)/(1-1/2)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A119332.P13727422450790108092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  a (n - 4) / (1 - (1 : ℚ) / 2)

end

end A119332.P13727422450790108092

namespace A119332

/-- `a(n-4)/(1-1/2)` -/
def P13727422450790108092.Spec : Prop :=
  ∀ n, P13727422450790108092.a n = (A119332 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13727422450790108092.correct : P13727422450790108092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119332, Nat.add_sub_cancel, A119332.P13727422450790108092.a, A119332.P8049384746216734533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A119332

/-! ## A119332.P13243631743384796571

`A077957(floor(n/2))`
-/

namespace A119332.P13243631743384796571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 ⌊(n : ℚ) / 2⌋.toNat

end

end A119332.P13243631743384796571

namespace A119332

/-- `A077957(floor(n/2))` -/
def P13243631743384796571.Spec : Prop :=
  ∀ n, P13243631743384796571.a n = A119332 n

end A119332

/-! ## A119332.P2438261942319944034

`∑[∑[∏[A164117(n)]]]`
-/

namespace A119332.P2438261942319944034
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164117 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119332.P2438261942319944034

namespace A119332

/-- `∑[∑[∏[A164117(n)]]]` -/
def P2438261942319944034.Spec : Prop :=
  ∀ n, P2438261942319944034.a n = A119332 n

end A119332

/-! ## A119332.P12204815717647598379

`A131575(∑[char[2*n]])`
-/

namespace A119332.P12204815717647598379
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119332.P12204815717647598379

namespace A119332

/-- `A131575(∑[char[2*n]])` -/
def P12204815717647598379.Spec : Prop :=
  ∀ n, P12204815717647598379.a n = A119332 n

end A119332

/-! ## A119332.P7926737176410312553

`A077958(A057353(n))`
-/

namespace A119332.P7926737176410312553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077958 (A057353 n).toNat

end

end A119332.P7926737176410312553

namespace A119332

/-- `A077958(A057353(n))` -/
def P7926737176410312553.Spec : Prop :=
  ∀ n, P7926737176410312553.a n = A119332 n

end A119332

/-! ## A119332.P8482631540739819257

`A168090(A187321(n))`
-/

namespace A119332.P8482631540739819257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168090 (A187321 n).toNat

end

end A119332.P8482631540739819257

namespace A119332

/-- `A168090(A187321(n))` -/
def P8482631540739819257.Spec : Prop :=
  ∀ n, P8482631540739819257.a n = A119332 n

end A119332

/-! ## A119332.P1806175982980089195

`A052552(A004526(n))-1`
-/

namespace A119332.P1806175982980089195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 (A004526 n).toNat - 1

end

end A119332.P1806175982980089195

namespace A119332

/-- `A052552(A004526(n))-1` -/
def P1806175982980089195.Spec : Prop :=
  ∀ n, P1806175982980089195.a n = A119332 n

end A119332

/-! ## A119332.P2165442726759011486

`A133872(n)*A200675(n)`
-/

namespace A119332.P2165442726759011486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n * A200675 n

end

end A119332.P2165442726759011486

namespace A119332

/-- `A133872(n)*A200675(n)` -/
def P2165442726759011486.Spec : Prop :=
  ∀ n, P2165442726759011486.a n = A119332 n

end A119332

/-! ## A119332.P6527576256998527670

`lcm(A128130(n), A200675(n))`
-/

namespace A119332.P6527576256998527670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A128130 n) (A200675 n)

end

end A119332.P6527576256998527670

namespace A119332

/-- `lcm(A128130(n), A200675(n))` -/
def P6527576256998527670.Spec : Prop :=
  ∀ n, (P6527576256998527670.a n : ℤ) = A119332 n

end A119332

/-! ## A119332.P14990171847504505263

`A052552(A052928(n)/2)-1`
-/

namespace A119332.P14990171847504505263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 (SequenceMachineLib.roundAway ((A052928 n : ℚ) / 2)).toNat - 1

end

end A119332.P14990171847504505263

namespace A119332

/-- `A052552(A052928(n)/2)-1` -/
def P14990171847504505263.Spec : Prop :=
  ∀ n, P14990171847504505263.a n = A119332 n

end A119332

/-! ## A119332.P18286363734048596152

`and(A200675(n+2), A200675(n))`
-/

namespace A119332.P18286363734048596152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A200675 (n + 2)) (A200675 n)

end

end A119332.P18286363734048596152

namespace A119332

/-- `and(A200675(n+2), A200675(n))` -/
def P18286363734048596152.Spec : Prop :=
  ∀ n, P18286363734048596152.a n = A119332 n

end A119332

/-! ## A119332.P15967513240585012407

`A131575(ceil((n+1)/2)+2)/2`
-/

namespace A119332.P15967513240585012407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131575 (⌈(n + 1 : ℚ) / 2⌉ + 2).toNat : ℚ) / 2

end

end A119332.P15967513240585012407

namespace A119332

/-- `A131575(ceil((n+1)/2)+2)/2` -/
def P15967513240585012407.Spec : Prop :=
  ∀ n, P15967513240585012407.a n = (A119332 n : ℚ)

end A119332

/-! ## A119332.P5514599133014198350

`A077957(A004526(n)+2)/2`
-/

namespace A119332.P5514599133014198350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077957 (A004526 n + 2).toNat : ℚ) / 2

end

end A119332.P5514599133014198350

namespace A119332

/-- `A077957(A004526(n)+2)/2` -/
def P5514599133014198350.Spec : Prop :=
  ∀ n, P5514599133014198350.a n = (A119332 n : ℚ)

end A119332

/-! ## A119332.P9949143850287248621

`A060546(A008619(n))-A016116(A008619(n))`
-/

namespace A119332.P9949143850287248621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (A008619 n).toNat - A016116 (A008619 n).toNat

end

end A119332.P9949143850287248621

namespace A119332

/-- `A060546(A008619(n))-A016116(A008619(n))` -/
def P9949143850287248621.Spec : Prop :=
  ∀ n, P9949143850287248621.a n = A119332 n

end A119332

/-!
# A119335: Number triangle T(n,k) = Sum_{j=0..n-k} C(k,3j)*C(n-k,3j).

The programs for A119335, there is no canonical definition to state claims against.
-/

/-! ## A119335.P10568791893448662775

`A114225(n)-A004247(n)`
-/

namespace A119335.P10568791893448662775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114225 n - A004247 n

end

end A119335.P10568791893448662775

/-! ## A119335.P9070089792752148814

`A099384(A122083(n))`
-/

namespace A119335.P9070089792752148814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099384 (A122083 n).toNat

end

end A119335.P9070089792752148814

/-! ## A119335.P2416350955025497499

`A124148(A132737(n))`
-/

namespace A119335.P2416350955025497499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124148 (A132737 n).toNat

end

end A119335.P2416350955025497499

/-! ## A119335.P6427739862861150471

`A135362(A123610(n))`
-/

namespace A119335.P6427739862861150471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135362 (A123610 n).toNat

end

end A119335.P6427739862861150471

/-!
# A119336: Expansion of (1-x)^4/((1-x)^6 - x^6).

The programs for A119336, the canonical program `A119336.P17317176141174688887` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119336 has offset 0).

The definition of A119336 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x+6x^2-4x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5))` (program `A119336.P17317176141174688887`, by `A119336.P17317176141174688887.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119336.P17317176141174688887

`ogf((1-4x+6x^2-4x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119336

/-- `ogf((1-4x+6x^2-4x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5))` -/
def P17317176141174688887.Spec : Prop :=
  ∀ n, P17317176141174688887.a n = A119336 n

theorem P17317176141174688887.correct : P17317176141174688887.Spec := by
  intro n
  simp only [A119336]

end A119336

/-! ## A119336.P1301953277354356494

`∑{#}[floor(n/6), C(n+1, 6*#+1)]`
-/

namespace A119336.P1301953277354356494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) (6 * k + 1)

end

end A119336.P1301953277354356494

namespace A119336

/-- `∑{#}[floor(n/6), C(n+1, 6*#+1)]` -/
def P1301953277354356494.Spec : Prop :=
  ∀ n, (P1301953277354356494.a n : ℤ) = A119336 n

end A119336

/-! ## A119336.P9938671660412629344

`∑[A306847(n)]`
-/

namespace A119336.P9938671660412629344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119336.P9938671660412629344

namespace A119336

/-- `∑[A306847(n)]` -/
def P9938671660412629344.Spec : Prop :=
  ∀ n, P9938671660412629344.a n = A119336 n

end A119336

/-! ## A119336.P11624329244561536285

`A306847(n+1)+A134581(n)`
-/

namespace A119336.P11624329244561536285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306847 (n + 1) + A134581 n

end

end A119336.P11624329244561536285

namespace A119336

/-- `A306847(n+1)+A134581(n)` -/
def P11624329244561536285.Spec : Prop :=
  ∀ n, P11624329244561536285.a n = A119336 n

end A119336

/-! ## A119336.P1883689935387922362

`A129339(n+1)-A227430(n)`
-/

namespace A119336.P1883689935387922362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129339 (n + 1) - A227430 n

end

end A119336.P1883689935387922362

namespace A119336

/-- `A129339(n+1)-A227430(n)` -/
def P1883689935387922362.Spec : Prop :=
  ∀ n, P1883689935387922362.a n = A119336 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1883689935387922362.correct : P1883689935387922362.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P1883689935387922362.a, A119336.P17317176141174688887.a, A129339, A129339.P11906987138046098328.a, A227430, A227430.P17273937547975428656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119336

/-! ## A119336.P9510472837074572641

`A131023(n+1)-A290993(n)`
-/

namespace A119336.P9510472837074572641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131023 (n + 1) - A290993 n

end

end A119336.P9510472837074572641

namespace A119336

/-- `A131023(n+1)-A290993(n)` -/
def P9510472837074572641.Spec : Prop :=
  ∀ n, P9510472837074572641.a n = A119336 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9510472837074572641.correct : P9510472837074572641.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P9510472837074572641.a, A119336.P17317176141174688887.a, A131023, A131023.P11069583282047947206.a, A290993, A290993.P13518551992393626238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119336

/-! ## A119336.P8440357862998306798

`Δ[A227430(n+1)]`
-/

namespace A119336.P8440357862998306798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227430 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119336.P8440357862998306798

namespace A119336

/-- `Δ[A227430(n+1)]` -/
def P8440357862998306798.Spec : Prop :=
  ∀ n, P8440357862998306798.a n = A119336 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8440357862998306798.correct : P8440357862998306798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P8440357862998306798.f1, A119336.P8440357862998306798.a, A119336.P17317176141174688887.a, A227430, A227430.P17273937547975428656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119336

/-! ## A119336.P10359349714896401405

`∑[abs(Δ[Δ[A227430(n)]])]`
-/

namespace A119336.P10359349714896401405
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227430 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119336.P10359349714896401405

namespace A119336

/-- `∑[abs(Δ[Δ[A227430(n)]])]` -/
def P10359349714896401405.Spec : Prop :=
  ∀ n, P10359349714896401405.a n = A119336 n

end A119336

/-! ## A119336.P1864715397417955175

`A227430(n+2)-A227430(n+1)`
-/

namespace A119336.P1864715397417955175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227430 (n + 2) - A227430 (n + 1)

end

end A119336.P1864715397417955175

namespace A119336

/-- `A227430(n+2)-A227430(n+1)` -/
def P1864715397417955175.Spec : Prop :=
  ∀ n, P1864715397417955175.a n = A119336 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1864715397417955175.correct : P1864715397417955175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P1864715397417955175.a, A119336.P17317176141174688887.a, A227430, A227430.P17273937547975428656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119336

/-! ## A119336.P12856586839283774663

`6*a(n-1)-15*a(n-2)+20*a(n-3)-15*a(n-4)+6*a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A119336.P12856586839283774663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5] fun n a =>
  6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5)

end

end A119336.P12856586839283774663

namespace A119336

/-- `6*a(n-1)-15*a(n-2)+20*a(n-3)-15*a(n-4)+6*a(n-5)` -/
def P12856586839283774663.Spec : Prop :=
  ∀ n, P12856586839283774663.a n = A119336 n

/-- Found by the tactic `generating_function`. -/
theorem P12856586839283774663.correct : P12856586839283774663.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P12856586839283774663.a, A119336.P17317176141174688887.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A119336

/-! ## A119336.P3827249029468298445

`Δ[A024495(n+1)-A290993(n+1)]`
-/

namespace A119336.P3827249029468298445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024495 (n + 1) - A290993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119336.P3827249029468298445

namespace A119336

/-- `Δ[A024495(n+1)-A290993(n+1)]` -/
def P3827249029468298445.Spec : Prop :=
  ∀ n, P3827249029468298445.a n = A119336 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3827249029468298445.correct : P3827249029468298445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A119336, Nat.add_sub_cancel, A119336.P3827249029468298445.f1, A119336.P3827249029468298445.a, A119336.P17317176141174688887.a, A024495, A024495.P585404265063944700.a, A290993, A290993.P13518551992393626238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A119336

/-! ## A119336.P15905243043906830699

`Δ[Δ[A306847(n+1)-A057681(n+1)]]`
-/

namespace A119336.P15905243043906830699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306847 (n + 1) - A057681 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119336.P15905243043906830699

namespace A119336

/-- `Δ[Δ[A306847(n+1)-A057681(n+1)]]` -/
def P15905243043906830699.Spec : Prop :=
  ∀ n, P15905243043906830699.a n = A119336 n

end A119336

/-!
# A119337: Number triangle T(n,k)=sum{i=0..n, (-1)^(n-i)*C(n,i)*sum{j=0..i-k, C(k,3j)*C(i-k,3j)}}.

The programs for A119337, there is no canonical definition to state claims against.
-/

/-! ## A119337.P14375502069230079500

`(T(n-1,k-1)-T(n-1,k))%A093639(n)` with `a(0)=1`
-/

namespace A119337.P14375502069230079500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n) (A093639 n)

end

end A119337.P14375502069230079500

/-! ## A119337.P5725579555676550599

`T(-2, A111630(2*n+1)-2)+T(n-1,k-1)-T(n-1,k)` with `a(0)=1, a(1)=0`
-/

namespace A119337.P5725579555676550599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triAt a (-2) (A111630 (2 * n + 1) - 2) + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n

end

end A119337.P5725579555676550599

/-! ## A119337.P10709805345576103858

`A097805(n)*A106470(A185869(n+1))`
-/

namespace A119337.P10709805345576103858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n * A106470 (A185869 (n + 1)).toNat

end

end A119337.P10709805345576103858

/-! ## A119337.P7930038693373882623

`A062157(A327083(n+1))*A097805(n)`
-/

namespace A119337.P7930038693373882623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A327083 (n + 1)).toNat * A097805 n

end

end A119337.P7930038693373882623

/-!
# A119338: Table by antidiagonals: a(m,n) is the number of m-dimensional partitions of n up to conjugacy, for m >= 0, n >= 1.

The programs for A119338, there is no canonical definition to state claims against.
-/

/-! ## A119338.P2621424924803603732

`A119269(∑[char[∑[n]]]²-n)`
-/

namespace A119338.P2621424924803603732
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119269 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A119338.P2621424924803603732

/-! ## A119338.P2216615384523896320

`A308897(A265312(n))`
-/

namespace A119338.P2216615384523896320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308897 (A265312 n).toNat

end

end A119338.P2216615384523896320

/-! ## A119338.P13659856088635553578

`A289849(A267383(n))`
-/

namespace A119338.P13659856088635553578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289849 (A267383 n).toNat

end

end A119338.P13659856088635553578

/-! ## A119338.P14332406854049496163

`A132173(A263791(n+1))`
-/

namespace A119338.P14332406854049496163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132173 (A263791 (n + 1)).toNat

end

end A119338.P14332406854049496163

/-! ## A119338.P4359977357370503819

`A213251(A325201(n+1))`
-/

namespace A119338.P4359977357370503819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213251 (A325201 (n + 1)).toNat

end

end A119338.P4359977357370503819

/-!
# A119339: Triangle: number of exactly (m-1)-dimensional partitions of n, up to conjugacy, for n >= 1, m=n..1.

The programs for A119339, there is no canonical definition to state claims against.
-/

/-! ## A119339.P16896738590476349725

`A119270(gcd(A038722(1+n), A133089(n)))`
-/

namespace A119339.P16896738590476349725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119270 (Int.gcd (A038722 (1 + n)) (A133089 n))

end

end A119339.P16896738590476349725

/-! ## A119339.P16874266186805488733

`A119270(∑[char[∑[n]]]²-n)`
-/

namespace A119339.P16874266186805488733
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119270 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A119339.P16874266186805488733

/-! ## A119339.P15698380722324550713

`A177903(A343095(n))`
-/

namespace A119339.P15698380722324550713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177903 (A343095 n).toNat

end

end A119339.P15698380722324550713

/-! ## A119339.P77916974176052775

`A357186(A343097(n))`
-/

namespace A119339.P77916974176052775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357186 (A343097 n).toNat

end

end A119339.P77916974176052775

/-! ## A119339.P10378303820657129379

`A330957(A059299(n))`
-/

namespace A119339.P10378303820657129379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330957 (A059299 n).toNat

end

end A119339.P10378303820657129379

/-!
# A119340: Number of 5-dimensional partitions of n up to conjugacy.

The programs for A119340, there is no canonical definition to state claims against.
-/

/-! ## A119340.P9214108788268674834

`A232746(A137549(n))`
-/

namespace A119340.P9214108788268674834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A137549 n).toNat

end

end A119340.P9214108788268674834

/-! ## A119340.P16704334653579237603

`A337125(A352044(n))`
-/

namespace A119340.P16704334653579237603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337125 (A352044 n).toNat

end

end A119340.P16704334653579237603

/-! ## A119340.P10995760173593157733

`A320456(A068330(n+1))`
-/

namespace A119340.P10995760173593157733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320456 (A068330 (n + 1)).toNat

end

end A119340.P10995760173593157733

/-! ## A119340.P2527948920930258824

`A172471(or(1, A122447(n)))`
-/

namespace A119340.P2527948920930258824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (Int.lor 1 (A122447 n)).toNat

end

end A119340.P2527948920930258824

/-! ## A119340.P4488485251025253499

`A003056(floor(sqrt(A220352(n))))`
-/

namespace A119340.P4488485251025253499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.sqrt (A220352 n)).toNat

end

end A119340.P4488485251025253499

/-!
# A119341: Number of 6-dimensional partitions of n up to conjugacy.

The programs for A119341, there is no canonical definition to state claims against.
-/

/-! ## A119341.P11579934292777671538

`Δ[∑[A119342(n)]-A119268(n)]`
-/

namespace A119341.P11579934292777671538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119342 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A119268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119341.P11579934292777671538

/-! ## A119341.P17787489147964320448

`A119342(n+1)-Δ[A119268(n)]`
-/

namespace A119341.P17787489147964320448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119342 (n + 1) - (f1 (n + 1) - f1 n)

end

end A119341.P17787489147964320448

/-! ## A119341.P6460790211078457129

`A119342(n+1)+A119268(n)-A119268(n+1)`
-/

namespace A119341.P6460790211078457129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119342 (n + 1) + (A119268 n - A119268 (n + 1))

end

end A119341.P6460790211078457129

/-! ## A119341.P6975581908988881860

`A119268(n)-log2((2^C(n, 10))!)-A326598(n+1)`
-/

namespace A119341.P6975581908988881860
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A119268 n : ℝ) - Real.logb 2 (Nat.factorial (2 ^ Nat.choose n 10) : ℝ) - (A326598 (n + 1) : ℝ)

end

end A119341.P6975581908988881860

/-! ## A119341.P11642818233494087757

`A119342(n)-A340998(A000786(n))`
-/

namespace A119341.P11642818233494087757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119342 n - A340998 ((A000786 n).toNat + 140)

end

end A119341.P11642818233494087757

/-!
# A119342: Number of 7-dimensional partitions of n up to conjugacy.

The programs for A119342, there is no canonical definition to state claims against.
-/

/-! ## A119342.P2129361590500130562

`A119268(n)-log2((2^C(n, 10))!)`
-/

namespace A119342.P2129361590500130562
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A119268 n : ℝ) - Real.logb 2 (Nat.factorial (2 ^ Nat.choose n 10) : ℝ)

end

end A119342.P2129361590500130562

/-! ## A119342.P2939014876253761570

`A157271(A004148(n)+A000786(n))`
-/

namespace A119342.P2939014876253761570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A004148 n + A000786 n).toNat

end

end A119342.P2939014876253761570

/-! ## A119342.P3197088885809905732

`A119268(n)-A000035(A130662(n))`
-/

namespace A119342.P3197088885809905732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119268 n - A000035 (A130662 n).toNat

end

end A119342.P3197088885809905732

/-! ## A119342.P75004280710240914

`A119268(n)-A010051(A248873(n))`
-/

namespace A119342.P75004280710240914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119268 n - A010051 (A248873 n).toNat

end

end A119342.P75004280710240914

/-! ## A119342.P14254223876938500135

`A119268(n)-A286044(A000085(n))`
-/

namespace A119342.P14254223876938500135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119268 n - A286044 (A000085 n).toNat

end

end A119342.P14254223876938500135

/-!
# A119344: Integer lengths of Theodorus-primes: numbers n such that the concatenation of the first n decimal digits of the Theodorus's constant sqrt(3) is prime.

The programs for A119344, there is no canonical definition to state claims against.
-/

/-! ## A119344.P6079588384626120119

`filter[A229550(n+1), A335617(#)]`
-/

namespace A119344.P6079588384626120119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A335617 (f1 j).toNat = 1) n)

end

end A119344.P6079588384626120119

/-!
# A119345: Numbers having exactly one representation as sum of two triangular numbers.

The programs for A119345, the canonical program `A119345.P15651874011805489413` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119345 has offset 1).

The definition of A119345 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119345.P15651874011805489413

`eq[1, A052343(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A119345

/-- `eq[1, A052343(n)]` -/
def P15651874011805489413.Spec : Prop :=
  ∀ n, (P15651874011805489413.a n : ℤ) = A119345 (n + 1)

theorem P15651874011805489413.correct : P15651874011805489413.Spec := by
  intro n
  simp only [A119345, Nat.add_sub_cancel]

end A119345

/-! ## A119345.P14172958254997025472

`eq[1, row(A008441(n))]`
-/

namespace A119345.P14172958254997025472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A008441 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119345.P14172958254997025472

namespace A119345

/-- `eq[1, row(A008441(n))]` -/
def P14172958254997025472.Spec : Prop :=
  ∀ n, (P14172958254997025472.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P18110930585138577045

`floor(A125018(1+n)/4)`
-/

namespace A119345.P18110930585138577045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A125018 (1 + n) : ℚ) / 4⌋

end

end A119345.P18110930585138577045

namespace A119345

/-- `floor(A125018(1+n)/4)` -/
def P18110930585138577045.Spec : Prop :=
  ∀ n, P18110930585138577045.a n = A119345 (n + 1)

end A119345

/-! ## A119345.P12384038816251481090

`(A125018(n+1)-1)/4`
-/

namespace A119345.P12384038816251481090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125018 (n + 1) - 1 : ℚ) / 4

end

end A119345.P12384038816251481090

namespace A119345

/-- `(A125018(n+1)-1)/4` -/
def P12384038816251481090.Spec : Prop :=
  ∀ n, P12384038816251481090.a n = (A119345 (n + 1) : ℚ)

end A119345

/-! ## A119345.P1028967754852897626

`eq[1, ceil(A129447(2*n)/2)]`
-/

namespace A119345.P1028967754852897626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A129447 (2 * n) : ℚ) / 2⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P1028967754852897626

namespace A119345

/-- `eq[1, ceil(A129447(2*n)/2)]` -/
def P1028967754852897626.Spec : Prop :=
  ∀ n, (P1028967754852897626.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P9691132033352041220

`eq[1, round(A125079(2*n)/2)]`
-/

namespace A119345.P9691132033352041220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A125079 (2 * n) : ℚ) / 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P9691132033352041220

namespace A119345

/-- `eq[1, round(A125079(2*n)/2)]` -/
def P9691132033352041220.Spec : Prop :=
  ∀ n, (P9691132033352041220.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P11578943046053793282

`lt[A067661(abs(A134343(n))), 1]`
-/

namespace A119345.P11578943046053793282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 |A134343 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A119345.P11578943046053793282

namespace A119345

/-- `lt[A067661(abs(A134343(n))), 1]` -/
def P11578943046053793282.Spec : Prop :=
  ∀ n, (P11578943046053793282.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P12496770121435831826

`eq[1, A000045(A129447(2*n))]`
-/

namespace A119345.P12496770121435831826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A129447 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P12496770121435831826

namespace A119345

/-- `eq[1, A000045(A129447(2*n))]` -/
def P12496770121435831826.Spec : Prop :=
  ∀ n, (P12496770121435831826.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P18349387212642757298

`eq[1, A052344(n)+A010054(n)]`
-/

namespace A119345.P18349387212642757298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 n + A010054 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P18349387212642757298

namespace A119345

/-- `eq[1, A052344(n)+A010054(n)]` -/
def P18349387212642757298.Spec : Prop :=
  ∀ n, (P18349387212642757298.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P15032616230978964246

`eq[2, A008441(n)+A005369(n)]`
-/

namespace A119345.P15032616230978964246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n + A005369 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P15032616230978964246

namespace A119345

/-- `eq[2, A008441(n)+A005369(n)]` -/
def P15032616230978964246.Spec : Prop :=
  ∀ n, (P15032616230978964246.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P7109707241239590192

`∪[A005098(n+1), A125020(n+1)]`
-/

namespace A119345.P7109707241239590192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119345.P7109707241239590192

namespace A119345

/-- `∪[A005098(n+1), A125020(n+1)]` -/
def P7109707241239590192.Spec : Prop :=
  ∀ n, (P7109707241239590192.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P7569850442710690987

`∪[A125020(n+1), A364868(n+1)]`
-/

namespace A119345.P7569850442710690987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119345.P7569850442710690987

namespace A119345

/-- `∪[A125020(n+1), A364868(n+1)]` -/
def P7569850442710690987.Spec : Prop :=
  ∀ n, (P7569850442710690987.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P7382222989044865419

`eq[A001055(A008441(n)+2), A008441(n)]`
-/

namespace A119345.P7382222989044865419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A008441 n + 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119345.P7382222989044865419

namespace A119345

/-- `eq[A001055(A008441(n)+2), A008441(n)]` -/
def P7382222989044865419.Spec : Prop :=
  ∀ n, (P7382222989044865419.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P12571583949345520553

`eq[A000108(A138741(2*n)), A138741(2*n)]`
-/

namespace A119345.P12571583949345520553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A138741 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138741 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119345.P12571583949345520553

namespace A119345

/-- `eq[A000108(A138741(2*n)), A138741(2*n)]` -/
def P12571583949345520553.Spec : Prop :=
  ∀ n, (P12571583949345520553.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P3127544567172106609

`record[A020756(n+1)/A052343(A020756(n+1))]`
-/

namespace A119345.P3127544567172106609
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020756 (n + 1) : ℚ) / (A052343 (A020756 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119345.P3127544567172106609

namespace A119345

/-- `record[A020756(n+1)/A052343(A020756(n+1))]` -/
def P3127544567172106609.Spec : Prop :=
  ∀ n, P3127544567172106609.a n = (A119345 (n + 1) : ℚ)

end A119345

/-! ## A119345.P12750383524194149367

`eq[1, A000161(4*n+1)]`
-/

namespace A119345.P12750383524194149367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (4 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P12750383524194149367

namespace A119345

/-- `eq[1, A000161(4*n+1)]` -/
def P12750383524194149367.Spec : Prop :=
  ∀ n, (P12750383524194149367.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P1583613549812937333

`eq[1, A025435(4*n+1)]`
-/

namespace A119345.P1583613549812937333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (4 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119345.P1583613549812937333

namespace A119345

/-- `eq[1, A025435(4*n+1)]` -/
def P1583613549812937333.Spec : Prop :=
  ∀ n, (P1583613549812937333.a n : ℤ) = A119345 (n + 1)

end A119345

/-! ## A119345.P931873810991950014

`eq[2, A000925(2*n+1)]/2`
-/

namespace A119345.P931873810991950014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A119345.P931873810991950014

namespace A119345

/-- `eq[2, A000925(2*n+1)]/2` -/
def P931873810991950014.Spec : Prop :=
  ∀ n, P931873810991950014.a n = (A119345 (n + 1) : ℚ)

end A119345

/-! ## A119345.P15512384391749662912

`eq[2*n+1, A143574(2*n+1)]/2`
-/

namespace A119345.P15512384391749662912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143574 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A119345.P15512384391749662912

namespace A119345

/-- `eq[2*n+1, A143574(2*n+1)]/2` -/
def P15512384391749662912.Spec : Prop :=
  ∀ n, P15512384391749662912.a n = (A119345 (n + 1) : ℚ)

end A119345

/-! ## A119345.P3204619783396442098

`A002265(A125018(n+1))`
-/

namespace A119345.P3204619783396442098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A125018 (n + 1)).toNat

end

end A119345.P3204619783396442098

namespace A119345

/-- `A002265(A125018(n+1))` -/
def P3204619783396442098.Spec : Prop :=
  ∀ n, P3204619783396442098.a n = A119345 (n + 1)

end A119345

/-!
# A119346: Sequence of nim-values for the game in which two players alternately cut off one inch or root two inches from a piece of string of length n. Player who runs out of string loses.

The programs for A119346, there is no canonical definition to state claims against.
-/

/-! ## A119346.P8363539503377539372

`C(A190483(n), a(n-1))` with `a(0)=0`
-/

namespace A119346.P8363539503377539372
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.choose (A190483 n).toNat (a (n - 1))

end

end A119346.P8363539503377539372

/-! ## A119346.P579538911503570477

`C(A190487(n), a(n-1))` with `a(0)=0`
-/

namespace A119346.P579538911503570477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.choose (A190487 n).toNat (a (n - 1))

end

end A119346.P579538911503570477

/-! ## A119346.P16093735073439185340

`(1-A188037(n))*A002577(a(n-1))` with `a(0)=0`
-/

namespace A119346.P16093735073439185340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (1 - A188037 n) * A002577 (a (n - 1)).toNat

end

end A119346.P16093735073439185340

/-! ## A119346.P9725166642772832355

`(1-A188037(n))*A026776(a(n-1))` with `a(0)=0`
-/

namespace A119346.P9725166642772832355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (1 - A188037 n) * A026776 (a (n - 1)).toNat

end

end A119346.P9725166642772832355

/-! ## A119346.P1365882666156530355

`(1-A188037(n))*A049622(a(n-1))` with `a(0)=0`
-/

namespace A119346.P1365882666156530355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (1 - A188037 n) * A049622 (a (n - 1)).toNat

end

end A119346.P1365882666156530355

/-!
# A119347: Number of distinct sums of distinct divisors of n. Here 0 (as the sum of an empty subset) is excluded from the count.

The programs for A119347, there is no canonical definition to state claims against.
-/

/-! ## A119347.P2281605881791908189

`A308605(n+1)-1`
-/

namespace A119347.P2281605881791908189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308605 (n + 1) - 1

end

end A119347.P2281605881791908189

/-! ## A119347.P588519966156508121

`2*A237290(n+1)/A000203(n+1)-1`
-/

namespace A119347.P588519966156508121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A237290 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ)) - 1

end

end A119347.P588519966156508121

/-! ## A119347.P12029303166135014745

`∑{d}[1+n, A378596(#)]`
-/

namespace A119347.P12029303166135014745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A378596 d

end

end A119347.P12029303166135014745

/-! ## A119347.P6601413212278658788

`A378447(n+1)+A193279(n+1)`
-/

namespace A119347.P6601413212278658788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378447 (n + 1) + A193279 (n + 1)

end

end A119347.P6601413212278658788

/-! ## A119347.P5504670051853060974

`A000203(n+1)-A378450(n+1)`
-/

namespace A119347.P5504670051853060974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A378450 (n + 1)

end

end A119347.P5504670051853060974

/-! ## A119347.P4391226773509225208

`A088580(n+1)-(A378450(n+1)+1)`
-/

namespace A119347.P4391226773509225208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A378450 (n + 1) + 1)

end

end A119347.P4391226773509225208

/-! ## A119347.P8629198349777992151

`2*A237290(n+1)/∑[A340793(n+1)]-1`
-/

namespace A119347.P8629198349777992151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A237290 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)) - 1

end

end A119347.P8629198349777992151

/-! ## A119347.P5536430582469530433

`A023443(A308605(n+1))`
-/

namespace A119347.P5536430582469530433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A308605 (n + 1)).toNat

end

end A119347.P5536430582469530433

/-! ## A119347.P9079587291240492565

`A289207(2/A000203(n+1)*A237290(n+1)+1)`
-/

namespace A119347.P9079587291240492565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (SequenceMachineLib.roundAway (2 / (A000203 (n + 1) : ℚ) * (A237290 (n + 1) : ℚ) + 1)).toNat

end

end A119347.P9079587291240492565

/-!
# A119349: Denominators of expansion of Jacobi nome q in parameter m.

The programs for A119349, there is no canonical definition to state claims against.
-/

/-! ## A119349.P1267391417858207516

`record[and(A070004(n+1), A360039(n+1))]`
-/

namespace A119349.P1267391417858207516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A070004 (n + 1)) (A360039 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119349.P1267391417858207516

/-! ## A119349.P8105111057894859181

`record[and(A026532(n+1), A360039(n+2))]`
-/

namespace A119349.P8105111057894859181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026532 (n + 1)) (A360039 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119349.P8105111057894859181

/-! ## A119349.P11683878449357675143

`A029748(eq[A073636(n+1), A265373(n+1)])`
-/

namespace A119349.P11683878449357675143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265373 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A119349.P11683878449357675143

/-!
# A119350: First differences of A118374.

The programs for A119350, there is no canonical definition to state claims against.
-/

/-! ## A119350.P3782187200578622214

`Δ[A118374(1+n)]`
-/

namespace A119350.P3782187200578622214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118374 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119350.P3782187200578622214

/-! ## A119350.P4562964897410045267

`Δ[record[A118374(A020986(n))]]`
-/

namespace A119350.P4562964897410045267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118374 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119350.P4562964897410045267

/-! ## A119350.P5054093263978846327

`Δ[record[A118374(A193739(n))]]`
-/

namespace A119350.P5054093263978846327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118374 (A193739 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119350.P5054093263978846327

/-! ## A119350.P4805340920751163686

`A118374(n+2)-A118374(n+1)`
-/

namespace A119350.P4805340920751163686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118374 (n + 2) - A118374 (n + 1)

end

end A119350.P4805340920751163686

/-! ## A119350.P17490928833378952217

`Δ[A118374(-xor(n, -1))%A017497(n)]`
-/

namespace A119350.P17490928833378952217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118374 (-Int.xor (n : ℤ) (-1)).toNat) (A017497 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119350.P17490928833378952217

/-!
# A119351: Indices k of prime palindromic numbers formed by taking k digits in the decimal expansion of Pi and reflecting about the last digit.

The programs for A119351, there is no canonical definition to state claims against.
-/

/-! ## A119351.P3045171839364105519

`or(n+1, A038516(A008965(n+1)))`
-/

namespace A119351.P3045171839364105519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A038516 (A008965 (n + 1)).toNat)

end

end A119351.P3045171839364105519

/-!
# A119352: Smallest base b > 1 such that n in base b uses no digit b-1.

The programs for A119352, there is no canonical definition to state claims against.
-/

/-! ## A119352.P7067885495265246892

`A318928(A308076(n+1))+A176137(n)`
-/

namespace A119352.P7067885495265246892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318928 (A308076 (n + 1)).toNat + A176137 n

end

end A119352.P7067885495265246892

/-! ## A119352.P1920881295903214407

`A320110(n+1)+A036987(A189866(n+1))`
-/

namespace A119352.P1920881295903214407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320110 (n + 1) + A036987 (A189866 (n + 1)).toNat

end

end A119352.P1920881295903214407

/-! ## A119352.P146887962665979742

`A231555(n+1)+A000034(A300913(n))`
-/

namespace A119352.P146887962665979742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231555 (n + 1) + A000034 (A300913 n).toNat

end

end A119352.P146887962665979742

/-!
# A119354: Smallest number which does not use digit n-1 written in base n, but does use digit b-1 written in base b for any 1<b<n.

The programs for A119354, there is no canonical definition to state claims against.
-/

/-! ## A119354.P12082266540959648961

`fo[A119352(n)-2]`
-/

namespace A119354.P12082266540959648961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119352 n - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A119354.P12082266540959648961

/-! ## A119354.P16781539317227544870

`A236308(A130583(n+1))`
-/

namespace A119354.P16781539317227544870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236308 (A130583 (n + 1)).toNat

end

end A119354.P16781539317227544870

/-! ## A119354.P10465135305245959725

`∑[∑[A005128(A003436(n))]]`
-/

namespace A119354.P10465135305245959725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005128 (A003436 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A119354.P10465135305245959725

/-!
# A119356: Numbers k such that A000330(k) is squarefree.

The programs for A119356, the canonical program `A119356.P3512215726050706340` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119356 has offset 1).

The definition of A119356 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5029 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119356.P3512215726050706340

`eq[1, A375970(1+n)]+1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A119356

/-- `eq[1, A375970(1+n)]+1` -/
def P3512215726050706340.Spec : Prop :=
  ∀ n, (P3512215726050706340.a n : ℤ) = A119356 (n + 1)

theorem P3512215726050706340.correct : P3512215726050706340.Spec := by
  intro n
  simp only [A119356, Nat.add_sub_cancel]

end A119356

/-! ## A119356.P12409082600778548557

`record[(n+1)/A375970(n+1)]`
-/

namespace A119356.P12409082600778548557
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A375970 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119356.P12409082600778548557

namespace A119356

/-- `record[(n+1)/A375970(n+1)]` -/
def P12409082600778548557.Spec : Prop :=
  ∀ n, P12409082600778548557.a n = (A119356 (n + 1) : ℚ)

end A119356

/-! ## A119356.P9932069559526981324

`eq[∑[n²], ∏{p}[∑[n²], #]]`
-/

namespace A119356.P9932069559526981324
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A119356.P9932069559526981324

namespace A119356

/-- `eq[∑[n²], ∏{p}[∑[n²], #]]` -/
def P9932069559526981324.Spec : Prop :=
  ∀ n, (P9932069559526981324.a n : ℤ) = A119356 (n + 1)

end A119356

/-! ## A119356.P1823568287603292651

`record[(n+1)/∏{e}[∑[(n+1)²], #]]`
-/

namespace A119356.P1823568287603292651
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119356.P1823568287603292651

namespace A119356

/-- `record[(n+1)/∏{e}[∑[(n+1)²], #]]` -/
def P1823568287603292651.Spec : Prop :=
  ∀ n, P1823568287603292651.a n = (A119356 (n + 1) : ℚ)

end A119356

/-! ## A119356.P7370199303051614181

`record[root(n+1, ∏{e}[∑[(n+1)²], #])]`
-/

namespace A119356.P7370199303051614181
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (1 / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119356.P7370199303051614181

namespace A119356

/-- `record[root(n+1, ∏{e}[∑[(n+1)²], #])]` -/
def P7370199303051614181.Spec : Prop :=
  ∀ n, P7370199303051614181.a n = (A119356 (n + 1) : ℝ)

end A119356

/-!
# A119357: Numbers k for which there exist two distinct subsets of the set of divisors of k having the same sum.

The programs for A119357, there is no canonical definition to state claims against.
-/

/-! ## A119357.P16474889047064781175

`lt[1, A308608(1+n)]+1`
-/

namespace A119357.P16474889047064781175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A119357.P16474889047064781175

/-! ## A119357.P1205902876565642221

`lt[1, A369875(n+1)]+1`
-/

namespace A119357.P1205902876565642221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369875 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A119357.P1205902876565642221

/-! ## A119357.P845929046840503510

`lt[1, A308608(A028310(n))]`
-/

namespace A119357.P845929046840503510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A119357.P845929046840503510

/-! ## A119357.P11132540750684764027

`lt[1, A308608(A000007(n)+n)]`
-/

namespace A119357.P11132540750684764027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A119357.P11132540750684764027

/-! ## A119357.P9955682112200793791

`lt[1, A308608(A020761(n)+n)]`
-/

namespace A119357.P9955682112200793791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (A020761 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A119357.P9955682112200793791

/-! ## A119357.P12486569061361251637

`lt[1, A308608(or(n, A020761(n)))]`
-/

namespace A119357.P12486569061361251637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (Int.lor (n : ℤ) (A020761 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A119357.P12486569061361251637

/-! ## A119357.P3592096182235321787

`lt[1, A308608(A233583(n+1))]`
-/

namespace A119357.P3592096182235321787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308608 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A119357.P3592096182235321787

/-! ## A119357.P7656575704922934302

`∪[A023196(n+1), A307222(n+1)]`
-/

namespace A119357.P7656575704922934302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023196 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119357.P7656575704922934302

/-! ## A119357.P4919450925727165410

`∪[A177052(n+1), A307222(n+1)]`
-/

namespace A119357.P4919450925727165410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119357.P4919450925727165410

/-! ## A119357.P7915131965600841679

`∪[A307222(n+1), A326133(n+1)]`
-/

namespace A119357.P7915131965600841679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119357.P7915131965600841679

/-! ## A119357.P11647223878295971093

`∪[A307222(n+1), A376880(n+1)]`
-/

namespace A119357.P11647223878295971093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A119357.P11647223878295971093

/-!
# A119358: Number of n-element subsets of [2n] having an even sum.

The programs for A119358, the canonical program `A119358.P3975795803650896372` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119358 has offset 0).

The definition of A119358 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A119326, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A119358.P8555323691548215495

`A282011(C(2*n+1, 2)+n)`
-/

namespace A119358.P8555323691548215495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282011 (Nat.choose (2 * n + 1) 2 + n)

end

end A119358.P8555323691548215495

namespace A119358

/-- `A282011(C(2*n+1, 2)+n)` -/
def P8555323691548215495.Spec : Prop :=
  ∀ n, P8555323691548215495.a n = A119358 n

end A119358

/-! ## A119358.P3975795803650896372

`A119326(C(2*n+1, 2)+n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A119358

/-- `A119326(C(2*n+1, 2)+n)` -/
def P3975795803650896372.Spec : Prop :=
  ∀ n, P3975795803650896372.a n = A119358 n

theorem P3975795803650896372.correct : P3975795803650896372.Spec := by
  intro n
  simp only [A119358]

end A119358

/-! ## A119358.P3227495746707952366

`∑{#}[n, C(n, 2*#)²]`
-/

namespace A119358.P3227495746707952366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k) ^ 2

end

end A119358.P3227495746707952366

namespace A119358

/-- `∑{#}[n, C(n, 2*#)²]` -/
def P3227495746707952366.Spec : Prop :=
  ∀ n, (P3227495746707952366.a n : ℤ) = A119358 n

end A119358

/-! ## A119358.P12872326835623232963

`∑{#}[n, C(n, 2*#)^2]`
-/

namespace A119358.P12872326835623232963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k) ^ 2

end

end A119358.P12872326835623232963

namespace A119358

/-- `∑{#}[n, C(n, 2*#)^2]` -/
def P12872326835623232963.Spec : Prop :=
  ∀ n, (P12872326835623232963.a n : ℤ) = A119358 n

end A119358

/-! ## A119358.P9030520660360888143

`A000984(n)-A110145(n)`
-/

namespace A119358.P9030520660360888143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n - A110145 n

end

end A119358.P9030520660360888143

namespace A119358

/-- `A000984(n)-A110145(n)` -/
def P9030520660360888143.Spec : Prop :=
  ∀ n, P9030520660360888143.a n = A119358 n

end A119358

/-! ## A119358.P6245152174146868410

`record[A126869(n)]-A110145(n)`
-/

namespace A119358.P6245152174146868410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A110145 n

end

end A119358.P6245152174146868410

namespace A119358

/-- `record[A126869(n)]-A110145(n)` -/
def P6245152174146868410.Spec : Prop :=
  ∀ n, P6245152174146868410.a n = A119358 n

end A119358

/-! ## A119358.P16320308232951833546

`record[A126930(n)]-A110145(n)`
-/

namespace A119358.P16320308232951833546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A110145 n

end

end A119358.P16320308232951833546

namespace A119358

/-- `record[A126930(n)]-A110145(n)` -/
def P16320308232951833546.Spec : Prop :=
  ∀ n, P16320308232951833546.a n = A119358 n

end A119358

/-! ## A119358.P7811948155128562562

`A001405(2*n)-A110145(n)`
-/

namespace A119358.P7811948155128562562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 (2 * n) - A110145 n

end

end A119358.P7811948155128562562

namespace A119358

/-- `A001405(2*n)-A110145(n)` -/
def P7811948155128562562.Spec : Prop :=
  ∀ n, P7811948155128562562.a n = A119358 n

end A119358

/-! ## A119358.P17872183578436565807

`A126869(2*n)-A110145(n)`
-/

namespace A119358.P17872183578436565807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 (2 * n) - A110145 n

end

end A119358.P17872183578436565807

namespace A119358

/-- `A126869(2*n)-A110145(n)` -/
def P17872183578436565807.Spec : Prop :=
  ∀ n, P17872183578436565807.a n = A119358 n

end A119358

/-! ## A119358.P2267873498680285008

`A126930(2*n)-A110145(n)`
-/

namespace A119358.P2267873498680285008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 (2 * n) - A110145 n

end

end A119358.P2267873498680285008

namespace A119358

/-- `A126930(2*n)-A110145(n)` -/
def P2267873498680285008.Spec : Prop :=
  ∀ n, P2267873498680285008.a n = A119358 n

end A119358

/-! ## A119358.P5604986017702134280

`A282011(∑[4*n])`
-/

namespace A119358.P5604986017702134280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282011 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119358.P5604986017702134280

namespace A119358

/-- `A282011(∑[4*n])` -/
def P5604986017702134280.Spec : Prop :=
  ∀ n, P5604986017702134280.a n = A119358 n

end A119358

/-!
# A119359: Central coefficients of number triangle A119326.

The programs for A119359, there is no canonical definition to state claims against.
-/

/-! ## A119359.P16220670599428246776

`A119326(∑[4*n]+1)%(4^n)`
-/

namespace A119359.P16220670599428246776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119326 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (4 ^ n : ℤ)

end

end A119359.P16220670599428246776

/-! ## A119359.P6587728075920647348

`char[A007318(n)]*A119326(∑[4*n]+1)`
-/

namespace A119359.P6587728075920647348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A119326 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A119359.P6587728075920647348

/-! ## A119359.P7810608907022129546

`A119326(∑[4*n]+1)+A008683(2*(n+1)²)`
-/

namespace A119359.P7810608907022129546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119326 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + A008683 (2 * (n + 1) ^ 2)

end

end A119359.P7810608907022129546

/-! ## A119359.P8611288415346027500

`A001221(2-C(2, n+2))*A119326(∑[4*n]+1)`
-/

namespace A119359.P8611288415346027500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (2 - Nat.choose 2 (n + 2)) * A119326 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A119359.P8611288415346027500

/-! ## A119359.P6191615639764109945

`A001222(2-C(2, n+2))*A119326(∑[4*n]+1)`
-/

namespace A119359.P6191615639764109945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 - Nat.choose 2 (n + 2)) * A119326 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A119359.P6191615639764109945

/-!
# A119360: a(n) = Sum_{k=1..n} (k! mod n).

The programs for A119360, the canonical program `A119360.P11835918828933582844` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119360 has offset 1).

The definition of A119360 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (#+1)!%(n+1)]` (program `A119360.P11835918828933582844`, by `A119360.P11835918828933582844.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A119360.P11835918828933582844

`∑{#}[n, (#+1)!%(n+1)]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119360

/-- `∑{#}[n, (#+1)!%(n+1)]` -/
def P11835918828933582844.Spec : Prop :=
  ∀ n, (P11835918828933582844.a n : ℤ) = A119360 (n + 1)

theorem P11835918828933582844.correct : P11835918828933582844.Spec := by
  intro n
  simp only [A119360, Nat.add_sub_cancel]

end A119360

/-!
# A119361: a(n) is the n-th positive integer which is divisible by the same distinct primes as n and which is divisible by no other primes.

The programs for A119361, there is no canonical definition to state claims against.
-/

/-! ## A119361.P8537824180678744216

`A007947(n+1)*A121067(n+1)`
-/

namespace A119361.P8537824180678744216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A121067 (n + 1)

end

end A119361.P8537824180678744216

/-! ## A119361.P13296139180161429624

`A015052(n+1)*A121067(n+1)`
-/

namespace A119361.P13296139180161429624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 (n + 1) * A121067 (n + 1)

end

end A119361.P13296139180161429624

/-! ## A119361.P14747418167575605177

`abs(A062953(n+1)*A121067(n+1))`
-/

namespace A119361.P14747418167575605177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A062953 (n + 1) * A121067 (n + 1)|

end

end A119361.P14747418167575605177

/-! ## A119361.P2911604558278557617

`sqrt(A078615(n+1))*A121067(n+1)`
-/

namespace A119361.P2911604558278557617
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A078615 (n + 1) : ℝ) * (A121067 (n + 1) : ℝ)

end

end A119361.P2911604558278557617

/-! ## A119361.P14043095839308895673

`A007913(A350390(n+1))*A121067(n+1)`
-/

namespace A119361.P14043095839308895673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A350390 (n + 1)).toNat * A121067 (n + 1)

end

end A119361.P14043095839308895673

/-! ## A119361.P9816158474405413086

`A121067(n+1)*A350390(A007948(n+1))`
-/

namespace A119361.P9816158474405413086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121067 (n + 1) * A350390 (A007948 (n + 1)).toNat

end

end A119361.P9816158474405413086

/-! ## A119361.P4669120847052060414

`A121067(n+1)*A350390(A066990(n+1))`
-/

namespace A119361.P4669120847052060414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121067 (n + 1) * A350390 (A066990 (n + 1)).toNat

end

end A119361.P4669120847052060414

/-!
# A119363: a(n) = Sum_{k=0..n} C(n,3k)^2.

The programs for A119363, the canonical program `A119363.P741956823512890905` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119363 has offset 0).

The definition of A119363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119363.P741956823512890905

`∑{#}[n, C(n, 3*#)²]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119363

/-- `∑{#}[n, C(n, 3*#)²]` -/
def P741956823512890905.Spec : Prop :=
  ∀ n, (P741956823512890905.a n : ℤ) = A119363 n

theorem P741956823512890905.correct : P741956823512890905.Spec := by
  intro n
  simp only [A119363]

end A119363

/-! ## A119363.P7935186132923253417

`A119365(n)+A119364(n)`
-/

namespace A119363.P7935186132923253417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119365 n + A119364 n

end

end A119363.P7935186132923253417

namespace A119363

/-- `A119365(n)+A119364(n)` -/
def P7935186132923253417.Spec : Prop :=
  ∀ n, P7935186132923253417.a n = A119363 n

end A119363

/-! ## A119363.P15503140475691801451

`A119335(∑[4*n])`
-/

namespace A119363.P15503140475691801451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119363.P15503140475691801451

namespace A119363

/-- `A119335(∑[4*n])` -/
def P15503140475691801451.Spec : Prop :=
  ∀ n, P15503140475691801451.a n = A119363 n

end A119363

/-!
# A119364: Central coefficients of number triangle A119335.

The programs for A119364, there is no canonical definition to state claims against.
-/

/-! ## A119364.P4033950016613956599

`A119363(n)-A119365(n)`
-/

namespace A119364.P4033950016613956599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119363 n - A119365 n

end

end A119364.P4033950016613956599

/-! ## A119364.P1039926440279298575

`A119335(A001844(n))%(4^n)`
-/

namespace A119364.P1039926440279298575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119335 (A001844 n).toNat) (4 ^ n : ℤ)

end

end A119364.P1039926440279298575

/-! ## A119364.P13340901027711559139

`A119335(∑[4*n])-A119365(n)`
-/

namespace A119364.P13340901027711559139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 (∑ j ∈ Finset.range (n + 1), f1 j) - A119365 n

end

end A119364.P13340901027711559139

/-! ## A119364.P6886790142805771221

`A119335(∑[4*n]+1)%A330795(n)`
-/

namespace A119364.P6886790142805771221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119335 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (A330795 n)

end

end A119364.P6886790142805771221

/-! ## A119364.P9088765423377247751

`A119335(A001844(n))-A000007(n)`
-/

namespace A119364.P9088765423377247751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 (A001844 n).toNat - A000007 n

end

end A119364.P9088765423377247751

/-!
# A119365: Generalized Catalan numbers for triangle A119335.

The programs for A119365, there is no canonical definition to state claims against.
-/

/-! ## A119365.P8350981252527216554

`A119363(n)-A119364(n)`
-/

namespace A119365.P8350981252527216554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119363 n - A119364 n

end

end A119365.P8350981252527216554

/-! ## A119365.P469623182827216964

`A119335(∑[4*n])-A119364(n)`
-/

namespace A119365.P469623182827216964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 (∑ j ∈ Finset.range (n + 1), f1 j) - A119364 n

end

end A119365.P469623182827216964

/-! ## A119365.P15330177350925793399

`A119363(n)-A119335(A001844(n))%(4^n)`
-/

namespace A119365.P15330177350925793399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119363 n - Int.tmod (A119335 (A001844 n).toNat) (4 ^ n : ℤ)

end

end A119365.P15330177350925793399

/-! ## A119365.P11233732358895431959

`A119363(n)-A119335(∑[4*n]+1)%A330795(n)`
-/

namespace A119365.P11233732358895431959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119363 n - Int.tmod (A119335 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (A330795 n)

end

end A119365.P11233732358895431959

/-! ## A119365.P13957389773226338685

`A000108(n)-(A119367(n)+A119366(n))`
-/

namespace A119365.P13957389773226338685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n - (A119367 n + A119366 n)

end

end A119365.P13957389773226338685

/-!
# A119366: Number of rooted planar n-trees whose number of leaves is equal to 1 modulo 3.

The programs for A119366, there is no canonical definition to state claims against.
-/

/-! ## A119366.P18086565171172931711

`A000108(n)-(A119367(n)+A119365(n))`
-/

namespace A119366.P18086565171172931711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n - (A119367 n + A119365 n)

end

end A119366.P18086565171172931711

/-! ## A119366.P12772662508693322807

`A089408(2*n+1)-(A119367(n)+A119365(n))`
-/

namespace A119366.P12772662508693322807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (2 * n + 1) - (A119367 n + A119365 n)

end

end A119366.P12772662508693322807

/-! ## A119366.P15647188516243952529

`A097331(2*n+1)-(A119367(n)+A119365(n))`
-/

namespace A119366.P15647188516243952529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (2 * n + 1) - (A119367 n + A119365 n)

end

end A119366.P15647188516243952529

/-! ## A119366.P4745665821180819824

`A110488(A000124(n))-(A119367(n)+A119365(n))`
-/

namespace A119366.P4745665821180819824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110488 (A000124 n).toNat - (A119367 n + A119365 n)

end

end A119366.P4745665821180819824

/-!
# A119367: Number of rooted planar n-trees whose number of leaves is equal to 2 modulo 3.

The programs for A119367, there is no canonical definition to state claims against.
-/

/-! ## A119367.P1702411889469135985

`A000108(n)-(A119366(n)+A119365(n))`
-/

namespace A119367.P1702411889469135985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n - (A119366 n + A119365 n)

end

end A119367.P1702411889469135985

/-! ## A119367.P18046642828321165687

`A050723(A026790(n))`
-/

namespace A119367.P18046642828321165687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050723 (A026790 n).toNat

end

end A119367.P18046642828321165687

/-! ## A119367.P5363195006505737124

`A085980(A000984(n))+A001465(n)`
-/

namespace A119367.P5363195006505737124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085980 (A000984 n).toNat + A001465 n

end

end A119367.P5363195006505737124

/-! ## A119367.P4918604412579675527

`A054908(A155955(n))+A001465(n)`
-/

namespace A119367.P4918604412579675527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054908 (A155955 n).toNat + A001465 n

end

end A119367.P4918604412579675527

/-!
# A119368: Palindromes whose smallest palindromic proper multiple is the number concatenated with itself.

The programs for A119368, there is no canonical definition to state claims against.
-/

/-! ## A119368.P15114785011826607689

`∑{d}[A396887(n)!+1, #²]+n`
-/

namespace A119368.P15114785011826607689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A396887 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ 2 + n

end

end A119368.P15114785011826607689

/-! ## A119368.P15865363064754225839

`A314156(A120488(n+1)!)+n`
-/

namespace A119368.P15865363064754225839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314156 (Nat.factorial (A120488 (n + 1)).toNat) + (n : ℤ)

end

end A119368.P15865363064754225839

/-!
# A119369: Pendular trinomial triangle, read by rows of 2n+1 terms (n>=0), defined by the recurrence: if 0 < k < n, T(n,k) = T(n-1,k) + T(n,2n-1-k); otherwise, if n-1 < k < 2n-1, T(n,k) = T(n-1,k) + T(n,2n-2-k); with T(n,0)=T(n+1,2n)=1 and T(n+1,2n+1)=T(n+1,2n+2)=0.

The programs for A119369, there is no canonical definition to state claims against.
-/

/-! ## A119369.P2167547719288621137

`A122445(n)-A086016(A371767(n))`
-/

namespace A119369.P2167547719288621137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122445 n - A086016 (A371767 n).toNat

end

end A119369.P2167547719288621137

/-!
# A119370: G.f. satisfies A(x) = 1 + x*A(x)^2 + x^2*(A(x)^2 - A(x)).

The programs for A119370, there is no canonical definition to state claims against.
-/

/-! ## A119370.P13605130782823863901

`A171199(n)-a(n-1)` with `a(0)=1`
-/

namespace A119370.P13605130782823863901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A171199 n - a (n - 1)

end

end A119370.P13605130782823863901

/-! ## A119370.P8362295017239307316

`A143330(n)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A119370.P8362295017239307316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A143330 n - a (n - 1)

end

end A119370.P8362295017239307316

/-! ## A119370.P17307498061848279852

`∑{#}[n, (-1)^(n-#)*C(n, #)*A104547(#)]`
-/

namespace A119370.P17307498061848279852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A104547 k : ℚ)

end

end A119370.P17307498061848279852

/-! ## A119370.P8783639008146689228

`A192738(n)-A174903(A275027(n))`
-/

namespace A119370.P8783639008146689228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192738 n - A174903 (A275027 n).toNat

end

end A119370.P8783639008146689228

/-!
# A119371: G.f. satisfies: A(x) = (1+x) - x*(4+x)*A(x) + x*(3+2*x)*A(x)^2.

The programs for A119371, there is no canonical definition to state claims against.
-/

/-! ## A119371.P8923799010740283318

`A119372(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A119371.P8923799010740283318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A119372 (n - 1) - a (n - 1)

end

end A119371.P8923799010740283318

/-! ## A119371.P7005854734122648461

`A119369(∑[2*n])`
-/

namespace A119371.P7005854734122648461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119371.P7005854734122648461

/-!
# A119372: G.f. satisfies: A(x) = 1 + x*(1-x-x^2)*A(x) + x^2*(3+2*x)*A(x)^2.

The programs for A119372, there is no canonical definition to state claims against.
-/

/-! ## A119372.P800987047472111076

`A119371(1+n)+A119371(n)`
-/

namespace A119372.P800987047472111076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119371 (1 + n) + A119371 n

end

end A119372.P800987047472111076

/-! ## A119372.P6431570778302193463

`A119369((n+1)²+n)`
-/

namespace A119372.P6431570778302193463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 ((n + 1) ^ 2 + n)

end

end A119372.P6431570778302193463

/-! ## A119372.P10215526293531055872

`A276212(A122446(n))`
-/

namespace A119372.P10215526293531055872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276212 (A122446 n).toNat

end

end A119372.P10215526293531055872

/-!
# A119373: A lower diagonal of pendular trinomial triangle A119369.

The programs for A119373, there is no canonical definition to state claims against.
-/

/-! ## A119373.P12370885279471922675

`A119372(n+1)+A119372(n)-A119370(n+1)`
-/

namespace A119373.P12370885279471922675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119372 (n + 1) + (A119372 n - A119370 (n + 1))

end

end A119373.P12370885279471922675

/-! ## A119373.P12795683546082401312

`A119374(n+1)+A119374(n)-A119375(n+1)`
-/

namespace A119373.P12795683546082401312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119374 (n + 1) + (A119374 n - A119375 (n + 1))

end

end A119373.P12795683546082401312

/-! ## A119373.P17490054787397228432

`A119369(∑[2*(n+2)])`
-/

namespace A119373.P17490054787397228432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A119373.P17490054787397228432

/-! ## A119373.P4912556211367460980

`record[A119369(A193422(n+1))]`
-/

namespace A119373.P4912556211367460980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A193422 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119373.P4912556211367460980

/-! ## A119373.P9040992129370555896

`record[A119369(2*A061579(n))]`
-/

namespace A119373.P9040992129370555896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (2 * A061579 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119373.P9040992129370555896

/-!
# A119374: A lower diagonal of pendular trinomial triangle A119369.

The programs for A119374, there is no canonical definition to state claims against.
-/

/-! ## A119374.P521146223486987688

`A119369((n+3)²+n)`
-/

namespace A119374.P521146223486987688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 ((n + 3) ^ 2 + n)

end

end A119374.P521146223486987688

/-! ## A119374.P11276959429552974809

`record[A119369(A004280(∑[n+1]))]`
-/

namespace A119374.P11276959429552974809
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A004280 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119374.P11276959429552974809

/-! ## A119374.P3685846072216581769

`record[A119369(A193422(n+2)-1)]`
-/

namespace A119374.P3685846072216581769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A193422 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119374.P3685846072216581769

/-! ## A119374.P14318770739950275208

`record[A119369(A014681(A028552(n)))]`
-/

namespace A119374.P14318770739950275208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A014681 (A028552 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119374.P14318770739950275208

/-! ## A119374.P5386736056315824355

`record[A119369(A004273(A061579(n)))]`
-/

namespace A119374.P5386736056315824355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A004273 (A061579 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119374.P5386736056315824355

/-!
# A119375: Diagonal above the central terms of pendular trinomial triangle A119369, ignoring leading zeros.

The programs for A119375, there is no canonical definition to state claims against.
-/

/-! ## A119375.P13916198402595814214

`A119373(n+1)-A119372(n+1)`
-/

namespace A119375.P13916198402595814214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119373 (n + 1) - A119372 (n + 1)

end

end A119375.P13916198402595814214

/-! ## A119375.P15947238182987904106

`A119372(2+n)-A119370(n+2)`
-/

namespace A119375.P15947238182987904106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119372 (2 + n) - A119370 (n + 2)

end

end A119375.P15947238182987904106

/-! ## A119375.P11031129550692281476

`A119372(n+2)%A119370(n+2)`
-/

namespace A119375.P11031129550692281476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119372 (n + 2)) (A119370 (n + 2))

end

end A119375.P11031129550692281476

/-! ## A119375.P7919683064923599194

`A119374(n+1)-(A119376(n)+A119372(n+1))`
-/

namespace A119375.P7919683064923599194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119374 (n + 1) - (A119376 n + A119372 (n + 1))

end

end A119375.P7919683064923599194

/-! ## A119375.P1460282732076321739

`record[A119369(n²+1+n)]`
-/

namespace A119375.P1460282732076321739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (n ^ 2 + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119375.P1460282732076321739

/-!
# A119376: Second diagonal above the central terms of pendular trinomial triangle A119369, ignoring leading zeros.

The programs for A119376, there is no canonical definition to state claims against.
-/

/-! ## A119376.P3265211932043762018

`A119374(n+1)-A119373(n+1)`
-/

namespace A119376.P3265211932043762018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119374 (n + 1) - A119373 (n + 1)

end

end A119376.P3265211932043762018

/-! ## A119376.P2424366706586984051

`A119374(n+1)-(A119375(n)+A119372(n+1))`
-/

namespace A119376.P2424366706586984051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119374 (n + 1) - (A119375 n + A119372 (n + 1))

end

end A119376.P2424366706586984051

/-! ## A119376.P6435106425133939308

`A119375(n+2)-A119374(n+2)`
-/

namespace A119376.P6435106425133939308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119375 (n + 2) - A119374 (n + 2)

end

end A119376.P6435106425133939308

/-! ## A119376.P17237133697218833844

`record[A119369((2-n)²+n)]`
-/

namespace A119376.P17237133697218833844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 ((2 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119376.P17237133697218833844

/-! ## A119376.P3103090585936920380

`A119369(A028552(n+3)+4)`
-/

namespace A119376.P3103090585936920380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119369 (A028552 (n + 3) + 4).toNat

end

end A119376.P3103090585936920380

/-!
# A119378: Palindromic composites such that some digit permutation is prime.

The programs for A119378, there is no canonical definition to state claims against.
-/

/-! ## A119378.P12558697653133585697

`∩[A007935(n+1), A056142(n)]`
-/

namespace A119378.P12558697653133585697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056142 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119378.P12558697653133585697

/-!
# A119379: Untouchable semiprimes: semiprimes which are not the sum of the aliquot parts of any number.

The programs for A119379, there is no canonical definition to state claims against.
-/

/-! ## A119379.P1641599498018121784

`filter[A005114(1+n), A354927(#)]`
-/

namespace A119379.P1641599498018121784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A119379.P1641599498018121784

/-! ## A119379.P2059020197347249738

`filter[A005114(3+n), A374128(#)]`
-/

namespace A119379.P2059020197347249738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A119379.P2059020197347249738

/-! ## A119379.P6424019903741059228

`∩[A005114(n+1), A054395(n+1)]`
-/

namespace A119379.P6424019903741059228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P6424019903741059228

/-! ## A119379.P3766176771762696296

`∩[A005114(n+1), A064899(n+1)]`
-/

namespace A119379.P3766176771762696296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P3766176771762696296

/-! ## A119379.P3193304178615655798

`∩[A005114(n+1), A066190(n+1)]`
-/

namespace A119379.P3193304178615655798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P3193304178615655798

/-! ## A119379.P120845165767414111

`∩[A005114(n+1), A066664(n+1)]`
-/

namespace A119379.P120845165767414111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066664 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P120845165767414111

/-! ## A119379.P1752945467761127709

`∩[A005114(n+1), A073582(n+1)]`
-/

namespace A119379.P1752945467761127709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073582 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P1752945467761127709

/-! ## A119379.P7157034427077274542

`∩[A005114(n+1), A074845(n+1)]`
-/

namespace A119379.P7157034427077274542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P7157034427077274542

/-! ## A119379.P5318679519955110276

`∩[A005114(n+1), A100484(n+1)]`
-/

namespace A119379.P5318679519955110276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P5318679519955110276

/-! ## A119379.P4274939922984848756

`∩[A005114(n+1), A119431(n+1)]`
-/

namespace A119379.P4274939922984848756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119431 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P4274939922984848756

/-! ## A119379.P15249839917686606522

`∩[A005114(n+1), A157931(n+1)]`
-/

namespace A119379.P15249839917686606522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P15249839917686606522

/-! ## A119379.P11416192550387863733

`∩[A005114(n+1), A161344(n+1)]`
-/

namespace A119379.P11416192550387863733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P11416192550387863733

/-! ## A119379.P1017499153649020647

`∩[A005114(n+1), A161425(n+1)]`
-/

namespace A119379.P1017499153649020647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P1017499153649020647

/-! ## A119379.P18389664384197076289

`∩[A005114(n+1), A197638(n+1)]`
-/

namespace A119379.P18389664384197076289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P18389664384197076289

/-! ## A119379.P5886767562544608079

`∩[A005114(n+1), A253106(n+1)]`
-/

namespace A119379.P5886767562544608079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P5886767562544608079

/-! ## A119379.P16752689388518500981

`∩[A005114(n+1), A318990(n+1)]`
-/

namespace A119379.P16752689388518500981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P16752689388518500981

/-! ## A119379.P3570618960247074253

`∩[A005114(n+1), A387722(n+1)]`
-/

namespace A119379.P3570618960247074253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P3570618960247074253

/-! ## A119379.P9343284658456663375

`∩[A005114(n+1), A389863(n+1)]`
-/

namespace A119379.P9343284658456663375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P9343284658456663375

/-! ## A119379.P2811069578744681561

`∩[A005114(n+1), A091376(n+1)]`
-/

namespace A119379.P2811069578744681561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P2811069578744681561

/-! ## A119379.P6291994781139394984

`∩[A001358(n+1), A005114(n+1)]`
-/

namespace A119379.P6291994781139394984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119379.P6291994781139394984

/-!
# A119380: Remainder when the integer part of e^n is divided by the n-th prime number.

The programs for A119380, the canonical program `A119380.P10028713764285245719` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119380 has offset 1).

The definition of A119380 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A119380.P10028713764285245719

`floor(exp(n+1))%A000040(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A119380

/-- `floor(exp(n+1))%A000040(n+1)` -/
def P10028713764285245719.Spec : Prop :=
  ∀ n, P10028713764285245719.a n = A119380 (n + 1)

theorem P10028713764285245719.correct : P10028713764285245719.Spec := by
  intro n
  simp only [A119380, Nat.add_sub_cancel]

end A119380

/-! ## A119380.P1663727719646647734

`floor(exp(n+1))%p?[A001057(n)]`
-/

namespace A119380.P1663727719646647734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊Real.exp (n + 1 : ℝ)⌋ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A119380.P1663727719646647734

namespace A119380

/-- `floor(exp(n+1))%p?[A001057(n)]` -/
def P1663727719646647734.Spec : Prop :=
  ∀ n, P1663727719646647734.a n = A119380 (n + 1)

end A119380

/-! ## A119380.P8778992595683981064

`∑[A064780(n)]%A008578(n+2)`
-/

namespace A119380.P8778992595683981064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064780 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A008578 (n + 2))

end

end A119380.P8778992595683981064

namespace A119380

/-- `∑[A064780(n)]%A008578(n+2)` -/
def P8778992595683981064.Spec : Prop :=
  ∀ n, P8778992595683981064.a n = A119380 (n + 1)

end A119380

/-! ## A119380.P3462034748689167672

`A000149(n+1)%p?[A006370(n)]`
-/

namespace A119380.P3462034748689167672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000149 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A119380.P3462034748689167672

namespace A119380

/-- `A000149(n+1)%p?[A006370(n)]` -/
def P3462034748689167672.Spec : Prop :=
  ∀ n, P3462034748689167672.a n = A119380 (n + 1)

end A119380

/-! ## A119380.P17505171256578330769

`A000149(A000027(n+1))%(A008347(n+1)+A008347(n))`
-/

namespace A119380.P17505171256578330769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000149 (A000027 (n + 1)).toNat) (A008347 (n + 1) + A008347 n)

end

end A119380.P17505171256578330769

namespace A119380

/-- `A000149(A000027(n+1))%(A008347(n+1)+A008347(n))` -/
def P17505171256578330769.Spec : Prop :=
  ∀ n, P17505171256578330769.a n = A119380 (n + 1)

end A119380

/-! ## A119380.P1563528967685013983

`floor(2*sinh(n+1))%record[A014963(n+2)]`
-/

namespace A119380.P1563528967685013983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sinh (n + 1 : ℝ)⌋ (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A119380.P1563528967685013983

namespace A119380

/-- `floor(2*sinh(n+1))%record[A014963(n+2)]` -/
def P1563528967685013983.Spec : Prop :=
  ∀ n, P1563528967685013983.a n = A119380 (n + 1)

end A119380

/-!
# A119381: Primes p(n) for which (p(n-1) + p(n+2)) / p(n) = 2.

The programs for A119381, the canonical program `A119381.P9500418666100049897` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119381 has offset 1).

The definition of A119381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A119381.P17000977340829320890

`A000040(A119382(n+1))`
-/

namespace A119381.P17000977340829320890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A119382 (n + 1)).toNat

end

end A119381.P17000977340829320890

namespace A119381

/-- `A000040(A119382(n+1))` -/
def P17000977340829320890.Spec : Prop :=
  ∀ n, P17000977340829320890.a n = A119381 (n + 1)

end A119381

/-! ## A119381.P9500418666100049897

`∩[A071680(n+1), A098029(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A119381

/-- `∩[A071680(n+1), A098029(n+1)]` -/
def P9500418666100049897.Spec : Prop :=
  ∀ n, (P9500418666100049897.a n : ℤ) = A119381 (n + 1)

theorem P9500418666100049897.correct : P9500418666100049897.Spec := by
  intro n
  simp only [A119381, Nat.add_sub_cancel]

end A119381

/-! ## A119381.P17736783916583881497

`∩[A051634(n+1), A098029(n+1)]`
-/

namespace A119381.P17736783916583881497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119381.P17736783916583881497

namespace A119381

/-- `∩[A051634(n+1), A098029(n+1)]` -/
def P17736783916583881497.Spec : Prop :=
  ∀ n, (P17736783916583881497.a n : ℤ) = A119381 (n + 1)

end A119381

/-! ## A119381.P2287246281786594787

`∩[A046869(n+1), A098029(n+1)]`
-/

namespace A119381.P2287246281786594787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119381.P2287246281786594787

namespace A119381

/-- `∩[A046869(n+1), A098029(n+1)]` -/
def P2287246281786594787.Spec : Prop :=
  ∀ n, (P2287246281786594787.a n : ℤ) = A119381 (n + 1)

end A119381

/-! ## A119381.P1172294065259710202

`A008578(A066515(n+1))`
-/

namespace A119381.P1172294065259710202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A066515 (n + 1)).toNat

end

end A119381.P1172294065259710202

namespace A119381

/-- `A008578(A066515(n+1))` -/
def P1172294065259710202.Spec : Prop :=
  ∀ n, P1172294065259710202.a n = A119381 (n + 1)

end A119381

/-! ## A119381.P9717529958196786930

`A046022(A066515(n+1)+1)`
-/

namespace A119381.P9717529958196786930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A066515 (n + 1) + 1).toNat

end

end A119381.P9717529958196786930

namespace A119381

/-- `A046022(A066515(n+1)+1)` -/
def P9717529958196786930.Spec : Prop :=
  ∀ n, P9717529958196786930.a n = A119381 (n + 1)

end A119381

/-! ## A119381.P13542714235772231253

`∩[A098029(n+1), A225493(n+1)]`
-/

namespace A119381.P13542714235772231253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098029 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A119381.P13542714235772231253

namespace A119381

/-- `∩[A098029(n+1), A225493(n+1)]` -/
def P13542714235772231253.Spec : Prop :=
  ∀ n, (P13542714235772231253.a n : ℤ) = A119381 (n + 1)

end A119381

/-!
# A119382: Indices j of prime numbers p(j) such that (p(j-1) + p(j+2)) / p(j) = 2.

The programs for A119382, there is no canonical definition to state claims against.
-/

/-! ## A119382.P6501794678760059315

`A066515(1+n)-1`
-/

namespace A119382.P6501794678760059315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066515 (1 + n) - 1

end

end A119382.P6501794678760059315

/-! ## A119382.P17306297586642384049

`A023443(A066515(n+1))`
-/

namespace A119382.P17306297586642384049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A066515 (n + 1)).toNat

end

end A119382.P17306297586642384049

/-! ## A119382.P3871799382945963673

`eq[A075527(n), A181346(n)]`
-/

namespace A119382.P3871799382945963673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075527 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181346 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119382.P3871799382945963673

/-! ## A119382.P14992963981948504735

`eq[A031131(n+1), A054541(n+1)]+1`
-/

namespace A119382.P14992963981948504735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031131 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A119382.P14992963981948504735

/-! ## A119382.P11684049602701289435

`A000720(A119381(n+1))`
-/

namespace A119382.P11684049602701289435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A119381 (n + 1)).toNat

end

end A119382.P11684049602701289435

/-!
# A119383: a(n) = n!- A088921(n).

The programs for A119383, the canonical program `A119383.P11382926864932356454` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119383 has offset 0).

The definition of A119383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A119383.P11382926864932356454

`n!-(2^(n+1)-C(n+1, 3)-2*n-1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A119383

/-- `n!-(2^(n+1)-C(n+1, 3)-2*n-1)` -/
def P11382926864932356454.Spec : Prop :=
  ∀ n, P11382926864932356454.a n = A119383 n

theorem P11382926864932356454.correct : P11382926864932356454.Spec := by
  intro n
  simp only [A119383]

end A119383

/-! ## A119383.P10391748824318459904

`A005095(n)-A084635(n+1)`
-/

namespace A119383.P10391748824318459904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005095 n - A084635 (n + 1)

end

end A119383.P10391748824318459904

namespace A119383

/-- `A005095(n)-A084635(n+1)` -/
def P10391748824318459904.Spec : Prop :=
  ∀ n, P10391748824318459904.a n = A119383 n

/-- Found by the tactic `unfold_references`. -/
theorem P10391748824318459904.correct : P10391748824318459904.Spec := by
  intro n
  simp only [A119383, Nat.add_sub_cancel, A119383.P10391748824318459904.a, A119383.P11382926864932356454.a, A005095, A005095.P54069348865504450.a, A084635, A084635.P7084108224544920820.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A119383

/-! ## A119383.P4292929356338048371

`A000142(n)-A088921(A028310(n))`
-/

namespace A119383.P4292929356338048371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A088921 (A028310 n).toNat

end

end A119383.P4292929356338048371

namespace A119383

/-- `A000142(n)-A088921(A028310(n))` -/
def P4292929356338048371.Spec : Prop :=
  ∀ n, P4292929356338048371.a n = A119383 n

end A119383

/-! ## A119383.P15797890436382741150

`A005095(n)-(A002663(n)+A000079(n))`
-/

namespace A119383.P15797890436382741150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005095 n - (A002663 n + A000079 n)

end

end A119383.P15797890436382741150

namespace A119383

/-- `A005095(n)-(A002663(n)+A000079(n))` -/
def P15797890436382741150.Spec : Prop :=
  ∀ n, P15797890436382741150.a n = A119383 n

/-- Found by the tactic `unfold_references`. -/
theorem P15797890436382741150.correct : P15797890436382741150.Spec := by
  intro n
  simp only [A119383, Nat.add_sub_cancel, A119383.P15797890436382741150.a, A119383.P11382926864932356454.a, A000079, A000079.P10855139691139572931.a, A002663, A002663.P16035654248427437417.a, A005095, A005095.P54069348865504450.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A119383

/-! ## A119383.P7570704741993666430

`A047920(A000217(n))-A088921(A028310(n))`
-/

namespace A119383.P7570704741993666430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (A000217 n).toNat - A088921 (A028310 n).toNat

end

end A119383.P7570704741993666430

namespace A119383

/-- `A047920(A000217(n))-A088921(A028310(n))` -/
def P7570704741993666430.Spec : Prop :=
  ∀ n, P7570704741993666430.a n = A119383 n

end A119383

/-!
# A119384: Ten's complement of the factorials.

The programs for A119384, there is no canonical definition to state claims against.
-/

/-! ## A119384.P9269058679192240690

`A011557(A034886(n+1))-(n+1)!`
-/

namespace A119384.P9269058679192240690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 (A034886 (n + 1)).toNat - (Nat.factorial (n + 1) : ℤ)

end

end A119384.P9269058679192240690

/-! ## A119384.P2488458174734194547

`A011557(A034886(n+1))-record[A273730(n)]`
-/

namespace A119384.P2488458174734194547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 (A034886 (n + 1)).toNat - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119384.P2488458174734194547

/-! ## A119384.P10477185200965436878

`A011557(A034886(n+1))-A000142(n+1)`
-/

namespace A119384.P10477185200965436878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 (A034886 (n + 1)).toNat - A000142 (n + 1)

end

end A119384.P10477185200965436878

/-! ## A119384.P1894636626603256416

`A011557(A034886(n+1))-A130534(A000217(n+1))`
-/

namespace A119384.P1894636626603256416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 (A034886 (n + 1)).toNat - A130534 (A000217 (n + 1)).toNat

end

end A119384.P1894636626603256416

/-!
# A119385: Write out the digits of the integers in order (cf. A007376): 0 1 2 3 4 5 6 7 8 9 1 0 1 1 1 2 1 3 1 4 1 5 ...; a(n) = sum of digits between successive zeros.

The programs for A119385, there is no canonical definition to state claims against.
-/

/-! ## A119385.P7928129482199582149

`Δ[A119417(floor(n²/(n+1)))]`
-/

namespace A119385.P7928129482199582149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119417 ⌊(n ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A119385.P7928129482199582149

/-! ## A119385.P6980714000810640012

`-Δ[-A119417(log2(A011782(n)))]`
-/

namespace A119385.P6980714000810640012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A119417 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A119385.P6980714000810640012

/-! ## A119385.P7218099499154033196

`A119417(n)-A119417((n-1)%(n+1))`
-/

namespace A119385.P7218099499154033196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119417 n - A119417 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A119385.P7218099499154033196

/-! ## A119385.P11225103138493139114

`A119417(n)-A119417(A259361(n²))`
-/

namespace A119385.P11225103138493139114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119417 n - A119417 (A259361 (n ^ 2)).toNat

end

end A119385.P11225103138493139114

/-!
# A119386: Numbers k such that 2^(2*k) - (2*k-1) is prime.

The programs for A119386, there is no canonical definition to state claims against.
-/

/-! ## A119386.P8650166098754246514

`floor(A100361(n+2)/2)`
-/

namespace A119386.P8650166098754246514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A100361 (n + 2) : ℚ) / 2⌋

end

end A119386.P8650166098754246514

/-! ## A119386.P2023943781309522872

`record[A100361(n+1)/(2-C(3, n²))]`
-/

namespace A119386.P2023943781309522872
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100361 (n + 1) : ℚ) / (2 - (Nat.choose 3 (n ^ 2) : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A119386.P2023943781309522872

/-! ## A119386.P9850549937881746125

`A100361(A065475(n+1))/2`
-/

namespace A119386.P9850549937881746125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100361 (A065475 (n + 1)).toNat : ℚ) / 2

end

end A119386.P9850549937881746125

/-! ## A119386.P11483439161811488351

`A100361(n+2)/2*A057427(n)`
-/

namespace A119386.P11483439161811488351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100361 (n + 2) : ℚ) / 2 * (A057427 n : ℚ)

end

end A119386.P11483439161811488351

/-! ## A119386.P1851136963403534511

`A100361(n+2)%A027327(n)/2`
-/

namespace A119386.P1851136963403534511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A100361 (n + 2)) (A027327 n) : ℚ) / 2

end

end A119386.P1851136963403534511

/-!
# A119387: a(n) is the number of binary digits (1's and nonleading 0's) which remain unchanged in their positions when n and (n+1) are written in binary.

The programs for A119387, the canonical program `A119387.P13172798002277399247` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A119387 has offset 0).

The definition of A119387 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A119387.P16696404718065768201

`floor(log(n+1)/log(2))-val(n+1, 2)`
-/

namespace A119387.P16696404718065768201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (n + 1 : ℝ) / Real.log (2 : ℝ)⌋ - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)

end

end A119387.P16696404718065768201

namespace A119387

/-- `floor(log(n+1)/log(2))-val(n+1, 2)` -/
def P16696404718065768201.Spec : Prop :=
  ∀ n, P16696404718065768201.a n = A119387 n

end A119387

/-! ## A119387.P14372908292105519588

`floor(log2(A000265(n+1)))`
-/

namespace A119387.P14372908292105519588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A000265 (n + 1)).toNat

end

end A119387.P14372908292105519588

namespace A119387

/-- `floor(log2(A000265(n+1)))` -/
def P14372908292105519588.Spec : Prop :=
  ∀ n, (P14372908292105519588.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P10245334240305242766

`A048881(n)+A086784(n+1)`
-/

namespace A119387.P10245334240305242766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 n + A086784 (n + 1)

end

end A119387.P10245334240305242766

namespace A119387

/-- `A048881(n)+A086784(n+1)` -/
def P10245334240305242766.Spec : Prop :=
  ∀ n, P10245334240305242766.a n = A119387 n

end A119387

/-! ## A119387.P9507305112992096379

`A000523(n+1)-A007814(n+1)`
-/

namespace A119387.P9507305112992096379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) - A007814 (n + 1)

end

end A119387.P9507305112992096379

namespace A119387

/-- `A000523(n+1)-A007814(n+1)` -/
def P9507305112992096379.Spec : Prop :=
  ∀ n, P9507305112992096379.a n = A119387 n

end A119387

/-! ## A119387.P13172798002277399247

`A070939(n+1)-A001511(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A119387

/-- `A070939(n+1)-A001511(n+1)` -/
def P13172798002277399247.Spec : Prop :=
  ∀ n, P13172798002277399247.a n = A119387 n

theorem P13172798002277399247.correct : P13172798002277399247.Spec := by
  intro n
  simp only [A119387]

end A119387

/-! ## A119387.P8925445066266092779

`floor(log2((n+1)/2^val(n+1, 2)))`
-/

namespace A119387.P8925445066266092779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) : ℝ)⌋

end

end A119387.P8925445066266092779

namespace A119387

/-- `floor(log2((n+1)/2^val(n+1, 2)))` -/
def P8925445066266092779.Spec : Prop :=
  ∀ n, P8925445066266092779.a n = A119387 n

end A119387

/-! ## A119387.P15749734833357411636

`floor(log2((n+1)/xor(n, or(n, n+1))))`
-/

namespace A119387.P15749734833357411636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((n + 1 : ℚ) / (Nat.xor n (Nat.lor n (n + 1)) : ℚ) : ℝ)⌋

end

end A119387.P15749734833357411636

namespace A119387

/-- `floor(log2((n+1)/xor(n, or(n, n+1))))` -/
def P15749734833357411636.Spec : Prop :=
  ∀ n, P15749734833357411636.a n = A119387 n

end A119387

/-! ## A119387.P5151004563302102110

`floor(log2((n+1)*2^-val(n+1, 2)))`
-/

namespace A119387.P5151004563302102110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((n + 1 : ℚ) * (2 : ℚ) ^ (-(SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ) : ℝ)⌋

end

end A119387.P5151004563302102110

namespace A119387

/-- `floor(log2((n+1)*2^-val(n+1, 2)))` -/
def P5151004563302102110.Spec : Prop :=
  ∀ n, P5151004563302102110.a n = A119387 n

end A119387

/-! ## A119387.P544911462147293878

`floor(log2((n+1)/and(n+1, -(n+1))))`
-/

namespace A119387.P544911462147293878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) : ℝ)⌋

end

end A119387.P544911462147293878

namespace A119387

/-- `floor(log2((n+1)/and(n+1, -(n+1))))` -/
def P544911462147293878.Spec : Prop :=
  ∀ n, P544911462147293878.a n = A119387 n

end A119387

/-! ## A119387.P4803453590381788811

`ceil(log2(floor(n/(xor(n, n+1)+1))+1))`
-/

namespace A119387.P4803453590381788811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1 : ℝ)⌉

end

end A119387.P4803453590381788811

namespace A119387

/-- `ceil(log2(floor(n/(xor(n, n+1)+1))+1))` -/
def P4803453590381788811.Spec : Prop :=
  ∀ n, P4803453590381788811.a n = A119387 n

end A119387

/-! ## A119387.P15370858846130183511

`ceil(log2(ceil((n+1)/(xor(n, n+1)+1))))`
-/

namespace A119387.P15370858846130183511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (⌈(n + 1 : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌉ : ℝ)⌉

end

end A119387.P15370858846130183511

namespace A119387

/-- `ceil(log2(ceil((n+1)/(xor(n, n+1)+1))))` -/
def P15370858846130183511.Spec : Prop :=
  ∀ n, P15370858846130183511.a n = A119387 n

end A119387

/-! ## A119387.P12419822319488010494

`∑[char[2^n-1]]-(val(n+1, 2)+1)`
-/

namespace A119387.P12419822319488010494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ)

end

end A119387.P12419822319488010494

namespace A119387

/-- `∑[char[2^n-1]]-(val(n+1, 2)+1)` -/
def P12419822319488010494.Spec : Prop :=
  ∀ n, P12419822319488010494.a n = A119387 n

end A119387

/-! ## A119387.P959619233493619030

`log2(A082908(n))`
-/

namespace A119387.P959619233493619030
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A082908 n : ℝ)

end

end A119387.P959619233493619030

namespace A119387

/-- `log2(A082908(n))` -/
def P959619233493619030.Spec : Prop :=
  ∀ n, P959619233493619030.a n = (A119387 n : ℝ)

end A119387

/-! ## A119387.P7932785920016312229

`A070940(n+1)-1`
-/

namespace A119387.P7932785920016312229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (n + 1) - 1

end

end A119387.P7932785920016312229

namespace A119387

/-- `A070940(n+1)-1` -/
def P7932785920016312229.Spec : Prop :=
  ∀ n, P7932785920016312229.a n = A119387 n

end A119387

/-! ## A119387.P7665498485391181022

`floor(log2(A030101(n+1)))`
-/

namespace A119387.P7665498485391181022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A030101 (n + 1)).toNat

end

end A119387.P7665498485391181022

namespace A119387

/-- `floor(log2(A030101(n+1)))` -/
def P7665498485391181022.Spec : Prop :=
  ∀ n, (P7665498485391181022.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P2057190527562452358

`floor(log2(A153733(n)+1))`
-/

namespace A119387.P2057190527562452358
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A153733 n + 1).toNat

end

end A119387.P2057190527562452358

namespace A119387

/-- `floor(log2(A153733(n)+1))` -/
def P2057190527562452358.Spec : Prop :=
  ∀ n, (P2057190527562452358.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P5642689715135488245

`floor(log2(A322250(n+1)))`
-/

namespace A119387.P5642689715135488245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A322250 (n + 1)).toNat

end

end A119387.P5642689715135488245

namespace A119387

/-- `floor(log2(A322250(n+1)))` -/
def P5642689715135488245.Spec : Prop :=
  ∀ n, (P5642689715135488245.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P67992198142105953

`floor(log2(A325401(n+1)))`
-/

namespace A119387.P67992198142105953
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A325401 (n + 1)).toNat

end

end A119387.P67992198142105953

namespace A119387

/-- `floor(log2(A325401(n+1)))` -/
def P67992198142105953.Spec : Prop :=
  ∀ n, (P67992198142105953.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P7331058372836273624

`floor(log2(A378299(n+1)))`
-/

namespace A119387.P7331058372836273624
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A378299 (n + 1)).toNat

end

end A119387.P7331058372836273624

namespace A119387

/-- `floor(log2(A378299(n+1)))` -/
def P7331058372836273624.Spec : Prop :=
  ∀ n, (P7331058372836273624.a n : ℤ) = A119387 n

end A119387

/-! ## A119387.P9994391096261574890

`ceil(log2(A003602(n+1)))`
-/

namespace A119387.P9994391096261574890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A003602 (n + 1) : ℝ)⌉

end

end A119387.P9994391096261574890

namespace A119387

/-- `ceil(log2(A003602(n+1)))` -/
def P9994391096261574890.Spec : Prop :=
  ∀ n, P9994391096261574890.a n = A119387 n

end A119387

/-!
# A119388: Numbers k such that k == -1 (mod phi(k-1)).

The programs for A119388, there is no canonical definition to state claims against.
-/

/-! ## A119388.P4151692710412734599

`A207667(1+n)+1`
-/

namespace A119388.P4151692710412734599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207667 (1 + n) + 1

end

end A119388.P4151692710412734599

/-! ## A119388.P4455168750094956964

`A060474(A207667(n+1))`
-/

namespace A119388.P4455168750094956964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060474 (A207667 (n + 1)).toNat

end

end A119388.P4455168750094956964

/-! ## A119388.P16424775847964308681

`or(A028906(n+1), A128749(A000170(n)))`
-/

namespace A119388.P16424775847964308681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A028906 (n + 1)) (A128749 (A000170 n).toNat)

end

end A119388.P16424775847964308681

/-! ## A119388.P12126386913986921052

`A124027(A000931(3*n))+A004087(n+1)`
-/

namespace A119388.P12126386913986921052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124027 (A000931 (3 * n)).toNat + A004087 (n + 1)

end

end A119388.P12126386913986921052

/-!
# A119389: Numerator of (1^2/n + 2^2/(n-1) + ... + k^2/(n-k+1) + ... + (n-1)^2/2 + n^2/1).

The programs for A119389, there is no canonical definition to state claims against.
-/

/-! ## A119389.P14257395393770138582

`A232783(A192744(n))%A073214(n)`
-/

namespace A119389.P14257395393770138582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A232783 (A192744 n).toNat) (A073214 n)

end

end A119389.P14257395393770138582

/-!
# A119390: a(n) = n!*Sum_{k=0..n} (-1)^(n-k)*Stirling1(n,k)/k!.

The programs for A119390, there is no canonical definition to state claims against.
-/

/-! ## A119390.P17164489679282134986

`floor(∏[root(A028310((n+1)^n*n+1), 3)])`
-/

namespace A119390.P17164489679282134986
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028310 ((n + 1) ^ n * n + 1) : ℝ) ^ (1 / (3 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A119390.P17164489679282134986

/-!
# A119391: a(n) = n!*Sum_{k=0..n} Stirling1(n,k)/k!.

The programs for A119391, there is no canonical definition to state claims against.
-/

/-! ## A119391.P18371429380089079098

`A251660(∑[n+2])-A243055(A023359(3*n+1)+2)`
-/

namespace A119391.P18371429380089079098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251660 (∑ j ∈ Finset.range (n + 1), f1 j) - A243055 (A023359 (3 * n + 1) + 2).toNat

end

end A119391.P18371429380089079098

/-!
# A119392: a(n) = n! * Sum_{k=0..n} Stirling2(n,k)/k!.

The programs for A119392, there is no canonical definition to state claims against.
-/

/-! ## A119392.P14681661150232621631

`A008619(n^n+n²)-n`
-/

namespace A119392.P14681661150232621631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n ^ n + n ^ 2) - (n : ℤ)

end

end A119392.P14681661150232621631

/-! ## A119392.P15088325731174743729

`A133622(n^n+n²)-n`
-/

namespace A119392.P15088325731174743729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n ^ n + n ^ 2) - (n : ℤ)

end

end A119392.P15088325731174743729

/-!
# A119393: Numbers n such that the index of the prime and the prime share some digit.

The programs for A119393, there is no canonical definition to state claims against.
-/

/-! ## A119393.P15364059977554805297

`lt[0, A081227(1+n)]+1`
-/

namespace A119393.P15364059977554805297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081227 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A119393.P15364059977554805297

/-! ## A119393.P294725661515592716

`eq[4, a(A081227(n))+1]` with `a(0)=2`
-/

namespace A119393.P294725661515592716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (A081227 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A119393.P294725661515592716

/-! ## A119393.P4114138625997137885

`lt[0, xor(n, A081229(n+1))]+1`
-/

namespace A119393.P4114138625997137885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A081229 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A119393.P4114138625997137885

/-! ## A119393.P8335854997955345540

`eq[1, A000010(a(A081227(n)))]` with `a(0)=3`
-/

namespace A119393.P8335854997955345540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A081227 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119393.P8335854997955345540

/-! ## A119393.P13160325792111988531

`eq[1, A000045(a(A081227(n)))]` with `a(0)=3`
-/

namespace A119393.P13160325792111988531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000045 (f2 (A081227 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119393.P13160325792111988531

/-! ## A119393.P7165971752732633176

`eq[1, A001222(a(A081227(n)))]` with `a(0)=4`
-/

namespace A119393.P7165971752732633176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A001222 (f2 (A081227 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119393.P7165971752732633176

/-! ## A119393.P633274247136929442

`eq[1, A007318(a(A081227(n)))]` with `a(0)=4`
-/

namespace A119393.P633274247136929442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A007318 (f2 (A081227 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119393.P633274247136929442

/-! ## A119393.P10641013468755712938

`eq[1, A001221(a(A081227(n)))]` with `a(0)=6`
-/

namespace A119393.P10641013468755712938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f2 =>
  A001221 (f2 (A081227 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A119393.P10641013468755712938

/-!
# A119394: a(n) = Sum_{k=0..n} (-1)^(n-k)*(n!/k!)^2*binomial(n-1,k-1).

The programs for A119394, there is no canonical definition to state claims against.
-/

/-! ## A119394.P3878927148078328322

`A347084(A276625(n!))`
-/

namespace A119394.P3878927148078328322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347084 (A276625 (Nat.factorial n)).toNat

end

end A119394.P3878927148078328322

/-!
# A119395: Number of nonnegative integer solutions to the equation x^2 + 3y^2 = n.

The programs for A119395, there is no canonical definition to state claims against.
-/

/-! ## A119395.P8196922889753130592

`ceil(A033716(n)/4)`
-/

namespace A119395.P8196922889753130592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A033716 n : ℚ) / 4⌉

end

end A119395.P8196922889753130592

/-! ## A119395.P7690532112963366640

`A110655(A033716(n))`
-/

namespace A119395.P7690532112963366640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A033716 n).toNat

end

end A119395.P7690532112963366640

/-! ## A119395.P12221708482787380214

`A008624(A033716(n)+1)`
-/

namespace A119395.P12221708482787380214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A033716 n + 1).toNat

end

end A119395.P12221708482787380214

/-! ## A119395.P3232816911191739062

`A002265(A033716(n)+3)`
-/

namespace A119395.P3232816911191739062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A033716 n + 3).toNat

end

end A119395.P3232816911191739062

/-! ## A119395.P11412588122144932599

`A195198(n)+A092573(n)`
-/

namespace A119395.P11412588122144932599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195198 n + A092573 n

end

end A119395.P11412588122144932599

/-! ## A119395.P6015953157435906693

`floor((A000027(A033716(n)+2)+1)/4)`
-/

namespace A119395.P6015953157435906693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000027 (A033716 n + 2).toNat + 1 : ℚ) / 4⌋

end

end A119395.P6015953157435906693

/-! ## A119395.P2941322177706045417

`A078898(A033716(n))-A092573(n)`
-/

namespace A119395.P2941322177706045417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A033716 n).toNat - A092573 n

end

end A119395.P2941322177706045417

/-! ## A119395.P2915862781795613290

`A300763(2*A033716(n)-A033716(n))`
-/

namespace A119395.P2915862781795613290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300763 (2 * A033716 n - A033716 n).toNat

end

end A119395.P2915862781795613290

/-! ## A119395.P14286918412207282615

`∑{d}[A033716(n), A033778(#*A198604(#))]`
-/

namespace A119395.P14286918412207282615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A033778 ((d : ℤ) * A198604 d).toNat

end

end A119395.P14286918412207282615

/-!
# A119399: a(n) = Sum_{k=0..n} (n!/k!)^2*binomial(n-1,k-1).

The programs for A119399, there is no canonical definition to state claims against.
-/

/-! ## A119399.P13203551931056908095

`A288449(n^ceil(n/2))`
-/

namespace A119399.P13203551931056908095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288449 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ))).toNat

end

end A119399.P13203551931056908095

