import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A371300: Triangle read by rows: Riordan array (1/(1 - x), (1 + x)/(1 - x - x^2)).

The programs for A371300, there is no canonical definition to state claims against.
-/

/-! ## A371300.P3204333158436171989

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)-A073424(A066182(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A371300.P3204333158436171989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n - A073424 (A066182 (n + 1)).toNat

end

end A371300.P3204333158436171989

/-! ## A371300.P12698574141841423392

`2*T(n-1,k-1)+T(n-1,k)+T(n-2,k-1)+T(n-2,k)-A181153(A084938(n))` with `a(0)=1, a(1)=1`
-/

namespace A371300.P12698574141841423392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n - A181153 (A084938 n).toNat

end

end A371300.P12698574141841423392

/-! ## A371300.P18381872299690622817

`2*T(n-1,k-1)+T(n-1,k)+T(n-2,k-1)+T(n-2,k)-A181153(A209689(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A371300.P18381872299690622817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n - A181153 (A209689 (n + 1)).toNat

end

end A371300.P18381872299690622817

/-! ## A371300.P1440302278366495837

`A085516(A299444(n))`
-/

namespace A371300.P1440302278366495837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085516 (A299444 n).toNat

end

end A371300.P1440302278366495837

/-! ## A371300.P2567623805279070049

`A322967(C(A007318(n)+2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1), 2))` with `a(0)=1, a(1)=1`
-/

namespace A371300.P2567623805279070049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A322967 (Nat.choose (A007318 n + (2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - 2 * SequenceMachineLib.triUp2Left a n)).toNat 2)

end

end A371300.P2567623805279070049

/-!
# A371301: Expansion of (x^2 + x - 1)/((1 - x)*(2*x^2 + 3*x - 1)). Row sums of A371300.

The programs for A371301, the canonical program `A371301.P12359518584367882938` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371301 has offset 0).

The definition of A371301 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^2)/(1-4x+x^2+2x^3))` (program `A371301.P12359518584367882938`, by `A371301.P12359518584367882938.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371301.P12359518584367882938

`ogf((1-x-x^2)/(1-4x+x^2+2x^3))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371301

/-- `ogf((1-x-x^2)/(1-4x+x^2+2x^3))` -/
def P12359518584367882938.Spec : Prop :=
  ∀ n, P12359518584367882938.a n = A371301 n

theorem P12359518584367882938.correct : P12359518584367882938.Spec := by
  intro n
  simp only [A371301]

end A371301

/-! ## A371301.P1682074715369965557

`∑[ogf((-1+x+x^2)/(-1+3x+2x^2))]`
-/

namespace A371301.P1682074715369965557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -3, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371301.P1682074715369965557

namespace A371301

/-- `∑[ogf((-1+x+x^2)/(-1+3x+2x^2))]` -/
def P1682074715369965557.Spec : Prop :=
  ∀ n, P1682074715369965557.a n = A371301 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1682074715369965557.correct : P1682074715369965557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371301, Nat.add_sub_cancel, A371301.P1682074715369965557.f1, A371301.P1682074715369965557.a, A371301.P12359518584367882938.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -1] [1, -4, 1, 2] [1] [1, -4, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -1] [1, -3, -2] [1] [1, -3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A371301

/-! ## A371301.P6953733512274270246

`2*a(n-2)+3*a(n-1)-1` with `a(0)=1, a(1)=3`
-/

namespace A371301.P6953733512274270246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 2) + (3 * a (n - 1) - 1)

end

end A371301.P6953733512274270246

namespace A371301

/-- `2*a(n-2)+3*a(n-1)-1` -/
def P6953733512274270246.Spec : Prop :=
  ∀ n, P6953733512274270246.a n = A371301 n

/-- Found by the tactic `generating_function`. -/
theorem P6953733512274270246.correct : P6953733512274270246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371301, Nat.add_sub_cancel, A371301.P6953733512274270246.a, A371301.P12359518584367882938.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371301

/-! ## A371301.P4879340385981918091

`2*a(n-2)-(1-3*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A371301.P4879340385981918091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 2) - (1 - 3 * a (n - 1))

end

end A371301.P4879340385981918091

namespace A371301

/-- `2*a(n-2)-(1-3*a(n-1))` -/
def P4879340385981918091.Spec : Prop :=
  ∀ n, P4879340385981918091.a n = A371301 n

/-- Found by the tactic `generating_function`. -/
theorem P4879340385981918091.correct : P4879340385981918091.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371301, Nat.add_sub_cancel, A371301.P4879340385981918091.a, A371301.P12359518584367882938.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371301

/-! ## A371301.P8072154903300119893

`A193653(n+1)/2`
-/

namespace A371301.P8072154903300119893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193653 (n + 1) : ℚ) / 2

end

end A371301.P8072154903300119893

namespace A371301

/-- `A193653(n+1)/2` -/
def P8072154903300119893.Spec : Prop :=
  ∀ n, P8072154903300119893.a n = (A371301 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8072154903300119893.correct : P8072154903300119893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371301, Nat.add_sub_cancel, A371301.P8072154903300119893.a, A371301.P12359518584367882938.a, A193653, A193653.P16042560203958718163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -1] [1, -4, 1, 2] [1] [1, -4, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A371301

/-! ## A371301.P10515133183568522097

`A007482(n+1)-(A180144(n)+A180143(n))`
-/

namespace A371301.P10515133183568522097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007482 (n + 1) - (A180144 n + A180143 n)

end

end A371301.P10515133183568522097

namespace A371301

/-- `A007482(n+1)-(A180144(n)+A180143(n))` -/
def P10515133183568522097.Spec : Prop :=
  ∀ n, P10515133183568522097.a n = A371301 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10515133183568522097.correct : P10515133183568522097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371301] [A371301.P10515133183568522097.a, A371301.P12359518584367882938.a] [A007482, A007482.P7309551570717837423.a, A180143, A180143.P2522768059494964308.a, A180144, A180144.P4532584475791517493.a]

end A371301

/-!
# A371308: Expansion of e.g.f. Product_{k>=1} (1 + x^k/k!)^prime(k).

The programs for A371308, there is no canonical definition to state claims against.
-/

/-! ## A371308.P17299609311011542995

`A049093(∑[A367059(n)])`
-/

namespace A371308.P17299609311011542995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049093 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A371308.P17299609311011542995

/-! ## A371308.P10891253292420684654

`A165199(A148762(n+1))`
-/

namespace A371308.P10891253292420684654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165199 (A148762 (n + 1)).toNat

end

end A371308.P10891253292420684654

/-!
# A371309: Expansion of e.g.f. Product_{k>=1} (1 + x^k/k!)^(k^2).

The programs for A371309, there is no canonical definition to state claims against.
-/

/-! ## A371309.P37840322190860498

`A086335(xor(A000295(n), A006957(n)))`
-/

namespace A371309.P37840322190860498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086335 (Int.xor (A000295 n) (A006957 n)).toNat

end

end A371309.P37840322190860498

/-!
# A371310: Expansion of e.g.f. Product_{k>=1} (1 + prime(k)*x^k/k!).

The programs for A371310, there is no canonical definition to state claims against.
-/

/-! ## A371310.P1255415193405480600

`A322572(A302687(n+1))`
-/

namespace A371310.P1255415193405480600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322572 (A302687 (n + 1)).toNat

end

end A371310.P1255415193405480600

/-! ## A371310.P3460620663669530458

`A130131(A284906(n+1)%A071893(2*(n+1)))`
-/

namespace A371310.P3460620663669530458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130131 (Int.tmod (A284906 (n + 1)) (A071893 (2 * (n + 1)))).toNat

end

end A371310.P3460620663669530458

/-!
# A371312: Expansion of e.g.f. Product_{k>=1} 1 / (1 - x^k/k!)^2.

The programs for A371312, there is no canonical definition to state claims against.
-/

/-! ## A371312.P6515935546769191418

`∑{#}[n, C(n, #)*A005651(#)*A005651(n-#)]`
-/

namespace A371312.P6515935546769191418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A005651 k * A005651 (n - k)

end

end A371312.P6515935546769191418

/-! ## A371312.P7038557951268422100

`A172427(n)+A000720(A270369(n))`
-/

namespace A371312.P7038557951268422100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172427 n + A000720 (A270369 n).toNat

end

end A371312.P7038557951268422100

/-!
# A371313: Expansion of e.g.f. Product_{k>=1} 1 / (1 - x^k/k)^2.

The programs for A371313, there is no canonical definition to state claims against.
-/

/-! ## A371313.P10462741867477711301

`∑{#}[n, C(n, #)*A007841(#)*A007841(n-#)]`
-/

namespace A371313.P10462741867477711301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A007841 k * A007841 (n - k)

end

end A371313.P10462741867477711301

/-!
# A371314: E.g.f. satisfies A(x) = -log(1 - x)/(1 - A(x))^2.

The programs for A371314, there is no canonical definition to state claims against.
-/

/-! ## A371314.P1406199086258054196

`record[Δ[A098988(A326248(n))]]`
-/

namespace A371314.P1406199086258054196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098988 (A326248 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371314.P1406199086258054196

/-!
# A371315: E.g.f. satisfies A(x) = -log(1 - x)/(1 - A(x))^3.

The programs for A371315, there is no canonical definition to state claims against.
-/

/-! ## A371315.P13313320995123188713

`A153781(A089006(n))`
-/

namespace A371315.P13313320995123188713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153781 (A089006 n).toNat

end

end A371315.P13313320995123188713

/-!
# A371316: E.g.f. satisfies A(x) = (exp(x) - 1)/(1 - A(x))^2.

The programs for A371316, there is no canonical definition to state claims against.
-/

/-! ## A371316.P7576121744570263786

`A098831(A007056(n))`
-/

namespace A371316.P7576121744570263786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098831 (A007056 n).toNat

end

end A371316.P7576121744570263786

/-!
# A371317: E.g.f. satisfies A(x) = (exp(x) - 1)/(1 - A(x))^3.

The programs for A371317, there is no canonical definition to state claims against.
-/

/-! ## A371317.P9805865712953716757

`∑[A060681(A348858(n))]`
-/

namespace A371317.P9805865712953716757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (A348858 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371317.P9805865712953716757

/-!
# A371318: E.g.f. satisfies A(x) = exp(x) + x*A(x)^3.

The programs for A371318, the canonical program `A371318.P10920657284145730969` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371318 has offset 0).

The definition of A371318 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371318.P10920657284145730969

`n!*∑{#}[n, (2*#+1)^(n-#-1)*C(3*#, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371318

/-- `n!*∑{#}[n, (2*#+1)^(n-#-1)*C(3*#, #)/(n-#)!]` -/
def P10920657284145730969.Spec : Prop :=
  ∀ n, P10920657284145730969.a n = (A371318 n : ℚ)

end A371318

/-!
# A371319: E.g.f. satisfies A(x) = exp(x) + x^2*A(x)^2.

The programs for A371319, the canonical program `A371319.P11023482425077197836` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371319 has offset 0).

The definition of A371319 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371319.P11023482425077197836

`n!*∑{#}[floor(n/2), (#+1)^(n-2*#-1)*C(2*#, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371319

/-- `n!*∑{#}[floor(n/2), (#+1)^(n-2*#-1)*C(2*#, #)/(n-2*#)!]` -/
def P11023482425077197836.Spec : Prop :=
  ∀ n, P11023482425077197836.a n = (A371319 n : ℚ)

end A371319

/-! ## A371319.P12190437353269595777

`n*A172311(floor(n!/2))+1`
-/

namespace A371319.P12190437353269595777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A172311 ⌊(Nat.factorial n : ℚ) / 2⌋.toNat + 1

end

end A371319.P12190437353269595777

namespace A371319

/-- `n*A172311(floor(n!/2))+1` -/
def P12190437353269595777.Spec : Prop :=
  ∀ n, P12190437353269595777.a n = A371319 n

end A371319

/-!
# A371320: E.g.f. satisfies A(x) = exp(x) + x^2*A(x)^3.

The programs for A371320, there is no canonical definition to state claims against.
-/

/-! ## A371320.P5209048488737482404

`A194598(1+a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A371320.P5209048488737482404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A194598 (1 + a (n - 1)).toNat

end

end A371320.P5209048488737482404

/-! ## A371320.P14046470368572735399

`or(1, A001615(A338193(n)))`
-/

namespace A371320.P14046470368572735399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A001615 (A338193 n).toNat)

end

end A371320.P14046470368572735399

/-!
# A371326: E.g.f. satisfies A(x) = log(1 + x/(1 - A(x)))/(1 - A(x))^2.

The programs for A371326, there is no canonical definition to state claims against.
-/

/-! ## A371326.P15314309471253200827

`A186106(A116735(n+1))`
-/

namespace A371326.P15314309471253200827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186106 (A116735 (n + 1)).toNat

end

end A371326.P15314309471253200827

/-!
# A371327: E.g.f. satisfies A(x) = -log(1 - x/(1 - A(x)))/(1 - A(x)).

The programs for A371327, there is no canonical definition to state claims against.
-/

/-! ## A371327.P6956351527888972731

`A079688(A275557(n+2))+n`
-/

namespace A371327.P6956351527888972731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079688 (A275557 (n + 2)).toNat + (n : ℤ)

end

end A371327.P6956351527888972731

/-!
# A371328: E.g.f. satisfies A(x) = -log(1 - x/(1 - A(x)))/(1 - A(x))^2.

The programs for A371328, there is no canonical definition to state claims against.
-/

/-! ## A371328.P620122881263960772

`A003415(A011861(n)+A003422(2*n))`
-/

namespace A371328.P620122881263960772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A011861 n + A003422 (2 * n)).toNat

end

end A371328.P620122881263960772

/-!
# A371329: E.g.f. satisfies A(x) = (exp(x/(1 - A(x))) - 1)/(1 - A(x)).

The programs for A371329, there is no canonical definition to state claims against.
-/

/-! ## A371329.P543886557534327273

`A083338(A005258(n))+n`
-/

namespace A371329.P543886557534327273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083338 (A005258 n).toNat + (n : ℤ)

end

end A371329.P543886557534327273

/-!
# A371330: E.g.f. satisfies A(x) = (exp(x/(1 - A(x))) - 1)/(1 - A(x))^2.

The programs for A371330, there is no canonical definition to state claims against.
-/

/-! ## A371330.P10644818745987199897

`A008620(A387000(n))-A387019(n)`
-/

namespace A371330.P10644818745987199897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A387000 n).toNat - A387019 n

end

end A371330.P10644818745987199897

/-!
# A371339: a(n) = Product_{k=1..n} A000178(k)^k.

The programs for A371339, there is no canonical definition to state claims against.
-/

/-! ## A371339.P6934904987985834019

`∏[∏[n!]^n]`
-/

namespace A371339.P6934904987985834019
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A371339.P6934904987985834019

/-!
# A371341: G.f. A(x) satisfies A(x) = 1 + x/A(x) * (1 + A(x)^5).

The programs for A371341, there is no canonical definition to state claims against.
-/

/-! ## A371341.P7880093574825091721

`2*A360093(a(n-1))` with `a(0)=1`
-/

namespace A371341.P7880093574825091721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A360093 (a (n - 1)).toNat

end

end A371341.P7880093574825091721

/-!
# A371342: E.g.f. satisfies A(x) = log(1 + x/(1 - A(x))).

The programs for A371342, there is no canonical definition to state claims against.
-/

/-! ## A371342.P12208226839704702190

`A070098(∑{d}[A038054(n), #])`
-/

namespace A371342.P12208226839704702190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070098 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A371342.P12208226839704702190

/-! ## A371342.P4780886501545191066

`A004526(A355471(char[1]+n))`
-/

namespace A371342.P4780886501545191066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A355471 ((if ∃ j, f1 j = n then 1 else 0) + n)).toNat

end

end A371342.P4780886501545191066

/-!
# A371344: a(n)/144 is the minimum squared volume > 0 of a tetrahedron with integer edge lengths whose largest is n.

The programs for A371344, there is no canonical definition to state claims against.
-/

/-! ## A371344.P4495827803943882829

`A033428(n+1)-A099257(A335405(2*n+1))`
-/

namespace A371344.P4495827803943882829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 (n + 1) - A099257 (A335405 (2 * n + 1)).toNat

end

end A371344.P4495827803943882829

/-! ## A371344.P11000451124316198290

`A033428(n+1)-A127616(A348129(2*n))`
-/

namespace A371344.P11000451124316198290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 (n + 1) - A127616 (A348129 (2 * n)).toNat

end

end A371344.P11000451124316198290

/-!
# A371345: a(n) is the number of distinct volumes > 0 of tetrahedra with edges of integer length whose largest is n.

The programs for A371345, there is no canonical definition to state claims against.
-/

/-! ## A371345.P13234814246888542774

`A360104(A004186(3*n))+A034262(n)`
-/

namespace A371345.P13234814246888542774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360104 (A004186 (3 * n)).toNat + A034262 n

end

end A371345.P13234814246888542774

/-!
# A371346: a(n) is the largest prime < prime(n)^prime(n).

The programs for A371346, there is no canonical definition to state claims against.
-/

/-! ## A371346.P12788849659293436075

`A098681(A000040(1+n))`
-/

namespace A371346.P12788849659293436075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098681 (A000040 (1 + n)).toNat

end

end A371346.P12788849659293436075

/-! ## A371346.P9087200483181616529

`A051674(n+1)-A388418(n+1)`
-/

namespace A371346.P9087200483181616529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051674 (n + 1) - A388418 (n + 1)

end

end A371346.P9087200483181616529

/-!
# A371347: a(n) is the least prime > prime(n)^prime(n).

The programs for A371347, there is no canonical definition to state claims against.
-/

/-! ## A371347.P4412053989520445734

`A098682(Δ[A007504(n)])`
-/

namespace A371347.P4412053989520445734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098682 (f1 (n + 1) - f1 n).toNat

end

end A371347.P4412053989520445734

/-! ## A371347.P8965019236562263562

`A388417(n+1)+A051674(n+1)`
-/

namespace A371347.P8965019236562263562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388417 (n + 1) + A051674 (n + 1)

end

end A371347.P8965019236562263562

/-!
# A371350: Number of chiral pairs of polyominoes composed of n tetrahedral cells of the hyperbolic regular tiling with Schläfli symbol {3,3,oo}.

The programs for A371350, there is no canonical definition to state claims against.
-/

/-! ## A371350.P11965706404876687599

`A007173(n+1)-A027610(n+1)`
-/

namespace A371350.P11965706404876687599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007173 (n + 1) - A027610 (n + 1)

end

end A371350.P11965706404876687599

/-! ## A371350.P16580108233558159451

`A027610(n+1)-A371351(n+1)`
-/

namespace A371350.P16580108233558159451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027610 (n + 1) - A371351 (n + 1)

end

end A371350.P16580108233558159451

/-! ## A371350.P8924122438599845290

`(A007173(n+1)-A371351(n+1))/2`
-/

namespace A371350.P8924122438599845290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007173 (n + 1) - A371351 (n + 1) : ℚ) / 2

end

end A371350.P8924122438599845290

/-! ## A371350.P1527439344342494521

`A007173(1+n)%A027610(n+1)`
-/

namespace A371350.P1527439344342494521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007173 (1 + n)) (A027610 (n + 1))

end

end A371350.P1527439344342494521

/-! ## A371350.P3447712400460659155

`A174221(A007173(n+1)-A371351(n+1))`
-/

namespace A371350.P3447712400460659155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174221 (A007173 (n + 1) - A371351 (n + 1)).toNat

end

end A371350.P3447712400460659155

/-!
# A371351: Number of achiral polyominoes composed of n tetrahedral cells of the hyperbolic regular tiling with Schläfli symbol {3,3,oo}.

The programs for A371351, there is no canonical definition to state claims against.
-/

/-! ## A371351.P12239880927700481673

`A027610(n+1)-A371350(n+1)`
-/

namespace A371351.P12239880927700481673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027610 (n + 1) - A371350 (n + 1)

end

end A371351.P12239880927700481673

/-! ## A371351.P4425534560157367020

`2*A027610(n+1)-A007173(n+1)`
-/

namespace A371351.P4425534560157367020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027610 (n + 1) - A007173 (n + 1)

end

end A371351.P4425534560157367020

/-! ## A371351.P16107697826457218185

`A007173(n+1)-2*A371350(n+1)`
-/

namespace A371351.P16107697826457218185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007173 (n + 1) - 2 * A371350 (n + 1)

end

end A371351.P16107697826457218185

/-! ## A371351.P5351727877115627419

`A102451(A352044(n))`
-/

namespace A371351.P5351727877115627419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102451 (A352044 n).toNat

end

end A371351.P5351727877115627419

/-! ## A371351.P10099688310971190439

`A342777(A000628(n+1))`
-/

namespace A371351.P10099688310971190439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342777 (A000628 (n + 1)).toNat

end

end A371351.P10099688310971190439

/-!
# A371352: Prime numbers such that the sum of their prime digits is equal to the sum of their nonprime digits.

The programs for A371352, there is no canonical definition to state claims against.
-/

/-! ## A371352.P9764841789505396725

`∩[A158087(n+1), A118592(n)]`
-/

namespace A371352.P9764841789505396725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118592 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371352.P9764841789505396725

/-!
# A371355: Minimum diameter of a Cayley graph on the cyclic group Z_n with two generators.

The programs for A371355, the canonical program `A371355.P4954341584235417044` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371355 has offset 1).

The definition of A371355 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371355.P4954341584235417044

`ceil((sqrt(2*(n+1)-1)-1)/2)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371355

/-- `ceil((sqrt(2*(n+1)-1)-1)/2)` -/
def P4954341584235417044.Spec : Prop :=
  ∀ n, P4954341584235417044.a n = A371355 (n + 1)

theorem P4954341584235417044.correct : P4954341584235417044.Spec := by
  intro n
  simp only [A371355, Nat.add_sub_cancel]

end A371355

/-! ## A371355.P5467206927298904006

`dr(round(sqrt(n/2)))`
-/

namespace A371355.P5467206927298904006
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.roundAway (Real.sqrt ((n : ℚ) / 2 : ℝ)))

end

end A371355.P5467206927298904006

namespace A371355

/-- `dr(round(sqrt(n/2)))` -/
def P5467206927298904006.Spec : Prop :=
  ∀ n, (P5467206927298904006.a n : ℤ) = A371355 (n + 1)

end A371355

/-! ## A371355.P8084261716394023062

`round(sqrt(∑[n%2]))`
-/

namespace A371355.P8084261716394023062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A371355.P8084261716394023062

namespace A371355

/-- `round(sqrt(∑[n%2]))` -/
def P8084261716394023062.Spec : Prop :=
  ∀ n, P8084261716394023062.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P16321094438427288027

`round(sqrt(∑[and(1, n)]))`
-/

namespace A371355.P16321094438427288027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A371355.P16321094438427288027

namespace A371355

/-- `round(sqrt(∑[and(1, n)]))` -/
def P16321094438427288027.Spec : Prop :=
  ∀ n, P16321094438427288027.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P226563042049093535

`and(7, round(sqrt(n/2)))`
-/

namespace A371355.P226563042049093535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (SequenceMachineLib.roundAway (Real.sqrt ((n : ℚ) / 2 : ℝ)))

end

end A371355.P226563042049093535

namespace A371355

/-- `and(7, round(sqrt(n/2)))` -/
def P226563042049093535.Spec : Prop :=
  ∀ n, P226563042049093535.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P6469458614344505940

`round(sqrt(or(n, n)/2))`
-/

namespace A371355.P6469458614344505940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((Nat.lor n n : ℚ) / 2 : ℝ))

end

end A371355.P6469458614344505940

namespace A371355

/-- `round(sqrt(or(n, n)/2))` -/
def P6469458614344505940.Spec : Prop :=
  ∀ n, P6469458614344505940.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P6162392036795352630

`fp[Δ[n²]²/2]`
-/

namespace A371355.P6162392036795352630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2 : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A371355.P6162392036795352630

namespace A371355

/-- `fp[Δ[n²]²/2]` -/
def P6162392036795352630.Spec : Prop :=
  ∀ n, (P6162392036795352630.a n : ℤ) = A371355 (n + 1)

end A371355

/-! ## A371355.P3596688593883881953

`round(n/(1+row(n)))`
-/

namespace A371355.P3596688593883881953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (1 + SequenceMachineLib.triRow n : ℚ))

end

end A371355.P3596688593883881953

namespace A371355

/-- `round(n/(1+row(n)))` -/
def P3596688593883881953.Spec : Prop :=
  ∀ n, P3596688593883881953.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P14902837968665773427

`ceil(n/(2+row(n)))`
-/

namespace A371355.P14902837968665773427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (2 + SequenceMachineLib.triRow n : ℚ)⌉

end

end A371355.P14902837968665773427

namespace A371355

/-- `ceil(n/(2+row(n)))` -/
def P14902837968665773427.Spec : Prop :=
  ∀ n, P14902837968665773427.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P16303953327600393064

`round(sqrt(ceil(n/2)))%35`
-/

namespace A371355.P16303953327600393064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (⌈(n : ℚ) / 2⌉ : ℝ))) 35

end

end A371355.P16303953327600393064

namespace A371355

/-- `round(sqrt(ceil(n/2)))%35` -/
def P16303953327600393064.Spec : Prop :=
  ∀ n, P16303953327600393064.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P14673052224751842768

`floor(fp[n²/2]/2)`
-/

namespace A371355.P14673052224751842768
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℚ) / 2⌋

end

end A371355.P14673052224751842768

namespace A371355

/-- `floor(fp[n²/2]/2)` -/
def P14673052224751842768.Spec : Prop :=
  ∀ n, P14673052224751842768.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P12174372060031718867

`∑[char[or(1, 4*∑[n])]]`
-/

namespace A371355.P12174372060031718867
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * (∑ j ∈ Finset.range (n + 1), f3 j))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371355.P12174372060031718867

namespace A371355

/-- `∑[char[or(1, 4*∑[n])]]` -/
def P12174372060031718867.Spec : Prop :=
  ∀ n, (P12174372060031718867.a n : ℤ) = A371355 (n + 1)

end A371355

/-! ## A371355.P9291854395557800300

`∑[char[xor(1, ∑[4*n])]]`
-/

namespace A371355.P9291854395557800300
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371355.P9291854395557800300

namespace A371355

/-- `∑[char[xor(1, ∑[4*n])]]` -/
def P9291854395557800300.Spec : Prop :=
  ∀ n, (P9291854395557800300.a n : ℤ) = A371355 (n + 1)

end A371355

/-! ## A371355.P13750991691033173114

`round(sqrt(log(sqrt(cosh(n+1)))))`
-/

namespace A371355.P13750991691033173114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Real.log (Real.sqrt (Real.cosh (n + 1 : ℝ)))))

end

end A371355.P13750991691033173114

namespace A371355

/-- `round(sqrt(log(sqrt(cosh(n+1)))))` -/
def P13750991691033173114.Spec : Prop :=
  ∀ n, P13750991691033173114.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P16781030771619503614

`round(sqrt(log(sqrt(sinh(n+1)))))`
-/

namespace A371355.P16781030771619503614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Real.log (Real.sqrt (Real.sinh (n + 1 : ℝ)))))

end

end A371355.P16781030771619503614

namespace A371355

/-- `round(sqrt(log(sqrt(sinh(n+1)))))` -/
def P16781030771619503614.Spec : Prop :=
  ∀ n, P16781030771619503614.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P3734655338341265508

`ceil(n/(fp[∑[n]]+1))`
-/

namespace A371355.P3734655338341265508
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1 : ℚ)⌉

end

end A371355.P3734655338341265508

namespace A371355

/-- `ceil(n/(fp[∑[n]]+1))` -/
def P3734655338341265508.Spec : Prop :=
  ∀ n, P3734655338341265508.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P11915275881468452279

`ceil(n/fp[∑[n]-n])`
-/

namespace A371355.P11915275881468452279
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℚ)⌉

end

end A371355.P11915275881468452279

namespace A371355

/-- `ceil(n/fp[∑[n]-n])` -/
def P11915275881468452279.Spec : Prop :=
  ∀ n, P11915275881468452279.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P9945815350933484584

`∑[char[4*C(n, 2)+1]]`
-/

namespace A371355.P9945815350933484584
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose n 2 + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371355.P9945815350933484584

namespace A371355

/-- `∑[char[4*C(n, 2)+1]]` -/
def P9945815350933484584.Spec : Prop :=
  ∀ n, (P9945815350933484584.a n : ℤ) = A371355 (n + 1)

end A371355

/-! ## A371355.P9261812736022356567

`comp[∑[or(1, 4*n)]]-n`
-/

namespace A371355.P9261812736022356567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A371355.P9261812736022356567

namespace A371355

/-- `comp[∑[or(1, 4*n)]]-n` -/
def P9261812736022356567.Spec : Prop :=
  ∀ n, P9261812736022356567.a n = A371355 (n + 1)

end A371355

/-! ## A371355.P9212496330168487682

`comp[∑[xor(1, 4*n)]]-n`
-/

namespace A371355.P9212496330168487682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A371355.P9212496330168487682

namespace A371355

/-- `comp[∑[xor(1, 4*n)]]-n` -/
def P9212496330168487682.Spec : Prop :=
  ∀ n, P9212496330168487682.a n = A371355 (n + 1)

end A371355

/-!
# A371357: a(n) = 2^(n - HammingWeight(n)) * binomial(2*n, n).

The programs for A371357, the canonical program `A371357.P11199775498877504883` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371357 has offset 0).

The definition of A371357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371357.P335155386575021953

`2^(n-A000120(n))*C(2*n, n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A371357.P335155386575021953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - A000120 n : ℤ) * (Nat.choose (2 * n) n : ℚ)

end

end A371357.P335155386575021953

namespace A371357

/-- `2^(n-A000120(n))*C(2*n, n)` -/
def P335155386575021953.Spec : Prop :=
  ∀ n, P335155386575021953.a n = (A371357 n : ℚ)

end A371357

/-! ## A371357.P11199775498877504883

`A060818(n)*A000984(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A371357

/-- `A060818(n)*A000984(n)` -/
def P11199775498877504883.Spec : Prop :=
  ∀ n, P11199775498877504883.a n = A371357 n

theorem P11199775498877504883.correct : P11199775498877504883.Spec := by
  intro n
  simp only [A371357]

end A371357

/-! ## A371357.P2485406606489158079

`lcm(C(2*n, n), 2^n)`
-/

namespace A371357.P2485406606489158079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.choose (2 * n) n) (2 ^ n)

end

end A371357.P2485406606489158079

namespace A371357

/-- `lcm(C(2*n, n), 2^n)` -/
def P2485406606489158079.Spec : Prop :=
  ∀ n, (P2485406606489158079.a n : ℤ) = A371357 n

end A371357

/-! ## A371357.P5681651698438604189

`2^n*A001790(n)`
-/

namespace A371357.P5681651698438604189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001790 n

end

end A371357.P5681651698438604189

namespace A371357

/-- `2^n*A001790(n)` -/
def P5681651698438604189.Spec : Prop :=
  ∀ n, P5681651698438604189.a n = A371357 n

end A371357

/-! ## A371357.P9239547433342393107

`lcm(2^n, A000984(n))`
-/

namespace A371357.P9239547433342393107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ n : ℤ) (A000984 n)

end

end A371357.P9239547433342393107

namespace A371357

/-- `lcm(2^n, A000984(n))` -/
def P9239547433342393107.Spec : Prop :=
  ∀ n, (P9239547433342393107.a n : ℤ) = A371357 n

end A371357

/-! ## A371357.P6735358457716113086

`lcm(A001790(n), A120617(n))`
-/

namespace A371357.P6735358457716113086
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001790 n) (A120617 n)

end

end A371357.P6735358457716113086

namespace A371357

/-- `lcm(A001790(n), A120617(n))` -/
def P6735358457716113086.Spec : Prop :=
  ∀ n, (P6735358457716113086.a n : ℤ) = A371357 n

end A371357

/-! ## A371357.P5743625427407192817

`lcm(A088218(n), A122803(n))`
-/

namespace A371357.P5743625427407192817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A088218 n) (A122803 n)

end

end A371357.P5743625427407192817

namespace A371357

/-- `lcm(A088218(n), A122803(n))` -/
def P5743625427407192817.Spec : Prop :=
  ∀ n, (P5743625427407192817.a n : ℤ) = A371357 n

end A371357

/-! ## A371357.P12754623819738932423

`lcm(A110556(n), A143126(n))`
-/

namespace A371357.P12754623819738932423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A110556 n) (A143126 n)

end

end A371357.P12754623819738932423

namespace A371357

/-- `lcm(A110556(n), A143126(n))` -/
def P12754623819738932423.Spec : Prop :=
  ∀ n, (P12754623819738932423.a n : ℤ) = A371357 n

end A371357

/-! ## A371357.P12587166140452162854

`A014964(n+1)*A098597(n)`
-/

namespace A371357.P12587166140452162854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014964 (n + 1) * A098597 n

end

end A371357.P12587166140452162854

namespace A371357

/-- `A014964(n+1)*A098597(n)` -/
def P12587166140452162854.Spec : Prop :=
  ∀ n, P12587166140452162854.a n = A371357 n

end A371357

/-! ## A371357.P8129289851910454733

`A056040(2*n)*A060818(n)`
-/

namespace A371357.P8129289851910454733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (2 * n) * A060818 n

end

end A371357.P8129289851910454733

namespace A371357

/-- `A056040(2*n)*A060818(n)` -/
def P8129289851910454733.Spec : Prop :=
  ∀ n, P8129289851910454733.a n = A371357 n

end A371357

/-! ## A371357.P11319499432168264041

`A000079(n)*A163590(2*n)`
-/

namespace A371357.P11319499432168264041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A163590 (2 * n)

end

end A371357.P11319499432168264041

namespace A371357

/-- `A000079(n)*A163590(2*n)` -/
def P11319499432168264041.Spec : Prop :=
  ∀ n, P11319499432168264041.a n = A371357 n

end A371357

/-! ## A371357.P293167039905015764

`A001790(n)*A300622(2*n)`
-/

namespace A371357.P293167039905015764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n * A300622 (2 * n)

end

end A371357.P293167039905015764

namespace A371357

/-- `A001790(n)*A300622(2*n)` -/
def P293167039905015764.Spec : Prop :=
  ∀ n, P293167039905015764.a n = A371357 n

end A371357

/-! ## A371357.P148242565958696453

`A000051(n)*A001790(n)-A001790(n)`
-/

namespace A371357.P148242565958696453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A001790 n - A001790 n

end

end A371357.P148242565958696453

namespace A371357

/-- `A000051(n)*A001790(n)-A001790(n)` -/
def P148242565958696453.Spec : Prop :=
  ∀ n, P148242565958696453.a n = A371357 n

end A371357

/-! ## A371357.P6993535490007516965

`A001790(n)/A060818(n)*A046161(n)`
-/

namespace A371357.P6993535490007516965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001790 n : ℚ) / (A060818 n : ℚ) * (A046161 n : ℚ)

end

end A371357.P6993535490007516965

namespace A371357

/-- `A001790(n)/A060818(n)*A046161(n)` -/
def P6993535490007516965.Spec : Prop :=
  ∀ n, P6993535490007516965.a n = (A371357 n : ℚ)

end A371357

/-! ## A371357.P11711259494402203538

`A001790(n)/A086117(n+1)*A101926(n)`
-/

namespace A371357.P11711259494402203538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001790 n : ℚ) / (A086117 (n + 1) : ℚ) * (A101926 n : ℚ)

end

end A371357.P11711259494402203538

namespace A371357

/-- `A001790(n)/A086117(n+1)*A101926(n)` -/
def P11711259494402203538.Spec : Prop :=
  ∀ n, P11711259494402203538.a n = (A371357 n : ℚ)

end A371357

/-! ## A371357.P6739390573173337523

`A059304(n)/A004982(n)*A067002(n)`
-/

namespace A371357.P6739390573173337523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059304 n : ℚ) / (A004982 n : ℚ) * (A067002 n : ℚ)

end

end A371357.P6739390573173337523

namespace A371357

/-- `A059304(n)/A004982(n)*A067002(n)` -/
def P6739390573173337523.Spec : Prop :=
  ∀ n, P6739390573173337523.a n = (A371357 n : ℚ)

end A371357

/-!
# A371358: Number of binary strings of length n which have more 00 than 01 substrings.

The programs for A371358, there is no canonical definition to state claims against.
-/

/-! ## A371358.P7610945826544784039

`2*a(n-1)+A163493(n-1)-A163493(n-2)-A370048(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A371358.P7610945826544784039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 2] fun n a =>
  2 * a (n - 1) + A163493 (n - 1) - A163493 (n - 2) - A370048 (n - 2)

end

end A371358.P7610945826544784039

/-! ## A371358.P7852866996670675893

`2^n-A163493(n)-A371564(n)`
-/

namespace A371358.P7852866996670675893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A163493 n - A371564 n

end

end A371358.P7852866996670675893

/-! ## A371358.P124143970093468698

`2^n-(A371564(n)+A163493(n))`
-/

namespace A371358.P124143970093468698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (A371564 n + A163493 n)

end

end A371358.P124143970093468698

/-! ## A371358.P13266953108164100364

`A024327(∑[A084509(n)])`
-/

namespace A371358.P13266953108164100364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024327 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A371358.P13266953108164100364

/-! ## A371358.P17600707831058044295

`A112754(A021103(n)+A000108(n))`
-/

namespace A371358.P17600707831058044295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112754 (A021103 n + A000108 n).toNat

end

end A371358.P17600707831058044295

/-!
# A371359: a(1)=1; for n>1, a(n) = a(n-1) / k if there exists an unused positive integer k (choose the smallest) such that a(n) is a distinct positive integer; otherwise a(n) = a(n-1) * k if the same conditions apply.

The programs for A371359, there is no canonical definition to state claims against.
-/

/-! ## A371359.P8443093166642349431

`A260850(n+1)%A001426(A117973(n))`
-/

namespace A371359.P8443093166642349431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A260850 (n + 1)) (A001426 (A117973 n).toNat)

end

end A371359.P8443093166642349431

/-! ## A371359.P3228282667436807435

`A008336(n+3)/A002034(A008336(n+3))`
-/

namespace A371359.P3228282667436807435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008336 (n + 3) : ℚ) / (A002034 (A008336 (n + 3)).toNat : ℚ)

end

end A371359.P3228282667436807435

/-!
# A371362: Expansion of (1/x) * Series_Reversion( x * (1-3*x)^2 / (1-2*x) ).

The programs for A371362, the canonical program `A371362.P3691003347454185148` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371362 has offset 0).

The definition of A371362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371362.P3691003347454185148

`1/(n+1)*∑{#}[n, 2^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371362

/-- `1/(n+1)*∑{#}[n, 2^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P3691003347454185148.Spec : Prop :=
  ∀ n, P3691003347454185148.a n = (A371362 n : ℚ)

end A371362

/-!
# A371364: Expansion of (1/x) * Series_Reversion( x * (1-4*x)^2 / (1-3*x) ).

The programs for A371364, the canonical program `A371364.P12477754901287759751` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371364 has offset 0).

The definition of A371364 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371364.P12477754901287759751

`1/(n+1)*∑{#}[n, 3^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371364

/-- `1/(n+1)*∑{#}[n, 3^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P12477754901287759751.Spec : Prop :=
  ∀ n, P12477754901287759751.a n = (A371364 n : ℚ)

end A371364

/-! ## A371364.P7715975706120874145

`A348957(Δ[n²])/2`
-/

namespace A371364.P7715975706120874145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348957 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A371364.P7715975706120874145

namespace A371364

/-- `A348957(Δ[n²])/2` -/
def P7715975706120874145.Spec : Prop :=
  ∀ n, P7715975706120874145.a n = (A371364 n : ℚ)

end A371364

/-! ## A371364.P2465962290609725656

`A372018(Δ[n²])/2`
-/

namespace A371364.P2465962290609725656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372018 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A371364.P2465962290609725656

namespace A371364

/-- `A372018(Δ[n²])/2` -/
def P2465962290609725656.Spec : Prop :=
  ∀ n, P2465962290609725656.a n = (A371364 n : ℚ)

end A371364

/-!
# A371366: Expansion of (1/x) * Series_Reversion( x * (1-5*x)^2 / (1-4*x) ).

The programs for A371366, the canonical program `A371366.P14153073842909579054` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371366 has offset 0).

The definition of A371366 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371366.P14153073842909579054

`1/(n+1)*∑{#}[n, 4^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371366

/-- `1/(n+1)*∑{#}[n, 4^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P14153073842909579054.Spec : Prop :=
  ∀ n, P14153073842909579054.a n = (A371366 n : ℚ)

end A371366

/-!
# A371367: Expansion of (1/x) * Series_Reversion( x * (1-6*x)^2 / (1-5*x) ).

The programs for A371367, the canonical program `A371367.P8661109892113654045` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371367 has offset 0).

The definition of A371367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371367.P8661109892113654045

`1/(n+1)*∑{#}[n, 5^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371367

/-- `1/(n+1)*∑{#}[n, 5^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P8661109892113654045.Spec : Prop :=
  ∀ n, P8661109892113654045.a n = (A371367 n : ℚ)

end A371367

/-!
# A371368: Expansion of (1/x) * Series_Reversion( x * (1-7*x)^2 / (1-6*x) ).

The programs for A371368, the canonical program `A371368.P17668933486189215657` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371368 has offset 0).

The definition of A371368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371368.P17668933486189215657

`1/(n+1)*∑{#}[n, 6^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371368

/-- `1/(n+1)*∑{#}[n, 6^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P17668933486189215657.Spec : Prop :=
  ∀ n, P17668933486189215657.a n = (A371368 n : ℚ)

end A371368

/-!
# A371369: Expansion of (1/x) * Series_Reversion( x * (1-8*x)^2 / (1-7*x) ).

The programs for A371369, the canonical program `A371369.P15044509152310362238` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371369 has offset 0).

The definition of A371369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371369.P15044509152310362238

`1/(n+1)*∑{#}[n, 7^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371369

/-- `1/(n+1)*∑{#}[n, 7^(n-#)*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P15044509152310362238.Spec : Prop :=
  ∀ n, P15044509152310362238.a n = (A371369 n : ℚ)

end A371369

/-!
# A371370: E.g.f. satisfies A(x) = -log(1 - x/(1 - A(x))^2).

The programs for A371370, there is no canonical definition to state claims against.
-/

/-! ## A371370.P13058735426383307757

`Δ[A039101(A365287(n))]`
-/

namespace A371370.P13058735426383307757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039101 (A365287 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371370.P13058735426383307757

/-!
# A371371: E.g.f. satisfies A(x) = exp(x/(1 - A(x))^2) - 1.

The programs for A371371, there is no canonical definition to state claims against.
-/

/-! ## A371371.P12180653780904954896

`A230980(A055792(n)+n)`
-/

namespace A371371.P12180653780904954896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A055792 n + (n : ℤ)).toNat

end

end A371371.P12180653780904954896

/-!
# A371372: a(n) = Sum_{d|2*n} binomial(4*n/d-1, 2*n/d)*phi(d)/(4*n) for n>0 with a(0)=0.

The programs for A371372, the canonical program `A371372.P9251335038951513083` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371372 has offset 0).

The definition of A371372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371372.P9251335038951513083

`∑{d}[2*n, C(4*n/#-1, 2*n/#)*A000010(#)/(4*n)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A371372

/-- `∑{d}[2*n, C(4*n/#-1, 2*n/#)*A000010(#)/(4*n)]` -/
def P9251335038951513083.Spec : Prop :=
  ∀ n, P9251335038951513083.a n = (A371372 n : ℚ)

end A371372

/-! ## A371372.P6323728812655408432

`floor(A003239(2*n)/2)`
-/

namespace A371372.P6323728812655408432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003239 (2 * n) : ℚ) / 2⌋

end

end A371372.P6323728812655408432

namespace A371372

/-- `floor(A003239(2*n)/2)` -/
def P6323728812655408432.Spec : Prop :=
  ∀ n, P6323728812655408432.a n = A371372 n

end A371372

/-! ## A371372.P139802388962903309

`(A003239(2*n)-A000007(n))/2`
-/

namespace A371372.P139802388962903309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003239 (2 * n) - A000007 n : ℚ) / 2

end

end A371372.P139802388962903309

namespace A371372

/-- `(A003239(2*n)-A000007(n))/2` -/
def P139802388962903309.Spec : Prop :=
  ∀ n, P139802388962903309.a n = (A371372 n : ℚ)

end A371372

/-! ## A371372.P2670284724121611998

`A003239(2*n)/2*A000035(A038889(n+1))`
-/

namespace A371372.P2670284724121611998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003239 (2 * n) : ℚ) / 2 * (A000035 (A038889 (n + 1)).toNat : ℚ)

end

end A371372.P2670284724121611998

namespace A371372

/-- `A003239(2*n)/2*A000035(A038889(n+1))` -/
def P2670284724121611998.Spec : Prop :=
  ∀ n, P2670284724121611998.a n = (A371372 n : ℚ)

end A371372

/-! ## A371372.P3462080706034514038

`A003239(2*n)/2*A000035(A106856(n+1))`
-/

namespace A371372.P3462080706034514038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003239 (2 * n) : ℚ) / 2 * (A000035 (A106856 (n + 1)).toNat : ℚ)

end

end A371372.P3462080706034514038

namespace A371372

/-- `A003239(2*n)/2*A000035(A106856(n+1))` -/
def P3462080706034514038.Spec : Prop :=
  ∀ n, P3462080706034514038.a n = (A371372 n : ℚ)

end A371372

/-!
# A371373: Place n equally spaced points around the circumference of a circle and then, for each pair of points, draw two distinct circles, whose radii are the same as the first circle, such that both points lie on their circumferences. The sequence gives the total number of vertices formed.

The programs for A371373, there is no canonical definition to state claims against.
-/

/-! ## A371373.P14709087332536056061

`A371375(n+1)-A371374(n+1)+1`
-/

namespace A371373.P14709087332536056061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371375 (n + 1) - A371374 (n + 1) + 1

end

end A371373.P14709087332536056061

/-! ## A371373.P1089804079802075302

`A371375(n+1)+A024000(A371374(n+1))`
-/

namespace A371373.P1089804079802075302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371375 (n + 1) + A024000 (A371374 (n + 1)).toNat

end

end A371373.P1089804079802075302

/-! ## A371373.P17808985967705654432

`A298212(A014192(3*n+2)+A004212(n))`
-/

namespace A371373.P17808985967705654432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298212 (A014192 (3 * n + 2) + A004212 n).toNat

end

end A371373.P17808985967705654432

/-!
# A371374: Place n equally spaced points around the circumference of a circle and then, for each pair of points, draw two distinct circles, whose radii are the same as the first circle, such that both points lie on their circumferences. The sequence gives the total number of regions formed.

The programs for A371374, there is no canonical definition to state claims against.
-/

/-! ## A371374.P12581619389016491580

`A371375(n+1)-A371373(n+1)+1`
-/

namespace A371374.P12581619389016491580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371375 (n + 1) - A371373 (n + 1) + 1

end

end A371374.P12581619389016491580

/-! ## A371374.P5045976742005038782

`A371375(n+1)+A024000(A371373(n+1))`
-/

namespace A371374.P5045976742005038782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371375 (n + 1) + A024000 (A371373 (n + 1)).toNat

end

end A371374.P5045976742005038782

/-! ## A371374.P16710531670628562253

`A371375(n+1)+1-A298212(A014192(3*n+2)+A004212(n))`
-/

namespace A371374.P16710531670628562253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371375 (n + 1) + 1 - A298212 (A014192 (3 * n + 2) + A004212 n).toNat

end

end A371374.P16710531670628562253

/-!
# A371375: Place n equally spaced points around the circumference of a circle and then, for each pair of points, draw two distinct circles, whose radii are the same as the first circle, such that both points lie on their circumferences. The sequence gives the total number of (curved) edges formed.

The programs for A371375, there is no canonical definition to state claims against.
-/

/-! ## A371375.P4448943531732448391

`A371373(n+1)+A371374(n+1)-1`
-/

namespace A371375.P4448943531732448391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371373 (n + 1) + A371374 (n + 1) - 1

end

end A371375.P4448943531732448391

/-! ## A371375.P5144878105443439040

`A371373(n+1)+A023443(A371374(n+1))`
-/

namespace A371375.P5144878105443439040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371373 (n + 1) + A023443 (A371374 (n + 1)).toNat

end

end A371375.P5144878105443439040

/-!
# A371379: G.f. A(x) satisfies A(x) = (1 + x*A(x)^(3/2) / (1-x))^4.

The programs for A371379, there is no canonical definition to state claims against.
-/

/-! ## A371379.P9449860620830713555

`A310988(A232659(n+1))+A248327(n²)`
-/

namespace A371379.P9449860620830713555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310988 (A232659 (n + 1)).toNat + A248327 (n ^ 2)

end

end A371379.P9449860620830713555

/-!
# A371380: Expansion of (1/x) * Series_Reversion( x * (1-3*x)^2 / (1-x) ).

The programs for A371380, the canonical program `A371380.P1242969298452127944` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371380 has offset 0).

The definition of A371380 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371380.P1242969298452127944

`1/(n+1)*∑{#}[n, 2^#*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371380

/-- `1/(n+1)*∑{#}[n, 2^#*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P1242969298452127944.Spec : Prop :=
  ∀ n, P1242969298452127944.a n = (A371380 n : ℚ)

end A371380

/-!
# A371381: Main diagonal of A219875.

The programs for A371381, the canonical program `A371381.P5949282707073329261` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371381 has offset 1).

The definition of A371381 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371381.P5949282707073329261

`(n+1)²+A019446(n+1)²`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371381

/-- `(n+1)²+A019446(n+1)²` -/
def P5949282707073329261.Spec : Prop :=
  ∀ n, P5949282707073329261.a n = A371381 (n + 1)

theorem P5949282707073329261.correct : P5949282707073329261.Spec := by
  intro n
  simp only [A371381, Nat.add_sub_cancel]

end A371381

/-! ## A371381.P1604668716685917668

`ceil((n+1)/ϕ)²+(n+1)²`
-/

namespace A371381.P1604668716685917668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio⌉ ^ 2 + ((n + 1) ^ 2 : ℤ)

end

end A371381.P1604668716685917668

namespace A371381

/-- `ceil((n+1)/ϕ)²+(n+1)²` -/
def P1604668716685917668.Spec : Prop :=
  ∀ n, P1604668716685917668.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P15856298346247812036

`A070216(A054066(1+n))`
-/

namespace A371381.P15856298346247812036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070216 (A054066 (1 + n)).toNat

end

end A371381.P15856298346247812036

namespace A371381

/-- `A070216(A054066(1+n))` -/
def P15856298346247812036.Spec : Prop :=
  ∀ n, P15856298346247812036.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P10896599881718842378

`A219875((n+1)²+n²)`
-/

namespace A371381.P10896599881718842378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219875 ((n + 1) ^ 2 + n ^ 2)

end

end A371381.P10896599881718842378

namespace A371381

/-- `A219875((n+1)²+n²)` -/
def P10896599881718842378.Spec : Prop :=
  ∀ n, P10896599881718842378.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P14831144781747063704

`A005206(A005206((n+1)²+ceil((n+1)*(1+sqrt(5))/2)²))`
-/

namespace A371381.P14831144781747063704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A005206 (((n + 1) ^ 2 : ℤ) + ⌈(n + 1 : ℝ) * (1 + Real.sqrt (5 : ℝ)) / 2⌉ ^ 2).toNat).toNat

end

end A371381.P14831144781747063704

namespace A371381

/-- `A005206(A005206((n+1)²+ceil((n+1)*(1+sqrt(5))/2)²))` -/
def P14831144781747063704.Spec : Prop :=
  ∀ n, P14831144781747063704.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P1547260552917074868

`A189663(A101867(n+1))`
-/

namespace A371381.P1547260552917074868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189663 (A101867 (n + 1)).toNat

end

end A371381.P1547260552917074868

namespace A371381

/-- `A189663(A101867(n+1))` -/
def P1547260552917074868.Spec : Prop :=
  ∀ n, P1547260552917074868.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P17607551590183837018

`A060144(A101867(n+1)+2)`
-/

namespace A371381.P17607551590183837018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060144 (A101867 (n + 1) + 2).toNat

end

end A371381.P17607551590183837018

namespace A371381

/-- `A060144(A101867(n+1)+2)` -/
def P17607551590183837018.Spec : Prop :=
  ∀ n, P17607551590183837018.a n = A371381 (n + 1)

end A371381

/-! ## A371381.P5693347400639731420

`A019446(A019446(A371382(n+1))+n+1)`
-/

namespace A371381.P5693347400639731420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019446 (A019446 (A371382 (n + 1)).toNat + (n + 1 : ℤ)).toNat

end

end A371381.P5693347400639731420

namespace A371381

/-- `A019446(A019446(A371382(n+1))+n+1)` -/
def P5693347400639731420.Spec : Prop :=
  ∀ n, P5693347400639731420.a n = A371381 (n + 1)

end A371381

/-!
# A371382: a(n) = n^2 + q*(q + 1), where q = floor(n*(1 + sqrt(5))/2) = A000201(n).

The programs for A371382, the canonical program `A371382.P2869972747339708103` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371382 has offset 1).

The definition of A371382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371382.P2869972747339708103

`floor(ϕ*(n+1))+floor(ϕ*(n+1))²+(n+1)²`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371382

/-- `floor(ϕ*(n+1))+floor(ϕ*(n+1))²+(n+1)²` -/
def P2869972747339708103.Spec : Prop :=
  ∀ n, P2869972747339708103.a n = A371382 (n + 1)

theorem P2869972747339708103.correct : P2869972747339708103.Spec := by
  intro n
  simp only [A371382, Nat.add_sub_cancel]

end A371382

/-! ## A371382.P8255587758965771876

`A186516(A400621(n+1))`
-/

namespace A371382.P8255587758965771876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186516 (A400621 (n + 1)).toNat

end

end A371382.P8255587758965771876

namespace A371382

/-- `A186516(A400621(n+1))` -/
def P8255587758965771876.Spec : Prop :=
  ∀ n, P8255587758965771876.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P1829005733539476937

`A295573((1+n)²+n²)`
-/

namespace A371382.P1829005733539476937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295573 ((1 + n) ^ 2 + n ^ 2)

end

end A371382.P1829005733539476937

namespace A371382

/-- `A295573((1+n)²+n²)` -/
def P1829005733539476937.Spec : Prop :=
  ∀ n, P1829005733539476937.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P16821427246797604439

`A066096(2*(n+1)*floor((n+1)*(1+sqrt(5))/2)-(n+1)²+n+1)`
-/

namespace A371382.P16821427246797604439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066096 ((2 * (n + 1) : ℤ) * ⌊(n + 1 : ℝ) * (1 + Real.sqrt (5 : ℝ)) / 2⌋ - ((n + 1) ^ 2 : ℤ) + (n + 1 : ℤ)).toNat

end

end A371382.P16821427246797604439

namespace A371382

/-- `A066096(2*(n+1)*floor((n+1)*(1+sqrt(5))/2)-(n+1)²+n+1)` -/
def P16821427246797604439.Spec : Prop :=
  ∀ n, P16821427246797604439.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P9915178585032192898

`A000201(2*A400621(n+1))`
-/

namespace A371382.P9915178585032192898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (2 * A400621 (n + 1)).toNat

end

end A371382.P9915178585032192898

namespace A371382

/-- `A000201(2*A400621(n+1))` -/
def P9915178585032192898.Spec : Prop :=
  ∀ n, P9915178585032192898.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P5887436520772964078

`A019444(2*A400621(n+1))`
-/

namespace A371382.P5887436520772964078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019444 (2 * A400621 (n + 1)).toNat

end

end A371382.P5887436520772964078

namespace A371382

/-- `A019444(2*A400621(n+1))` -/
def P5887436520772964078.Spec : Prop :=
  ∀ n, P5887436520772964078.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P14359527172498031398

`A007067(A371388(n+1)+n+1)`
-/

namespace A371382.P14359527172498031398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007067 (A371388 (n + 1) + (n + 1 : ℤ)).toNat

end

end A371382.P14359527172498031398

namespace A371382

/-- `A007067(A371388(n+1)+n+1)` -/
def P14359527172498031398.Spec : Prop :=
  ∀ n, P14359527172498031398.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P9778829081598040747

`A026355(A371388(n+1)+n+1)`
-/

namespace A371382.P9778829081598040747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026355 (A371388 (n + 1) + (n + 1 : ℤ)).toNat

end

end A371382.P9778829081598040747

namespace A371382

/-- `A026355(A371388(n+1)+n+1)` -/
def P9778829081598040747.Spec : Prop :=
  ∀ n, P9778829081598040747.a n = A371382 (n + 1)

end A371382

/-! ## A371382.P14608876790484442524

`A003623(A189663(A371388(n+1)+n+1))`
-/

namespace A371382.P14608876790484442524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (A189663 (A371388 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A371382.P14608876790484442524

namespace A371382

/-- `A003623(A189663(A371388(n+1)+n+1))` -/
def P14608876790484442524.Spec : Prop :=
  ∀ n, P14608876790484442524.a n = A371382 (n + 1)

end A371382

/-!
# A371383: a(n) is the numerator of the arithmetic mean of the digits of n.

The programs for A371383, there is no canonical definition to state claims against.
-/

/-! ## A371383.P9501191518502788820

`∑{digits}[A375968(n), #]`
-/

namespace A371383.P9501191518502788820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375968 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A371383.P9501191518502788820

/-! ## A371383.P11728934804430014282

`A007953(A375968(n))`
-/

namespace A371383.P11728934804430014282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A375968 n).toNat

end

end A371383.P11728934804430014282

/-! ## A371383.P8005713960969464558

`A007953(n)/A055642(n)*A371384(n)`
-/

namespace A371383.P8005713960969464558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007953 n : ℚ) / (A055642 n : ℚ) * (A371384 n : ℚ)

end

end A371383.P8005713960969464558

/-! ## A371383.P13808044991995298286

`∑{digits}[n, #]/(2-A228710(A118759(n)))`
-/

namespace A371383.P13808044991995298286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℚ) / (2 - A228710 (A118759 n).toNat : ℚ)

end

end A371383.P13808044991995298286

/-! ## A371383.P2768685434392230041

`A217928(A375968(n)%A388276(2*n+5))`
-/

namespace A371383.P2768685434392230041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217928 (Int.tmod (A375968 n) (A388276 (2 * n + 5))).toNat

end

end A371383.P2768685434392230041

/-! ## A371383.P17376693118525528355

`A033930(A375968(n))%A110029(n+1)`
-/

namespace A371383.P17376693118525528355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033930 (A375968 n).toNat) (A110029 (n + 1))

end

end A371383.P17376693118525528355

/-!
# A371384: a(n) is the denominator of the arithmetic mean of the digits of n.

The programs for A371384, there is no canonical definition to state claims against.
-/

/-! ## A371384.P12462467283840511870

`A055642(A375968(n))`
-/

namespace A371384.P12462467283840511870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A375968 n).toNat

end

end A371384.P12462467283840511870

/-! ## A371384.P6045095217041676871

`A160093(or(1, A375968(n)))`
-/

namespace A371384.P6045095217041676871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160093 (Int.lor 1 (A375968 n)).toNat

end

end A371384.P6045095217041676871

/-! ## A371384.P13371382402749244397

`∑{digits}[A375968(n), A015130(#)]`
-/

namespace A371384.P13371382402749244397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A015130 x).sum

end

end A371384.P13371382402749244397

/-! ## A371384.P9583275426242878713

`∑{digits}[A375968(n), A105586(#)]`
-/

namespace A371384.P9583275426242878713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A105586 x).sum

end

end A371384.P9583275426242878713

/-! ## A371384.P14572596299930432218

`A326568(A359802(n))`
-/

namespace A371384.P14572596299930432218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326568 (A359802 n).toNat

end

end A371384.P14572596299930432218

/-! ## A371384.P15781906662946835333

`gcd(A073053(n)%5, A212656(A118880(n)))`
-/

namespace A371384.P15781906662946835333
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.tmod (A073053 n) 5) (A212656 (A118880 n).toNat)

end

end A371384.P15781906662946835333

/-! ## A371384.P14633519284593613392

`gcd(A273005(n), A348674(n))`
-/

namespace A371384.P14633519284593613392
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A273005 n) (A348674 n)

end

end A371384.P14633519284593613392

/-! ## A371384.P2629039396912369150

`A001176(A065031(n)²)`
-/

namespace A371384.P2629039396912369150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001176 (A065031 n ^ 2).toNat

end

end A371384.P2629039396912369150

/-! ## A371384.P6070284381827314960

`A332202(A151949(n)+1)`
-/

namespace A371384.P6070284381827314960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332202 (A151949 n + 1).toNat

end

end A371384.P6070284381827314960

/-! ## A371384.P5599944772740922056

`A220122(lcm(4, A073053(n)))`
-/

namespace A371384.P5599944772740922056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (Int.lcm 4 (A073053 n))

end

end A371384.P5599944772740922056

/-! ## A371384.P11344209320436499859

`A000034(A040115(n)²²)`
-/

namespace A371384.P11344209320436499859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 ((A040115 n ^ 2) ^ 2).toNat

end

end A371384.P11344209320436499859

/-! ## A371384.P17023463632438949141

`val(A329362(A065031(n)+3), 4)+1`
-/

namespace A371384.P17023463632438949141
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A329362 (A065031 n + 3).toNat).toNat 4 + 1

end

end A371384.P17023463632438949141

/-!
# A371385: Expansion of (1/x) * Series_Reversion( x * (1-3*x)^3 / (1-x) ).

The programs for A371385, the canonical program `A371385.P16891582385057659464` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371385 has offset 0).

The definition of A371385 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371385.P16891582385057659464

`1/(n+1)*∑{#}[n, 2^#*C(3*n+#+2, #)*C(3*n+1, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371385

/-- `1/(n+1)*∑{#}[n, 2^#*C(3*n+#+2, #)*C(3*n+1, n-#)]` -/
def P16891582385057659464.Spec : Prop :=
  ∀ n, P16891582385057659464.a n = (A371385 n : ℚ)

end A371385

/-!
# A371386: Expansion of (1/x) * Series_Reversion( x * (1-4*x)^2 / (1-x) ).

The programs for A371386, the canonical program `A371386.P7211114953259132121` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371386 has offset 0).

The definition of A371386 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371386.P7211114953259132121

`1/(n+1)*∑{#}[n, 3^#*C(2*n+#+1, #)*C(2*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371386

/-- `1/(n+1)*∑{#}[n, 3^#*C(2*n+#+1, #)*C(2*n, n-#)]` -/
def P7211114953259132121.Spec : Prop :=
  ∀ n, P7211114953259132121.a n = (A371386 n : ℚ)

end A371386

/-!
# A371387: Expansion of (1/x) * Series_Reversion( x * (1-4*x)^3 / (1-x) ).

The programs for A371387, the canonical program `A371387.P10312315767415766474` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371387 has offset 0).

The definition of A371387 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371387.P10312315767415766474

`1/(n+1)*∑{#}[n, 3^#*C(3*n+#+2, #)*C(3*n+1, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371387

/-- `1/(n+1)*∑{#}[n, 3^#*C(3*n+#+2, #)*C(3*n+1, n-#)]` -/
def P10312315767415766474.Spec : Prop :=
  ∀ n, P10312315767415766474.a n = (A371387 n : ℚ)

end A371387

/-!
# A371388: a(n) = 2*n*floor(n*(1 + sqrt(5))/2) - n^2. Main diagonal of A340429.

The programs for A371388, the canonical program `A371388.P12283048043086054537` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371388 has offset 1).

The definition of A371388 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)*floor((n+1)*(1+sqrt(5))/2)-(n+1)²` (program `A371388.P12283048043086054537`, by `A371388.P12283048043086054537.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371388.P12283048043086054537

`2*(n+1)*floor((n+1)*(1+sqrt(5))/2)-(n+1)²`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371388

/-- `2*(n+1)*floor((n+1)*(1+sqrt(5))/2)-(n+1)²` -/
def P12283048043086054537.Spec : Prop :=
  ∀ n, P12283048043086054537.a n = A371388 (n + 1)

theorem P12283048043086054537.correct : P12283048043086054537.Spec := by
  intro n
  simp only [A371388, Nat.add_sub_cancel]

end A371388

/-! ## A371388.P9335539487839904590

`(1+n)*A050140(n+1)`
-/

namespace A371388.P9335539487839904590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A050140 (n + 1)

end

end A371388.P9335539487839904590

namespace A371388

/-- `(1+n)*A050140(n+1)` -/
def P9335539487839904590.Spec : Prop :=
  ∀ n, P9335539487839904590.a n = A371388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9335539487839904590.correct : P9335539487839904590.Spec := by
  intro n
  simp only [A371388, Nat.add_sub_cancel, A371388.P9335539487839904590.a, A371388.P12283048043086054537.a, A050140, A050140.P425220450931223841.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A371388

/-! ## A371388.P2321869611518588435

`(n+1)*(A284625(n+1)-2)`
-/

namespace A371388.P2321869611518588435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A284625 (n + 1) - 2)

end

end A371388.P2321869611518588435

namespace A371388

/-- `(n+1)*(A284625(n+1)-2)` -/
def P2321869611518588435.Spec : Prop :=
  ∀ n, P2321869611518588435.a n = A371388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2321869611518588435.correct : P2321869611518588435.Spec := by
  intro n
  simp only [A371388, Nat.add_sub_cancel, A371388.P2321869611518588435.a, A371388.P12283048043086054537.a, A284625, A284625.P40886296300427175.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A371388

/-! ## A371388.P1211277397652015998

`(n+1)*(A075317(n+1)-n)`
-/

namespace A371388.P1211277397652015998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A075317 (n + 1) - (n : ℤ))

end

end A371388.P1211277397652015998

namespace A371388

/-- `(n+1)*(A075317(n+1)-n)` -/
def P1211277397652015998.Spec : Prop :=
  ∀ n, P1211277397652015998.a n = A371388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1211277397652015998.correct : P1211277397652015998.Spec := by
  intro n
  simp only [A371388, Nat.add_sub_cancel, A371388.P1211277397652015998.a, A371388.P12283048043086054537.a, A075317, A075317.P11695724334803457321.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A371388

/-! ## A371388.P9940540732105632100

`(n+1)*(A283233(n+1)-(n+1))`
-/

namespace A371388.P9940540732105632100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A283233 (n + 1) - (n + 1 : ℤ))

end

end A371388.P9940540732105632100

namespace A371388

/-- `(n+1)*(A283233(n+1)-(n+1))` -/
def P9940540732105632100.Spec : Prop :=
  ∀ n, P9940540732105632100.a n = A371388 (n + 1)

end A371388

/-! ## A371388.P1951037657215260317

`(n+1)*A249115(A000201(n+1))`
-/

namespace A371388.P1951037657215260317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A249115 (A000201 (n + 1)).toNat

end

end A371388.P1951037657215260317

namespace A371388

/-- `(n+1)*A249115(A000201(n+1))` -/
def P1951037657215260317.Spec : Prop :=
  ∀ n, P1951037657215260317.a n = A371388 (n + 1)

end A371388

/-! ## A371388.P12283055605441196078

`A340429((n+1)²+n²)`
-/

namespace A371388.P12283055605441196078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340429 ((n + 1) ^ 2 + n ^ 2)

end

end A371388.P12283055605441196078

namespace A371388

/-- `A340429((n+1)²+n²)` -/
def P12283055605441196078.Spec : Prop :=
  ∀ n, P12283055605441196078.a n = A371388 (n + 1)

end A371388

/-! ## A371388.P14412241048568611519

`A060143(A101863(n+1))`
-/

namespace A371388.P14412241048568611519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A101863 (n + 1)).toNat

end

end A371388.P14412241048568611519

namespace A371388

/-- `A060143(A101863(n+1))` -/
def P14412241048568611519.Spec : Prop :=
  ∀ n, P14412241048568611519.a n = A371388 (n + 1)

end A371388

/-! ## A371388.P3688203402001304526

`A019446(A101863(n+1)-1)`
-/

namespace A371388.P3688203402001304526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019446 (A101863 (n + 1) - 1).toNat

end

end A371388.P3688203402001304526

namespace A371388

/-- `A019446(A101863(n+1)-1)` -/
def P3688203402001304526.Spec : Prop :=
  ∀ n, P3688203402001304526.a n = A371388 (n + 1)

end A371388

/-!
# A371389: Expansion of e.g.f. Product_{k>=1} (1 + x^k/k)^2.

The programs for A371389, there is no canonical definition to state claims against.
-/

/-! ## A371389.P13655340481780021776

`∑{#}[n, C(n, #)*A007838(#)*A007838(n-#)]`
-/

namespace A371389.P13655340481780021776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A007838 k * A007838 (n - k)

end

end A371389.P13655340481780021776

/-! ## A371389.P2313735712425437925

`A379381(A220097(n)+lcm(16, n)/16)`
-/

namespace A371389.P2313735712425437925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379381 (SequenceMachineLib.roundAway ((A220097 n : ℚ) + (Nat.lcm 16 n : ℚ) / 16)).toNat

end

end A371389.P2313735712425437925

/-!
# A371391: Expansion of (1/x) * Series_Reversion( x * (1-x) / (1+2*x)^2 ).

The programs for A371391, the canonical program `A371391.P5616658676433431596` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371391 has offset 0).

The definition of A371391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371391.P5616658676433431596

`1/(n+1)*∑{#}[n, 2^#*C(2*(n+1), #)*C(2*n-#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371391

/-- `1/(n+1)*∑{#}[n, 2^#*C(2*(n+1), #)*C(2*n-#, n)]` -/
def P5616658676433431596.Spec : Prop :=
  ∀ n, P5616658676433431596.a n = (A371391 n : ℚ)

end A371391

/-! ## A371391.P10590017660848255983

`A110520(n+1)/2`
-/

namespace A371391.P10590017660848255983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110520 (n + 1) : ℚ) / 2

end

end A371391.P10590017660848255983

namespace A371391

/-- `A110520(n+1)/2` -/
def P10590017660848255983.Spec : Prop :=
  ∀ n, P10590017660848255983.a n = (A371391 n : ℚ)

end A371391

/-!
# A371392: Expansion of (1/x) * Series_Reversion( x * (1-x) / (1+2*x)^3 ).

The programs for A371392, the canonical program `A371392.P10617753203493513500` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371392 has offset 0).

The definition of A371392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371392.P10617753203493513500

`1/(n+1)*∑{#}[n, 2^#*C(3*(n+1), #)*C(2*n-#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371392

/-- `1/(n+1)*∑{#}[n, 2^#*C(3*(n+1), #)*C(2*n-#, n)]` -/
def P10617753203493513500.Spec : Prop :=
  ∀ n, P10617753203493513500.a n = (A371392 n : ℚ)

end A371392

/-!
# A371393: Expansion of (1/x) * Series_Reversion( x * (1-x) / (1+3*x)^2 ).

The programs for A371393, the canonical program `A371393.P15172299976097517135` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371393 has offset 0).

The definition of A371393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371393.P15172299976097517135

`1/(n+1)*∑{#}[n, 3^#*C(2*(n+1), #)*C(2*n-#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371393

/-- `1/(n+1)*∑{#}[n, 3^#*C(2*(n+1), #)*C(2*n-#, n)]` -/
def P15172299976097517135.Spec : Prop :=
  ∀ n, P15172299976097517135.a n = (A371393 n : ℚ)

end A371393

/-! ## A371393.P329292163430224857

`A132863(1+n)/3`
-/

namespace A371393.P329292163430224857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132863 (1 + n) : ℚ) / 3

end

end A371393.P329292163430224857

namespace A371393

/-- `A132863(1+n)/3` -/
def P329292163430224857.Spec : Prop :=
  ∀ n, P329292163430224857.a n = (A371393 n : ℚ)

end A371393

/-!
# A371394: Expansion of (1/x) * Series_Reversion( x * (1-x) / (1+3*x)^3 ).

The programs for A371394, the canonical program `A371394.P6031026146106191200` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371394 has offset 0).

The definition of A371394 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371394.P6031026146106191200

`1/(n+1)*∑{#}[n, 3^#*C(3*(n+1), #)*C(2*n-#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371394

/-- `1/(n+1)*∑{#}[n, 3^#*C(3*(n+1), #)*C(2*n-#, n)]` -/
def P6031026146106191200.Spec : Prop :=
  ∀ n, P6031026146106191200.a n = (A371394 n : ℚ)

end A371394

/-!
# A371395: Triangle read by rows: T(n, k) = binomial(n + k, k) * binomial(2*n - k, n - k) / (n + 1).

The programs for A371395, the canonical program `A371395.P10557087988676634117` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371395 has offset 0).

The definition of A371395 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371395.P10557087988676634117

`C(row(n)+col(n), col(n))*C(2*row(n)-col(n), row(n)-col(n))/(row(n)+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371395

/-- `C(row(n)+col(n), col(n))*C(2*row(n)-col(n), row(n)-col(n))/(row(n)+1)` -/
def P10557087988676634117.Spec : Prop :=
  ∀ n, P10557087988676634117.a n = (A371395 n : ℚ)

end A371395

/-! ## A371395.P1553622837106002408

`A371400(n)/(row(n)+1)`
-/

namespace A371395.P1553622837106002408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371400 n : ℚ) / (SequenceMachineLib.triRow n + 1 : ℚ)

end

end A371395.P1553622837106002408

namespace A371395

/-- `A371400(n)/(row(n)+1)` -/
def P1553622837106002408.Spec : Prop :=
  ∀ n, P1553622837106002408.a n = (A371395 n : ℚ)

end A371395

/-! ## A371395.P11332846233236469200

`A371400(n)/∑[A010054(n)]`
-/

namespace A371395.P11332846233236469200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371400 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A371395.P11332846233236469200

namespace A371395

/-- `A371400(n)/∑[A010054(n)]` -/
def P11332846233236469200.Spec : Prop :=
  ∀ n, P11332846233236469200.a n = (A371395 n : ℚ)

end A371395

/-! ## A371395.P16222000073587100502

`A371400(n)/A002024(n+1)`
-/

namespace A371395.P16222000073587100502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371400 n : ℚ) / (A002024 (n + 1) : ℚ)

end

end A371395.P16222000073587100502

namespace A371395

/-- `A371400(n)/A002024(n+1)` -/
def P16222000073587100502.Spec : Prop :=
  ∀ n, P16222000073587100502.a n = (A371395 n : ℚ)

end A371395

/-! ## A371395.P1775931901959156928

`A371400(n)/(A003056(n)+1)`
-/

namespace A371395.P1775931901959156928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371400 n : ℚ) / (A003056 n + 1 : ℚ)

end

end A371395.P1775931901959156928

namespace A371395

/-- `A371400(n)/(A003056(n)+1)` -/
def P1775931901959156928.Spec : Prop :=
  ∀ n, P1775931901959156928.a n = (A371395 n : ℚ)

end A371395

/-!
# A371396: Maximum number of vertices of a chordal ring graph with diameter n.

The programs for A371396, there is no canonical definition to state claims against.
-/

/-! ## A371396.P14108701658010713458

`A361871(A309805(n+2))`
-/

namespace A371396.P14108701658010713458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361871 (A309805 (n + 2)).toNat

end

end A371396.P14108701658010713458

/-! ## A371396.P1040559969960387448

`Δ[(2%A001019(n)+n)*A000982(n+1)]`
-/

namespace A371396.P1040559969960387448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod 2 (A001019 n) + (n : ℤ)) * A000982 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371396.P1040559969960387448

/-! ## A371396.P12227843961075265189

`A163300(A135370(n+2))-A163300(n+1)`
-/

namespace A371396.P12227843961075265189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (A135370 (n + 2)).toNat - A163300 (n + 1)

end

end A371396.P12227843961075265189

/-!
# A371397: Number of chiral pairs of polyominoes with n cubical cells of the regular tiling with Schläfli symbol {4,3,4}.

The programs for A371397, there is no canonical definition to state claims against.
-/

/-! ## A371397.P7921500531410666904

`A000162(n+1)-A038119(n+1)`
-/

namespace A371397.P7921500531410666904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000162 (n + 1) - A038119 (n + 1)

end

end A371397.P7921500531410666904

/-! ## A371397.P17277120523478919614

`A038119(n+1)-A007743(n+1)`
-/

namespace A371397.P17277120523478919614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038119 (n + 1) - A007743 (n + 1)

end

end A371397.P17277120523478919614

/-! ## A371397.P2481009198232779319

`(A000162(n+1)-A007743(n+1))/2`
-/

namespace A371397.P2481009198232779319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000162 (n + 1) - A007743 (n + 1) : ℚ) / 2

end

end A371397.P2481009198232779319

/-! ## A371397.P17975782100546706370

`A000162(A000027(n+1))%A038119(n+1)`
-/

namespace A371397.P17975782100546706370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000162 (A000027 (n + 1)).toNat) (A038119 (n + 1))

end

end A371397.P17975782100546706370

/-! ## A371397.P807130810383507929

`A000162(n+1)%A038119(A369260(n+1))`
-/

namespace A371397.P807130810383507929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000162 (n + 1)) (A038119 (A369260 (n + 1)).toNat)

end

end A371397.P807130810383507929

/-!
# A371398: Expansion of (1/x) * Series_Reversion( x / ( (1+x) * (1+2*x)^3 ) ).

The programs for A371398, the canonical program `A371398.P2686062265524397114` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371398 has offset 0).

The definition of A371398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371398.P2686062265524397114

`1/(n+1)*∑{#}[n, 2^#*C(3*(n+1), #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371398

/-- `1/(n+1)*∑{#}[n, 2^#*C(3*(n+1), #)*C(n+1, n-#)]` -/
def P2686062265524397114.Spec : Prop :=
  ∀ n, P2686062265524397114.a n = (A371398 n : ℚ)

end A371398

/-! ## A371398.P5913897180125675333

`A243675(1+n)`
-/

namespace A371398.P5913897180125675333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243675 (1 + n)

end

end A371398.P5913897180125675333

namespace A371398

/-- `A243675(1+n)` -/
def P5913897180125675333.Spec : Prop :=
  ∀ n, P5913897180125675333.a n = A371398 n

end A371398

/-! ## A371398.P8574573814336932203

`record[A243675(col(n))]`
-/

namespace A371398.P8574573814336932203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243675 (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371398.P8574573814336932203

namespace A371398

/-- `record[A243675(col(n))]` -/
def P8574573814336932203.Spec : Prop :=
  ∀ n, P8574573814336932203.a n = A371398 n

end A371398

/-! ## A371398.P1743709618318928062

`A144097(1+n)/2`
-/

namespace A371398.P1743709618318928062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144097 (1 + n) : ℚ) / 2

end

end A371398.P1743709618318928062

namespace A371398

/-- `A144097(1+n)/2` -/
def P1743709618318928062.Spec : Prop :=
  ∀ n, P1743709618318928062.a n = (A371398 n : ℚ)

end A371398

/-! ## A371398.P12293940162115012601

`Δ[∑[A144097(n)]/2]`
-/

namespace A371398.P12293940162115012601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144097 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371398.P12293940162115012601

namespace A371398

/-- `Δ[∑[A144097(n)]/2]` -/
def P12293940162115012601.Spec : Prop :=
  ∀ n, P12293940162115012601.a n = (A371398 n : ℚ)

end A371398

/-! ## A371398.P18130787006830850909

`record[A187920(n+2)/2]`
-/

namespace A371398.P18130787006830850909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187920 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371398.P18130787006830850909

namespace A371398

/-- `record[A187920(n+2)/2]` -/
def P18130787006830850909.Spec : Prop :=
  ∀ n, P18130787006830850909.a n = (A371398 n : ℚ)

end A371398

/-! ## A371398.P15818527355992595703

`record[A243675(A142150(n))]`
-/

namespace A371398.P15818527355992595703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243675 (A142150 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371398.P15818527355992595703

namespace A371398

/-- `record[A243675(A142150(n))]` -/
def P15818527355992595703.Spec : Prop :=
  ∀ n, P15818527355992595703.a n = A371398 n

end A371398

/-! ## A371398.P15629374681950209793

`record[A243675(A249783(n))]`
-/

namespace A371398.P15629374681950209793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243675 (A249783 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371398.P15629374681950209793

namespace A371398

/-- `record[A243675(A249783(n))]` -/
def P15629374681950209793.Spec : Prop :=
  ∀ n, P15629374681950209793.a n = A371398 n

end A371398

/-!
# A371399: a(n) = 2^n * Sum_{k=0..n} binomial(k + n, k) * binomial(2*n - k, n) * (-1/2)^k.

The programs for A371399, the canonical program `A371399.P17890300032542746941` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371399 has offset 0).

The definition of A371399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371399.P17890300032542746941

`2^n*∑{#}[n, C(#+n, #)*C(2*n-#, n)*(-1/2)^#]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371399

/-- `2^n*∑{#}[n, C(#+n, #)*C(2*n-#, n)*(-1/2)^#]` -/
def P17890300032542746941.Spec : Prop :=
  ∀ n, P17890300032542746941.a n = (A371399 n : ℚ)

end A371399

/-! ## A371399.P12314708783594089879

`A073370(∑[4*n])`
-/

namespace A371399.P12314708783594089879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073370 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A371399.P12314708783594089879

namespace A371399

/-- `A073370(∑[4*n])` -/
def P12314708783594089879.Spec : Prop :=
  ∀ n, P12314708783594089879.a n = A371399 n

end A371399

/-! ## A371399.P586032247673957058

`A250886(1+n)*(n+1)`
-/

namespace A371399.P586032247673957058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250886 (1 + n) * (n + 1 : ℤ)

end

end A371399.P586032247673957058

namespace A371399

/-- `A250886(1+n)*(n+1)` -/
def P586032247673957058.Spec : Prop :=
  ∀ n, P586032247673957058.a n = A371399 n

end A371399

/-! ## A371399.P1337009921365361966

`A112883(A062728(n))`
-/

namespace A371399.P1337009921365361966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112883 (A062728 n).toNat

end

end A371399.P1337009921365361966

namespace A371399

/-- `A112883(A062728(n))` -/
def P1337009921365361966.Spec : Prop :=
  ∀ n, P1337009921365361966.a n = A371399 n

end A371399

