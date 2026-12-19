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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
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
# A290900: p-INVERT of the positive integers, where p(S) = 1 - S^2 - S^3.

The programs for A290900, the canonical program `A290900.P10971373249803102183` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290900 has offset 0).

The definition of A290900 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290900.P10971373249803102183

`ogf((x-x^2+x^3)/(1-6x+14x^2-19x^3+14x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290900

/-- `ogf((x-x^2+x^3)/(1-6x+14x^2-19x^3+14x^4-6x^5+x^6))` -/
def P10971373249803102183.Spec : Prop :=
  ∀ n, P10971373249803102183.a n = A290900 n

theorem P10971373249803102183.correct : P10971373249803102183.Spec := by
  intro n
  simp only [A290900]

end A290900

/-! ## A290900.P10879813402741772041

`∑{#}[n, C(n, #)*A291398(#)]`
-/

namespace A290900.P10879813402741772041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291398 k

end

end A290900.P10879813402741772041

namespace A290900

/-- `∑{#}[n, C(n, #)*A291398(#)]` -/
def P10879813402741772041.Spec : Prop :=
  ∀ n, P10879813402741772041.a n = A290900 n

end A290900

/-! ## A290900.P2556464128038129759

`A137500(n+1)-A025428(A309210(n+1))`
-/

namespace A290900.P2556464128038129759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137500 (n + 1) - A025428 (A309210 (n + 1)).toNat

end

end A290900.P2556464128038129759

namespace A290900

/-- `A137500(n+1)-A025428(A309210(n+1))` -/
def P2556464128038129759.Spec : Prop :=
  ∀ n, P2556464128038129759.a n = A290900 n

end A290900

/-! ## A290900.P5706592638049644968

`A137500(n+1)-A340607(A137508(3*n+4))`
-/

namespace A290900.P5706592638049644968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137500 (n + 1) - A340607 (A137508 (3 * n + 4)).toNat

end

end A290900.P5706592638049644968

namespace A290900

/-- `A137500(n+1)-A340607(A137508(3*n+4))` -/
def P5706592638049644968.Spec : Prop :=
  ∀ n, P5706592638049644968.a n = A290900 n

end A290900

/-!
# A290901: p-INVERT of the positive integers, where p(S) = 1 - S^3 - S^4.

The programs for A290901, the canonical program `A290901.P5816272018869739857` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290901 has offset 0).

The definition of A290901 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290901.P5816272018869739857

`ogf((x^2-x^3+x^4)/(1-8x+28x^2-57x^3+71x^4-57x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290901

/-- `ogf((x^2-x^3+x^4)/(1-8x+28x^2-57x^3+71x^4-57x^5+28x^6-8x^7+x^8))` -/
def P5816272018869739857.Spec : Prop :=
  ∀ n, P5816272018869739857.a n = A290901 n

theorem P5816272018869739857.correct : P5816272018869739857.Spec := by
  intro n
  simp only [A290901]

end A290901

/-! ## A290901.P18422703773361598983

`∑{#}[n, C(n, #)*A291402(#)]`
-/

namespace A290901.P18422703773361598983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291402 k

end

end A290901.P18422703773361598983

namespace A290901

/-- `∑{#}[n, C(n, #)*A291402(#)]` -/
def P18422703773361598983.Spec : Prop :=
  ∀ n, P18422703773361598983.a n = A290901 n

end A290901

/-! ## A290901.P13299117379616851145

`round(log2((2^n-n)!))`
-/

namespace A290901.P13299117379616851145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (Nat.factorial ((2 ^ n : ℤ) - (n : ℤ)).toNat : ℝ))

end

end A290901.P13299117379616851145

namespace A290901

/-- `round(log2((2^n-n)!))` -/
def P13299117379616851145.Spec : Prop :=
  ∀ n, P13299117379616851145.a n = A290901 n

end A290901

/-!
# A290902: p-INVERT of the positive integers, where p(S) = 1 - 3*S.

The programs for A290902, the canonical program `A290902.P14111088191317817625` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290902 has offset 0).

The definition of A290902 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290902.P10889135352921354260

`ogf(3/(1-5x+x^2))`
-/

namespace A290902.P10889135352921354260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3] [1, -5, 1] n

end

end A290902.P10889135352921354260

namespace A290902

/-- `ogf(3/(1-5x+x^2))` -/
def P10889135352921354260.Spec : Prop :=
  ∀ n, P10889135352921354260.a n = A290902 n

/-- Found by the tactic `generating_function`. -/
theorem P10889135352921354260.correct : P10889135352921354260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290902, Nat.add_sub_cancel, A290902.P10889135352921354260.a, A290902.P14111088191317817625.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290902

/-! ## A290902.P14111088191317817625

`5*a(n-1)-a(n-2)` with `a(0)=3, a(1)=15`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290902

/-- `5*a(n-1)-a(n-2)` -/
def P14111088191317817625.Spec : Prop :=
  ∀ n, P14111088191317817625.a n = A290902 n

theorem P14111088191317817625.correct : P14111088191317817625.Spec := by
  intro n
  simp only [A290902]

end A290902

/-! ## A290902.P17711342482410074496

`3*A004254(n+1)`
-/

namespace A290902.P17711342482410074496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A004254 (n + 1)

end

end A290902.P17711342482410074496

namespace A290902

/-- `3*A004254(n+1)` -/
def P17711342482410074496.Spec : Prop :=
  ∀ n, P17711342482410074496.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17711342482410074496.correct : P17711342482410074496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P17711342482410074496.a, A290902.P14111088191317817625.a] [A004254, A004254.P3368397127393006179.a]

end A290902

/-! ## A290902.P15503466475005027446

`record[5*T(n-1,k)-T(n-2,k)]` with `a(0)=3`
-/

namespace A290902.P15503466475005027446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290902.P15503466475005027446

namespace A290902

/-- `record[5*T(n-1,k)-T(n-2,k)]` -/
def P15503466475005027446.Spec : Prop :=
  ∀ n, P15503466475005027446.a n = A290902 n

end A290902

/-! ## A290902.P9918424977988194425

`Δ[lcm(5, a(n-1))-a(n-2)]` with `a(0)=1, a(1)=4`
-/

namespace A290902.P9918424977988194425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  (Int.lcm 5 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P9918424977988194425

namespace A290902

/-- `Δ[lcm(5, a(n-1))-a(n-2)]` -/
def P9918424977988194425.Spec : Prop :=
  ∀ n, P9918424977988194425.a n = A290902 n

end A290902

/-! ## A290902.P12458043631579394990

`Δ[A004253(n+1)]`
-/

namespace A290902.P12458043631579394990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P12458043631579394990

namespace A290902

/-- `Δ[A004253(n+1)]` -/
def P12458043631579394990.Spec : Prop :=
  ∀ n, P12458043631579394990.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12458043631579394990.correct : P12458043631579394990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P12458043631579394990.f1, A290902.P12458043631579394990.a, A290902.P14111088191317817625.a] [A004253, A004253.P4041301978586479119.a]

end A290902

/-! ## A290902.P12816775446391134253

`Δ[A136210(Δ[n²])]`
-/

namespace A290902.P12816775446391134253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136210 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P12816775446391134253

namespace A290902

/-- `Δ[A136210(Δ[n²])]` -/
def P12816775446391134253.Spec : Prop :=
  ∀ n, P12816775446391134253.a n = A290902 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12816775446391134253.correct : P12816775446391134253.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A290902] [A290902.P12816775446391134253.f2, A290902.P12816775446391134253.f1, A290902.P12816775446391134253.a, A290902.P14111088191317817625.a] [A136210, A136210.P3628735121719116591.a]

end A290902

/-! ## A290902.P8016278382838444130

`A136210(2*(n+1))`
-/

namespace A290902.P8016278382838444130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136210 (2 * (n + 1))

end

end A290902.P8016278382838444130

namespace A290902

/-- `A136210(2*(n+1))` -/
def P8016278382838444130.Spec : Prop :=
  ∀ n, P8016278382838444130.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8016278382838444130.correct : P8016278382838444130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P8016278382838444130.a, A290902.P14111088191317817625.a] [A136210, A136210.P3628735121719116591.a]

end A290902

/-! ## A290902.P15669053339983484740

`Δ[abs(A101463(2*n))]`
-/

namespace A290902.P15669053339983484740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A101463 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P15669053339983484740

namespace A290902

/-- `Δ[abs(A101463(2*n))]` -/
def P15669053339983484740.Spec : Prop :=
  ∀ n, P15669053339983484740.a n = A290902 n

end A290902

/-! ## A290902.P9710707915000473275

`3*A136211(Δ[n²])`
-/

namespace A290902.P9710707915000473275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A136211 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A290902.P9710707915000473275

namespace A290902

/-- `3*A136211(Δ[n²])` -/
def P9710707915000473275.Spec : Prop :=
  ∀ n, P9710707915000473275.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9710707915000473275.correct : P9710707915000473275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P9710707915000473275.f1, A290902.P9710707915000473275.a, A290902.P14111088191317817625.a] [A136211, A136211.P9325075474336261787.a]

end A290902

/-! ## A290902.P10289561657816370141

`∑[3*Δ[A004254(n)]]`
-/

namespace A290902.P10289561657816370141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290902.P10289561657816370141

namespace A290902

/-- `∑[3*Δ[A004254(n)]]` -/
def P10289561657816370141.Spec : Prop :=
  ∀ n, P10289561657816370141.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10289561657816370141.correct : P10289561657816370141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P10289561657816370141.f2, A290902.P10289561657816370141.f1, A290902.P10289561657816370141.a, A290902.P14111088191317817625.a] [A004254, A004254.P3368397127393006179.a]

end A290902

/-! ## A290902.P6815876872561529926

`Δ[A217787(3*(n+1))]`
-/

namespace A290902.P6815876872561529926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217787 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P6815876872561529926

namespace A290902

/-- `Δ[A217787(3*(n+1))]` -/
def P6815876872561529926.Spec : Prop :=
  ∀ n, P6815876872561529926.a n = A290902 n

end A290902

/-! ## A290902.P8598148880801455635

`∑{#}[n+1, C(n+1, #)*A106435(#)]`
-/

namespace A290902.P8598148880801455635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A106435 k

end

end A290902.P8598148880801455635

namespace A290902

/-- `∑{#}[n+1, C(n+1, #)*A106435(#)]` -/
def P8598148880801455635.Spec : Prop :=
  ∀ n, P8598148880801455635.a n = A290902 n

end A290902

/-! ## A290902.P8149811404340371853

`Δ[A136211(A028310(2*n))]`
-/

namespace A290902.P8149811404340371853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136211 (A028310 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P8149811404340371853

namespace A290902

/-- `Δ[A136211(A028310(2*n))]` -/
def P8149811404340371853.Spec : Prop :=
  ∀ n, P8149811404340371853.a n = A290902 n

end A290902

/-! ## A290902.P6659924325860896191

`Δ[A136211(A028310(n)+n)]`
-/

namespace A290902.P6659924325860896191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136211 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290902.P6659924325860896191

namespace A290902

/-- `Δ[A136211(A028310(n)+n)]` -/
def P6659924325860896191.Spec : Prop :=
  ∀ n, P6659924325860896191.a n = A290902 n

end A290902

/-! ## A290902.P10094196963706417872

`A004254(n)+A002320(n+1)`
-/

namespace A290902.P10094196963706417872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n + A002320 (n + 1)

end

end A290902.P10094196963706417872

namespace A290902

/-- `A004254(n)+A002320(n+1)` -/
def P10094196963706417872.Spec : Prop :=
  ∀ n, P10094196963706417872.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10094196963706417872.correct : P10094196963706417872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P10094196963706417872.a, A290902.P14111088191317817625.a] [A002320, A002320.P8791001297357457200.a, A004254, A004254.P3368397127393006179.a]

end A290902

/-! ## A290902.P2482613330637069954

`A002320(n)+2*A030221(n)`
-/

namespace A290902.P2482613330637069954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 n + 2 * A030221 n

end

end A290902.P2482613330637069954

namespace A290902

/-- `A002320(n)+2*A030221(n)` -/
def P2482613330637069954.Spec : Prop :=
  ∀ n, P2482613330637069954.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2482613330637069954.correct : P2482613330637069954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P2482613330637069954.a, A290902.P14111088191317817625.a] [A002320, A002320.P8791001297357457200.a, A030221, A030221.P14145465776034217075.a]

end A290902

/-! ## A290902.P151136922187076590

`∑[A002320(n)+A002310(n+1)]`
-/

namespace A290902.P151136922187076590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 n + A002310 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290902.P151136922187076590

namespace A290902

/-- `∑[A002320(n)+A002310(n+1)]` -/
def P151136922187076590.Spec : Prop :=
  ∀ n, P151136922187076590.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P151136922187076590.correct : P151136922187076590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P151136922187076590.f1, A290902.P151136922187076590.a, A290902.P14111088191317817625.a] [A002310, A002310.P4789822154461070856.a, A002320, A002320.P8791001297357457200.a]

end A290902

/-! ## A290902.P18083916661708697308

`3*(A089817(n)-∑[A004254(n)])`
-/

namespace A290902.P18083916661708697308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A089817 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A290902.P18083916661708697308

namespace A290902

/-- `3*(A089817(n)-∑[A004254(n)])` -/
def P18083916661708697308.Spec : Prop :=
  ∀ n, P18083916661708697308.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18083916661708697308.correct : P18083916661708697308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P18083916661708697308.f1, A290902.P18083916661708697308.a, A290902.P14111088191317817625.a] [A004254, A004254.P3368397127393006179.a, A089817, A089817.P11210339008094989033.a]

end A290902

/-! ## A290902.P1704232282214567557

`A004253(n+2)-A004253(n+1)`
-/

namespace A290902.P1704232282214567557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 2) - A004253 (n + 1)

end

end A290902.P1704232282214567557

namespace A290902

/-- `A004253(n+2)-A004253(n+1)` -/
def P1704232282214567557.Spec : Prop :=
  ∀ n, P1704232282214567557.a n = A290902 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1704232282214567557.correct : P1704232282214567557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290902] [A290902.P1704232282214567557.a, A290902.P14111088191317817625.a] [A004253, A004253.P4041301978586479119.a]

end A290902

/-!
# A290903: p-INVERT of the positive integers, where p(S) = 1 - 5*S.

The programs for A290903, the canonical program `A290903.P18329983601092570467` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290903 has offset 0).

The definition of A290903 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290903.P16495042773334197700

`ogf(5/(1-7x+x^2))`
-/

namespace A290903.P16495042773334197700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5] [1, -7, 1] n

end

end A290903.P16495042773334197700

namespace A290903

/-- `ogf(5/(1-7x+x^2))` -/
def P16495042773334197700.Spec : Prop :=
  ∀ n, P16495042773334197700.a n = A290903 n

/-- Found by the tactic `generating_function`. -/
theorem P16495042773334197700.correct : P16495042773334197700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290903, Nat.add_sub_cancel, A290903.P16495042773334197700.a, A290903.P18329983601092570467.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290903

/-! ## A290903.P18329983601092570467

`7*a(n-1)-a(n-2)` with `a(0)=5, a(1)=35`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290903

/-- `7*a(n-1)-a(n-2)` -/
def P18329983601092570467.Spec : Prop :=
  ∀ n, P18329983601092570467.a n = A290903 n

theorem P18329983601092570467.correct : P18329983601092570467.Spec := by
  intro n
  simp only [A290903]

end A290903

/-! ## A290903.P14422883952695239342

`5*A004187(n+1)`
-/

namespace A290903.P14422883952695239342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A004187 (n + 1)

end

end A290903.P14422883952695239342

namespace A290903

/-- `5*A004187(n+1)` -/
def P14422883952695239342.Spec : Prop :=
  ∀ n, P14422883952695239342.a n = A290903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14422883952695239342.correct : P14422883952695239342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P14422883952695239342.a, A290903.P18329983601092570467.a] [A004187, A004187.P8580463108432200656.a]

end A290903

/-! ## A290903.P16220975595756349084

`ceil(ϕ^4*a(n-1))` with `a(0)=5`
-/

namespace A290903.P16220975595756349084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌈Real.goldenRatio ^ 4 * (a (n - 1) : ℝ)⌉

end

end A290903.P16220975595756349084

namespace A290903

/-- `ceil(ϕ^4*a(n-1))` -/
def P16220975595756349084.Spec : Prop :=
  ∀ n, P16220975595756349084.a n = A290903 n

end A290903

/-! ## A290903.P16265267535149672672

`ceil(a(n-1)/(2-ϕ)²)` with `a(0)=5`
-/

namespace A290903.P16265267535149672672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌈(a (n - 1) : ℝ) / (2 - Real.goldenRatio) ^ 2⌉

end

end A290903.P16265267535149672672

namespace A290903

/-- `ceil(a(n-1)/(2-ϕ)²)` -/
def P16265267535149672672.Spec : Prop :=
  ∀ n, P16265267535149672672.a n = A290903 n

end A290903

/-! ## A290903.P17421252707335524218

`Δ[floor(ϕ²²*a(n-1))]` with `a(0)=1`
-/

namespace A290903.P17421252707335524218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(Real.goldenRatio ^ 2) ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290903.P17421252707335524218

namespace A290903

/-- `Δ[floor(ϕ²²*a(n-1))]` -/
def P17421252707335524218.Spec : Prop :=
  ∀ n, P17421252707335524218.a n = A290903 n

end A290903

/-! ## A290903.P15490628486110297759

`Δ[floor((ϕ^(2*n+1))²/3)]`
-/

namespace A290903.P15490628486110297759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.goldenRatio ^ (2 * n + 1)) ^ 2 / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290903.P15490628486110297759

namespace A290903

/-- `Δ[floor((ϕ^(2*n+1))²/3)]` -/
def P15490628486110297759.Spec : Prop :=
  ∀ n, P15490628486110297759.a n = A290903 n

end A290903

/-! ## A290903.P12006860897833511248

`Δ[A002878(n)²]/3`
-/

namespace A290903.P12006860897833511248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 3

end

end A290903.P12006860897833511248

namespace A290903

/-- `Δ[A002878(n)²]/3` -/
def P12006860897833511248.Spec : Prop :=
  ∀ n, P12006860897833511248.a n = (A290903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12006860897833511248.correct : P12006860897833511248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P12006860897833511248.f1, A290903.P12006860897833511248.a, A290903.P18329983601092570467.a] [A002878, A002878.P5799880328717481799.a]

end A290903

/-! ## A290903.P6929601785489837551

`Δ[2*A049685(n)]/2`
-/

namespace A290903.P6929601785489837551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049685 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A290903.P6929601785489837551

namespace A290903

/-- `Δ[2*A049685(n)]/2` -/
def P6929601785489837551.Spec : Prop :=
  ∀ n, P6929601785489837551.a n = (A290903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6929601785489837551.correct : P6929601785489837551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P6929601785489837551.f1, A290903.P6929601785489837551.a, A290903.P18329983601092570467.a] [A049685, A049685.P11265948384615670488.a]

end A290903

/-! ## A290903.P6614841029142365487

`A054888(2*(n+1))/3`
-/

namespace A290903.P6614841029142365487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054888 (2 * (n + 1)) : ℚ) / 3

end

end A290903.P6614841029142365487

namespace A290903

/-- `A054888(2*(n+1))/3` -/
def P6614841029142365487.Spec : Prop :=
  ∀ n, P6614841029142365487.a n = (A290903 n : ℚ)

end A290903

/-! ## A290903.P6275501429379856308

`5*A099483(2*n+1)`
-/

namespace A290903.P6275501429379856308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A099483 (2 * n + 1)

end

end A290903.P6275501429379856308

namespace A290903

/-- `5*A099483(2*n+1)` -/
def P6275501429379856308.Spec : Prop :=
  ∀ n, P6275501429379856308.a n = A290903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6275501429379856308.correct : P6275501429379856308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P6275501429379856308.a, A290903.P18329983601092570467.a] [A099483, A099483.P11366082103204614783.a]

end A290903

/-! ## A290903.P13729274877608227775

`5*A099484(2*n+1)`
-/

namespace A290903.P13729274877608227775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A099484 (2 * n + 1)

end

end A290903.P13729274877608227775

namespace A290903

/-- `5*A099484(2*n+1)` -/
def P13729274877608227775.Spec : Prop :=
  ∀ n, P13729274877608227775.a n = A290903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13729274877608227775.correct : P13729274877608227775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P13729274877608227775.a, A290903.P18329983601092570467.a] [A099484, A099484.P6414917837973858836.a]

end A290903

/-! ## A290903.P16465174541742477586

`5*A387782(2*(n+1))`
-/

namespace A290903.P16465174541742477586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A387782 (2 * (n + 1))

end

end A290903.P16465174541742477586

namespace A290903

/-- `5*A387782(2*(n+1))` -/
def P16465174541742477586.Spec : Prop :=
  ∀ n, P16465174541742477586.a n = A290903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16465174541742477586.correct : P16465174541742477586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P16465174541742477586.a, A290903.P18329983601092570467.a] [A387782, A387782.P7316047337897605881.a]

end A290903

/-! ## A290903.P15166074470632296684

`5*A387783(2*n+1)`
-/

namespace A290903.P15166074470632296684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A387783 (2 * n + 1)

end

end A290903.P15166074470632296684

namespace A290903

/-- `5*A387783(2*n+1)` -/
def P15166074470632296684.Spec : Prop :=
  ∀ n, P15166074470632296684.a n = A290903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15166074470632296684.correct : P15166074470632296684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P15166074470632296684.a, A290903.P18329983601092570467.a] [A387783, A387783.P8792000688984517469.a]

end A290903

/-! ## A290903.P16705289519568594798

`A201157(2*n+3)/3`
-/

namespace A290903.P16705289519568594798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A201157 (2 * n + 3) : ℚ) / 3

end

end A290903.P16705289519568594798

namespace A290903

/-- `A201157(2*n+3)/3` -/
def P16705289519568594798.Spec : Prop :=
  ∀ n, P16705289519568594798.a n = (A290903 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16705289519568594798.correct : P16705289519568594798.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A290903] [A290903.P16705289519568594798.a, A290903.P18329983601092570467.a] [A201157, A201157.P16464963827805204860.a]

end A290903

/-! ## A290903.P11759869016229817429

`5*A293543(4*(n+1))`
-/

namespace A290903.P11759869016229817429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A293543 (4 * (n + 1))

end

end A290903.P11759869016229817429

namespace A290903

/-- `5*A293543(4*(n+1))` -/
def P11759869016229817429.Spec : Prop :=
  ∀ n, P11759869016229817429.a n = A290903 n

end A290903

/-! ## A290903.P9399996377293523377

`Δ[A098149(n+1)²]/3`
-/

namespace A290903.P9399996377293523377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098149 (n + 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 3

end

end A290903.P9399996377293523377

namespace A290903

/-- `Δ[A098149(n+1)²]/3` -/
def P9399996377293523377.Spec : Prop :=
  ∀ n, P9399996377293523377.a n = (A290903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9399996377293523377.correct : P9399996377293523377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290903] [A290903.P9399996377293523377.f1, A290903.P9399996377293523377.a, A290903.P18329983601092570467.a] [A098149, A098149.P13746271780212558307.a]

end A290903

/-! ## A290903.P4052666633432282752

`Δ[Δ[A000045(4*n)]]/3`
-/

namespace A290903.P4052666633432282752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (4 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 3

end

end A290903.P4052666633432282752

namespace A290903

/-- `Δ[Δ[A000045(4*n)]]/3` -/
def P4052666633432282752.Spec : Prop :=
  ∀ n, P4052666633432282752.a n = (A290903 n : ℚ)

end A290903

/-! ## A290903.P16333939483281035107

`5/3*A000045(4*(n+1))`
-/

namespace A290903.P16333939483281035107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 3 * (A000045 (4 * (n + 1)) : ℚ)

end

end A290903.P16333939483281035107

namespace A290903

/-- `5/3*A000045(4*(n+1))` -/
def P16333939483281035107.Spec : Prop :=
  ∀ n, P16333939483281035107.a n = (A290903 n : ℚ)

end A290903

/-! ## A290903.P2325395023431191189

`∑{#}[n+1, C(n+1, #)*A106565(#)]`
-/

namespace A290903.P2325395023431191189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A106565 k

end

end A290903.P2325395023431191189

namespace A290903

/-- `∑{#}[n+1, C(n+1, #)*A106565(#)]` -/
def P2325395023431191189.Spec : Prop :=
  ∀ n, P2325395023431191189.a n = A290903 n

end A290903

/-!
# A290904: p-INVERT of the positive integers, where p(S) = 1 - 2*S^2.

The programs for A290904, the canonical program `A290904.P18029781564949784604` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290904 has offset 0).

The definition of A290904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290904.P1727788199115783770

`ogf(2x/(1-4x+4x^2-4x^3+x^4))`
-/

namespace A290904.P1727788199115783770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -4, 4, -4, 1] n

end

end A290904.P1727788199115783770

namespace A290904

/-- `ogf(2x/(1-4x+4x^2-4x^3+x^4))` -/
def P1727788199115783770.Spec : Prop :=
  ∀ n, P1727788199115783770.a n = A290904 n

/-- Found by the tactic `generating_function`. -/
theorem P1727788199115783770.correct : P1727788199115783770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290904, Nat.add_sub_cancel, A290904.P1727788199115783770.a, A290904.P18029781564949784604.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290904

/-! ## A290904.P18029781564949784604

`4*a(n-1)-4*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=24`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290904

/-- `4*a(n-1)-4*a(n-2)+4*a(n-3)-a(n-4)` -/
def P18029781564949784604.Spec : Prop :=
  ∀ n, P18029781564949784604.a n = A290904 n

theorem P18029781564949784604.correct : P18029781564949784604.Spec := by
  intro n
  simp only [A290904]

end A290904

/-! ## A290904.P13573776690652240226

`2*A290905(n)`
-/

namespace A290904.P13573776690652240226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290905 n

end

end A290904.P13573776690652240226

namespace A290904

/-- `2*A290905(n)` -/
def P13573776690652240226.Spec : Prop :=
  ∀ n, P13573776690652240226.a n = A290904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13573776690652240226.correct : P13573776690652240226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290904] [A290904.P13573776690652240226.a, A290904.P18029781564949784604.a] [A290905, A290905.P11690926243406987813.a]

end A290904

/-! ## A290904.P3932660571648952415

`A290905(A005843(n)/2)+A290905(n)`
-/

namespace A290904.P3932660571648952415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290905 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A290905 n

end

end A290904.P3932660571648952415

namespace A290904

/-- `A290905(A005843(n)/2)+A290905(n)` -/
def P3932660571648952415.Spec : Prop :=
  ∀ n, P3932660571648952415.a n = A290904 n

end A290904

/-! ## A290904.P4876108148762702590

`A290905(A005843(n)-n)+A290905(n)`
-/

namespace A290904.P4876108148762702590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290905 (A005843 n - (n : ℤ)).toNat + A290905 n

end

end A290904.P4876108148762702590

namespace A290904

/-- `A290905(A005843(n)-n)+A290905(n)` -/
def P4876108148762702590.Spec : Prop :=
  ∀ n, P4876108148762702590.a n = A290904 n

end A290904

/-! ## A290904.P3749883975558785406

`(A290930(n)+A290890(n))/2`
-/

namespace A290904.P3749883975558785406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290930 n + A290890 n : ℚ) / 2

end

end A290904.P3749883975558785406

namespace A290904

/-- `(A290930(n)+A290890(n))/2` -/
def P3749883975558785406.Spec : Prop :=
  ∀ n, P3749883975558785406.a n = (A290904 n : ℚ)

end A290904

/-! ## A290904.P3270692052649486626

`A290905(n)+A290905(n)%A289255(n+1)`
-/

namespace A290904.P3270692052649486626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290905 n + Int.tmod (A290905 n) (A289255 (n + 1))

end

end A290904.P3270692052649486626

namespace A290904

/-- `A290905(n)+A290905(n)%A289255(n+1)` -/
def P3270692052649486626.Spec : Prop :=
  ∀ n, P3270692052649486626.a n = A290904 n

end A290904

/-!
# A290905: a(n) = (1/2)*A290904(n).

The programs for A290905, the canonical program `A290905.P11690926243406987813` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290905 has offset 0).

The definition of A290905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290905.P12900315003281220594

`ogf(x/(1-4x+4x^2-4x^3+x^4))`
-/

namespace A290905.P12900315003281220594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 4, -4, 1] n

end

end A290905.P12900315003281220594

namespace A290905

/-- `ogf(x/(1-4x+4x^2-4x^3+x^4))` -/
def P12900315003281220594.Spec : Prop :=
  ∀ n, P12900315003281220594.a n = A290905 n

/-- Found by the tactic `generating_function`. -/
theorem P12900315003281220594.correct : P12900315003281220594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290905, Nat.add_sub_cancel, A290905.P12900315003281220594.a, A290905.P11690926243406987813.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290905

/-! ## A290905.P11690926243406987813

`4*a(n-1)-4*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=12`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290905

/-- `4*a(n-1)-4*a(n-2)+4*a(n-3)-a(n-4)` -/
def P11690926243406987813.Spec : Prop :=
  ∀ n, P11690926243406987813.a n = A290905 n

theorem P11690926243406987813.correct : P11690926243406987813.Spec := by
  intro n
  simp only [A290905]

end A290905

/-! ## A290905.P16843669929002128638

`1/2*A290904(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290905.P16843669929002128638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A290904 n : ℚ)

end

end A290905.P16843669929002128638

namespace A290905

/-- `1/2*A290904(n)` -/
def P16843669929002128638.Spec : Prop :=
  ∀ n, P16843669929002128638.a n = (A290905 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16843669929002128638.correct : P16843669929002128638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290905] [A290905.P16843669929002128638.a, A290905.P11690926243406987813.a] [A290904, A290904.P18029781564949784604.a]

end A290905

/-! ## A290905.P77061052813594729

`A290904(n)/2`
-/

namespace A290905.P77061052813594729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290904 n : ℚ) / 2

end

end A290905.P77061052813594729

namespace A290905

/-- `A290904(n)/2` -/
def P77061052813594729.Spec : Prop :=
  ∀ n, P77061052813594729.a n = (A290905 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P77061052813594729.correct : P77061052813594729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290905] [A290905.P77061052813594729.a, A290905.P11690926243406987813.a] [A290904, A290904.P18029781564949784604.a]

end A290905

/-! ## A290905.P16651225564598551035

`(A290930(n)+A290890(n))/4`
-/

namespace A290905.P16651225564598551035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290930 n + A290890 n : ℚ) / 4

end

end A290905.P16651225564598551035

namespace A290905

/-- `(A290930(n)+A290890(n))/4` -/
def P16651225564598551035.Spec : Prop :=
  ∀ n, P16651225564598551035.a n = (A290905 n : ℚ)

end A290905

/-!
# A290906: p-INVERT of the positive integers, where p(S) = 1 - 3*S^2.

The programs for A290906, the canonical program `A290906.P9145443816779732801` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290906 has offset 0).

The definition of A290906 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290906.P6158018310866388469

`ogf(3x/(1-4x+3x^2-4x^3+x^4))`
-/

namespace A290906.P6158018310866388469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -4, 3, -4, 1] n

end

end A290906.P6158018310866388469

namespace A290906

/-- `ogf(3x/(1-4x+3x^2-4x^3+x^4))` -/
def P6158018310866388469.Spec : Prop :=
  ∀ n, P6158018310866388469.a n = A290906 n

/-- Found by the tactic `generating_function`. -/
theorem P6158018310866388469.correct : P6158018310866388469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290906, Nat.add_sub_cancel, A290906.P6158018310866388469.a, A290906.P9145443816779732801.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290906

/-! ## A290906.P9145443816779732801

`4*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=12, a(3)=39`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290906

/-- `4*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9145443816779732801.Spec : Prop :=
  ∀ n, P9145443816779732801.a n = A290906 n

theorem P9145443816779732801.correct : P9145443816779732801.Spec := by
  intro n
  simp only [A290906]

end A290906

/-! ## A290906.P7442313352233264168

`3*A290907(n)`
-/

namespace A290906.P7442313352233264168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A290907 n

end

end A290906.P7442313352233264168

namespace A290906

/-- `3*A290907(n)` -/
def P7442313352233264168.Spec : Prop :=
  ∀ n, P7442313352233264168.a n = A290906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7442313352233264168.correct : P7442313352233264168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290906] [A290906.P7442313352233264168.a, A290906.P9145443816779732801.a] [A290907, A290907.P2897965822767127596.a]

end A290906

/-! ## A290906.P16456904641826898203

`A008585(A290907(n))`
-/

namespace A290906.P16456904641826898203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A290907 n).toNat

end

end A290906.P16456904641826898203

namespace A290906

/-- `A008585(A290907(n))` -/
def P16456904641826898203.Spec : Prop :=
  ∀ n, P16456904641826898203.a n = A290906 n

end A290906

/-! ## A290906.P13157766659398229455

`A016777(A290907(n))-A167967(n+1)`
-/

namespace A290906.P13157766659398229455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A290907 n).toNat - A167967 (n + 1)

end

end A290906.P13157766659398229455

namespace A290906

/-- `A016777(A290907(n))-A167967(n+1)` -/
def P13157766659398229455.Spec : Prop :=
  ∀ n, P13157766659398229455.a n = A290906 n

end A290906

/-!
# A290907: a(n) = (1/3)*A290906(n).

The programs for A290907, the canonical program `A290907.P2897965822767127596` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290907 has offset 0).

The definition of A290907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290907.P10490338372231731153

`ogf(x/(1-4x+3x^2-4x^3+x^4))`
-/

namespace A290907.P10490338372231731153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 3, -4, 1] n

end

end A290907.P10490338372231731153

namespace A290907

/-- `ogf(x/(1-4x+3x^2-4x^3+x^4))` -/
def P10490338372231731153.Spec : Prop :=
  ∀ n, P10490338372231731153.a n = A290907 n

/-- Found by the tactic `generating_function`. -/
theorem P10490338372231731153.correct : P10490338372231731153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290907, Nat.add_sub_cancel, A290907.P10490338372231731153.a, A290907.P2897965822767127596.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290907

/-! ## A290907.P2897965822767127596

`4*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=13`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290907

/-- `4*a(n-1)-3*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2897965822767127596.Spec : Prop :=
  ∀ n, P2897965822767127596.a n = A290907 n

theorem P2897965822767127596.correct : P2897965822767127596.Spec := by
  intro n
  simp only [A290907]

end A290907

/-! ## A290907.P15688397738111451374

`1/3*A290906(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290907.P15688397738111451374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (A290906 n : ℚ)

end

end A290907.P15688397738111451374

namespace A290907

/-- `1/3*A290906(n)` -/
def P15688397738111451374.Spec : Prop :=
  ∀ n, P15688397738111451374.a n = (A290907 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15688397738111451374.correct : P15688397738111451374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290907] [A290907.P15688397738111451374.a, A290907.P2897965822767127596.a] [A290906, A290906.P9145443816779732801.a]

end A290907

/-! ## A290907.P7940391891113341255

`A290906(n)/3`
-/

namespace A290907.P7940391891113341255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290906 n : ℚ) / 3

end

end A290907.P7940391891113341255

namespace A290907

/-- `A290906(n)/3` -/
def P7940391891113341255.Spec : Prop :=
  ∀ n, P7940391891113341255.a n = (A290907 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7940391891113341255.correct : P7940391891113341255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290907] [A290907.P7940391891113341255.a, A290907.P2897965822767127596.a] [A290906, A290906.P9145443816779732801.a]

end A290907

/-! ## A290907.P11657444034897689703

`A255588(A290906(n))`
-/

namespace A290907.P11657444034897689703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (A290906 n).toNat

end

end A290907.P11657444034897689703

namespace A290907

/-- `A255588(A290906(n))` -/
def P11657444034897689703.Spec : Prop :=
  ∀ n, P11657444034897689703.a n = A290907 n

end A290907

/-!
# A290908: p-INVERT of the positive integers, where p(S) = 1 - 4*S^2.

The programs for A290908, the canonical program `A290908.P2152940187460962757` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290908 has offset 0).

The definition of A290908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290908.P2244187945786579418

`ogf(4x/(1-4x+2x^2-4x^3+x^4))`
-/

namespace A290908.P2244187945786579418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -4, 2, -4, 1] n

end

end A290908.P2244187945786579418

namespace A290908

/-- `ogf(4x/(1-4x+2x^2-4x^3+x^4))` -/
def P2244187945786579418.Spec : Prop :=
  ∀ n, P2244187945786579418.a n = A290908 n

/-- Found by the tactic `generating_function`. -/
theorem P2244187945786579418.correct : P2244187945786579418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290908, Nat.add_sub_cancel, A290908.P2244187945786579418.a, A290908.P2152940187460962757.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290908

/-! ## A290908.P2152940187460962757

`4*a(n-1)-2*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=16, a(3)=56`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290908

/-- `4*a(n-1)-2*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2152940187460962757.Spec : Prop :=
  ∀ n, P2152940187460962757.a n = A290908 n

theorem P2152940187460962757.correct : P2152940187460962757.Spec := by
  intro n
  simp only [A290908]

end A290908

/-! ## A290908.P11459399728897335034

`4*A099486(n)`
-/

namespace A290908.P11459399728897335034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A099486 n

end

end A290908.P11459399728897335034

namespace A290908

/-- `4*A099486(n)` -/
def P11459399728897335034.Spec : Prop :=
  ∀ n, P11459399728897335034.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11459399728897335034.correct : P11459399728897335034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P11459399728897335034.a, A290908.P2152940187460962757.a] [A099486, A099486.P10151564919221540922.a]

end A290908

/-! ## A290908.P15304357090722672665

`Δ[or(1, A061278(n))]`
-/

namespace A290908.P15304357090722672665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A061278 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P15304357090722672665

namespace A290908

/-- `Δ[or(1, A061278(n))]` -/
def P15304357090722672665.Spec : Prop :=
  ∀ n, P15304357090722672665.a n = A290908 n

end A290908

/-! ## A290908.P10003841294546975264

`Δ[or(1, ∑[A001353(n)])]`
-/

namespace A290908.P10003841294546975264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P10003841294546975264

namespace A290908

/-- `Δ[or(1, ∑[A001353(n)])]` -/
def P10003841294546975264.Spec : Prop :=
  ∀ n, P10003841294546975264.a n = A290908 n

end A290908

/-! ## A290908.P14820882977559790713

`Δ[or(3, A101265(n+1))]`
-/

namespace A290908.P14820882977559790713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 (A101265 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P14820882977559790713

namespace A290908

/-- `Δ[or(3, A101265(n+1))]` -/
def P14820882977559790713.Spec : Prop :=
  ∀ n, P14820882977559790713.a n = A290908 n

end A290908

/-! ## A290908.P7517731968851042503

`Δ[or(3, A101879(n+1))]`
-/

namespace A290908.P7517731968851042503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 (A101879 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P7517731968851042503

namespace A290908

/-- `Δ[or(3, A101879(n+1))]` -/
def P7517731968851042503.Spec : Prop :=
  ∀ n, P7517731968851042503.a n = A290908 n

end A290908

/-! ## A290908.P7401356474804942155

`and(1-A106707(n+1), -4)`
-/

namespace A290908.P7401356474804942155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 - A106707 (n + 1)) (-4)

end

end A290908.P7401356474804942155

namespace A290908

/-- `and(1-A106707(n+1), -4)` -/
def P7401356474804942155.Spec : Prop :=
  ∀ n, P7401356474804942155.a n = A290908 n

end A290908

/-! ## A290908.P518268278450703184

`A231896(n)-a(n-2)` with `a(0)=0, a(1)=4`
-/

namespace A290908.P518268278450703184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  A231896 n - a (n - 2)

end

end A290908.P518268278450703184

namespace A290908

/-- `A231896(n)-a(n-2)` -/
def P518268278450703184.Spec : Prop :=
  ∀ n, P518268278450703184.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P518268278450703184.correct : P518268278450703184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P518268278450703184.a, A290908.P2152940187460962757.a] [A231896, A231896.P4337462992292041080.a]

end A290908

/-! ## A290908.P14762834500147384149

`∑[∑[A052530(n)]+and(2, n+1)]`
-/

namespace A290908.P14762834500147384149
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (Nat.land 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290908.P14762834500147384149

namespace A290908

/-- `∑[∑[A052530(n)]+and(2, n+1)]` -/
def P14762834500147384149.Spec : Prop :=
  ∀ n, P14762834500147384149.a n = A290908 n

end A290908

/-! ## A290908.P15752449276904547538

`A387694(n)-A387689(n)`
-/

namespace A290908.P15752449276904547538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387694 n - A387689 n

end

end A290908.P15752449276904547538

namespace A290908

/-- `A387694(n)-A387689(n)` -/
def P15752449276904547538.Spec : Prop :=
  ∀ n, P15752449276904547538.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15752449276904547538.correct : P15752449276904547538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P15752449276904547538.a, A290908.P2152940187460962757.a] [A387689, A387689.P9455251819028227511.a, A387694, A387694.P9471301431738774999.a]

end A290908

/-! ## A290908.P2455915258933569271

`Δ[A061278(n)]-A056594(n)`
-/

namespace A290908.P2455915258933569271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A056594 n

end

end A290908.P2455915258933569271

namespace A290908

/-- `Δ[A061278(n)]-A056594(n)` -/
def P2455915258933569271.Spec : Prop :=
  ∀ n, P2455915258933569271.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2455915258933569271.correct : P2455915258933569271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P2455915258933569271.f1, A290908.P2455915258933569271.a, A290908.P2152940187460962757.a] [A056594, A056594.P16236062631889685808.a, A061278, A061278.P11758963265108169364.a]

end A290908

/-! ## A290908.P15528938878080975210

`A001353(n+1)-A056594(n)`
-/

namespace A290908.P15528938878080975210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) - A056594 n

end

end A290908.P15528938878080975210

namespace A290908

/-- `A001353(n+1)-A056594(n)` -/
def P15528938878080975210.Spec : Prop :=
  ∀ n, P15528938878080975210.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15528938878080975210.correct : P15528938878080975210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P15528938878080975210.a, A290908.P2152940187460962757.a] [A001353, A001353.P13512861713370832559.a, A056594, A056594.P16236062631889685808.a]

end A290908

/-! ## A290908.P16191813409873167039

`2*(A099488(n)-A056594(n))`
-/

namespace A290908.P16191813409873167039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A099488 n - A056594 n)

end

end A290908.P16191813409873167039

namespace A290908

/-- `2*(A099488(n)-A056594(n))` -/
def P16191813409873167039.Spec : Prop :=
  ∀ n, P16191813409873167039.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16191813409873167039.correct : P16191813409873167039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P16191813409873167039.a, A290908.P2152940187460962757.a] [A056594, A056594.P16236062631889685808.a, A099488, A099488.P8948974621669907724.a]

end A290908

/-! ## A290908.P9729818139976036648

`2*(A099489(n)-A099487(n))`
-/

namespace A290908.P9729818139976036648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A099489 n - A099487 n)

end

end A290908.P9729818139976036648

namespace A290908

/-- `2*(A099489(n)-A099487(n))` -/
def P9729818139976036648.Spec : Prop :=
  ∀ n, P9729818139976036648.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9729818139976036648.correct : P9729818139976036648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P9729818139976036648.a, A290908.P2152940187460962757.a] [A099487, A099487.P1310383990226242092.a, A099489, A099489.P15720654369767921367.a]

end A290908

/-! ## A290908.P11495046851736732256

`A259592(2*n)-A056594(n)`
-/

namespace A290908.P11495046851736732256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259592 (2 * n) - A056594 n

end

end A290908.P11495046851736732256

namespace A290908

/-- `A259592(2*n)-A056594(n)` -/
def P11495046851736732256.Spec : Prop :=
  ∀ n, P11495046851736732256.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11495046851736732256.correct : P11495046851736732256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P11495046851736732256.a, A290908.P2152940187460962757.a] [A056594, A056594.P16236062631889685808.a, A259592, A259592.P966930489864251433.a]

end A290908

/-! ## A290908.P2038829282197456374

`Δ[A061278(n)+Δ[A004525(n)]]`
-/

namespace A290908.P2038829282197456374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P2038829282197456374

namespace A290908

/-- `Δ[A061278(n)+Δ[A004525(n)]]` -/
def P2038829282197456374.Spec : Prop :=
  ∀ n, P2038829282197456374.a n = A290908 n

end A290908

/-! ## A290908.P14258431901125851688

`Δ[and(A061278(n), A101265(n+1))]`
-/

namespace A290908.P14258431901125851688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A061278 n) (A101265 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P14258431901125851688

namespace A290908

/-- `Δ[and(A061278(n), A101265(n+1))]` -/
def P14258431901125851688.Spec : Prop :=
  ∀ n, P14258431901125851688.a n = A290908 n

end A290908

/-! ## A290908.P3386621666010104706

`Δ[and(A061278(n), A101879(n+1))]`
-/

namespace A290908.P3386621666010104706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A061278 n) (A101879 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290908.P3386621666010104706

namespace A290908

/-- `Δ[and(A061278(n), A101879(n+1))]` -/
def P3386621666010104706.Spec : Prop :=
  ∀ n, P3386621666010104706.a n = A290908 n

end A290908

/-! ## A290908.P6145821571676063620

`A056594(n+2)+A001353(n+1)`
-/

namespace A290908.P6145821571676063620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n + 2) + A001353 (n + 1)

end

end A290908.P6145821571676063620

namespace A290908

/-- `A056594(n+2)+A001353(n+1)` -/
def P6145821571676063620.Spec : Prop :=
  ∀ n, P6145821571676063620.a n = A290908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6145821571676063620.correct : P6145821571676063620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290908] [A290908.P6145821571676063620.a, A290908.P2152940187460962757.a] [A001353, A001353.P13512861713370832559.a, A056594, A056594.P16236062631889685808.a]

end A290908

/-!
# A290909: p-INVERT of the positive integers, where p(S) = 1 - 5*S^2.

The programs for A290909, the canonical program `A290909.P11482955120662885079` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290909 has offset 0).

The definition of A290909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290909.P11708906798373647573

`ogf(5x/(1-4x+x^2-4x^3+x^4))`
-/

namespace A290909.P11708906798373647573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -4, 1, -4, 1] n

end

end A290909.P11708906798373647573

namespace A290909

/-- `ogf(5x/(1-4x+x^2-4x^3+x^4))` -/
def P11708906798373647573.Spec : Prop :=
  ∀ n, P11708906798373647573.a n = A290909 n

/-- Found by the tactic `generating_function`. -/
theorem P11708906798373647573.correct : P11708906798373647573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290909, Nat.add_sub_cancel, A290909.P11708906798373647573.a, A290909.P11482955120662885079.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290909

/-! ## A290909.P11482955120662885079

`4*a(n-1)-a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=5, a(2)=20, a(3)=75`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290909

/-- `4*a(n-1)-a(n-2)+4*a(n-3)-a(n-4)` -/
def P11482955120662885079.Spec : Prop :=
  ∀ n, P11482955120662885079.a n = A290909 n

theorem P11482955120662885079.correct : P11482955120662885079.Spec := by
  intro n
  simp only [A290909]

end A290909

/-! ## A290909.P14217697782480434543

`5*A290910(n)`
-/

namespace A290909.P14217697782480434543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A290910 n

end

end A290909.P14217697782480434543

namespace A290909

/-- `5*A290910(n)` -/
def P14217697782480434543.Spec : Prop :=
  ∀ n, P14217697782480434543.a n = A290909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14217697782480434543.correct : P14217697782480434543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290909] [A290909.P14217697782480434543.a, A290909.P11482955120662885079.a] [A290910, A290910.P15562395674328031790.a]

end A290909

/-! ## A290909.P15180008550962891712

`A008587(A290910(n))`
-/

namespace A290909.P15180008550962891712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A290910 n).toNat

end

end A290909.P15180008550962891712

namespace A290909

/-- `A008587(A290910(n))` -/
def P15180008550962891712.Spec : Prop :=
  ∀ n, P15180008550962891712.a n = A290909 n

end A290909

/-!
# A290910: a(n) = (1/5)*A290909(n), n>= 0.

The programs for A290910, the canonical program `A290910.P15562395674328031790` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290910 has offset 0).

The definition of A290910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290910.P2902985600299263423

`ogf(x/(1-4x+x^2-4x^3+x^4))`
-/

namespace A290910.P2902985600299263423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 1, -4, 1] n

end

end A290910.P2902985600299263423

namespace A290910

/-- `ogf(x/(1-4x+x^2-4x^3+x^4))` -/
def P2902985600299263423.Spec : Prop :=
  ∀ n, P2902985600299263423.a n = A290910 n

/-- Found by the tactic `generating_function`. -/
theorem P2902985600299263423.correct : P2902985600299263423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290910, Nat.add_sub_cancel, A290910.P2902985600299263423.a, A290910.P15562395674328031790.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290910

/-! ## A290910.P15562395674328031790

`4*a(n-1)-a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=15`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290910

/-- `4*a(n-1)-a(n-2)+4*a(n-3)-a(n-4)` -/
def P15562395674328031790.Spec : Prop :=
  ∀ n, P15562395674328031790.a n = A290910 n

theorem P15562395674328031790.correct : P15562395674328031790.Spec := by
  intro n
  simp only [A290910]

end A290910

/-! ## A290910.P12904722843124750645

`1/5*A290909(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290910.P12904722843124750645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 5 * (A290909 n : ℚ)

end

end A290910.P12904722843124750645

namespace A290910

/-- `1/5*A290909(n)` -/
def P12904722843124750645.Spec : Prop :=
  ∀ n, P12904722843124750645.a n = (A290910 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12904722843124750645.correct : P12904722843124750645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290910] [A290910.P12904722843124750645.a, A290910.P15562395674328031790.a] [A290909, A290909.P11482955120662885079.a]

end A290910

/-! ## A290910.P12720819245218505987

`A290909(n)/5`
-/

namespace A290910.P12720819245218505987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290909 n : ℚ) / 5

end

end A290910.P12720819245218505987

namespace A290910

/-- `A290909(n)/5` -/
def P12720819245218505987.Spec : Prop :=
  ∀ n, P12720819245218505987.a n = (A290910 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12720819245218505987.correct : P12720819245218505987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290910] [A290910.P12720819245218505987.a, A290910.P15562395674328031790.a] [A290909, A290909.P11482955120662885079.a]

end A290910

/-!
# A290911: p-INVERT of the positive integers, where p(S) = 1 - 6*S^2.

The programs for A290911, the canonical program `A290911.P11532129112294586765` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290911 has offset 0).

The definition of A290911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290911.P16937431421317276652

`ogf(6x/(1-4x-4x^3+x^4))`
-/

namespace A290911.P16937431421317276652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -4, 0, -4, 1] n

end

end A290911.P16937431421317276652

namespace A290911

/-- `ogf(6x/(1-4x-4x^3+x^4))` -/
def P16937431421317276652.Spec : Prop :=
  ∀ n, P16937431421317276652.a n = A290911 n

/-- Found by the tactic `generating_function`. -/
theorem P16937431421317276652.correct : P16937431421317276652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290911, Nat.add_sub_cancel, A290911.P16937431421317276652.a, A290911.P11532129112294586765.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290911

/-! ## A290911.P11532129112294586765

`4*a(n-1)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=6, a(2)=24, a(3)=96`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290911

/-- `4*a(n-1)+4*a(n-3)-a(n-4)` -/
def P11532129112294586765.Spec : Prop :=
  ∀ n, P11532129112294586765.a n = A290911 n

theorem P11532129112294586765.correct : P11532129112294586765.Spec := by
  intro n
  simp only [A290911]

end A290911

/-! ## A290911.P10828394250246881409

`6*A290912(n)`
-/

namespace A290911.P10828394250246881409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A290912 n

end

end A290911.P10828394250246881409

namespace A290911

/-- `6*A290912(n)` -/
def P10828394250246881409.Spec : Prop :=
  ∀ n, P10828394250246881409.a n = A290911 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10828394250246881409.correct : P10828394250246881409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290911] [A290911.P10828394250246881409.a, A290911.P11532129112294586765.a] [A290912, A290912.P7597353105780159968.a]

end A290911

/-! ## A290911.P13937577538307884061

`A008588(A290912(n))`
-/

namespace A290911.P13937577538307884061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (A290912 n).toNat

end

end A290911.P13937577538307884061

namespace A290911

/-- `A008588(A290912(n))` -/
def P13937577538307884061.Spec : Prop :=
  ∀ n, P13937577538307884061.a n = A290911 n

end A290911

/-!
# A290912: a(n) = (1/6)*A290911(n).

The programs for A290912, the canonical program `A290912.P7597353105780159968` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290912 has offset 0).

The definition of A290912 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290912.P10213818696891370264

`ogf(x/(1-4x-4x^3+x^4))`
-/

namespace A290912.P10213818696891370264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 0, -4, 1] n

end

end A290912.P10213818696891370264

namespace A290912

/-- `ogf(x/(1-4x-4x^3+x^4))` -/
def P10213818696891370264.Spec : Prop :=
  ∀ n, P10213818696891370264.a n = A290912 n

/-- Found by the tactic `generating_function`. -/
theorem P10213818696891370264.correct : P10213818696891370264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290912, Nat.add_sub_cancel, A290912.P10213818696891370264.a, A290912.P7597353105780159968.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290912

/-! ## A290912.P7597353105780159968

`4*a(n-1)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=16`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290912

/-- `4*a(n-1)+4*a(n-3)-a(n-4)` -/
def P7597353105780159968.Spec : Prop :=
  ∀ n, P7597353105780159968.a n = A290912 n

theorem P7597353105780159968.correct : P7597353105780159968.Spec := by
  intro n
  simp only [A290912]

end A290912

/-! ## A290912.P1782071001724486601

`1/6*A290911(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290912.P1782071001724486601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 6 * (A290911 n : ℚ)

end

end A290912.P1782071001724486601

namespace A290912

/-- `1/6*A290911(n)` -/
def P1782071001724486601.Spec : Prop :=
  ∀ n, P1782071001724486601.a n = (A290912 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1782071001724486601.correct : P1782071001724486601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290912] [A290912.P1782071001724486601.a, A290912.P7597353105780159968.a] [A290911, A290911.P11532129112294586765.a]

end A290912

/-! ## A290912.P4758932504589716095

`A290911(n)/6`
-/

namespace A290912.P4758932504589716095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290911 n : ℚ) / 6

end

end A290912.P4758932504589716095

namespace A290912

/-- `A290911(n)/6` -/
def P4758932504589716095.Spec : Prop :=
  ∀ n, P4758932504589716095.a n = (A290912 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4758932504589716095.correct : P4758932504589716095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290912] [A290912.P4758932504589716095.a, A290912.P7597353105780159968.a] [A290911, A290911.P11532129112294586765.a]

end A290912

/-!
# A290913: p-INVERT of the positive integers, where p(S) = 1 - 7*S^2.

The programs for A290913, the canonical program `A290913.P8217635293525746569` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290913 has offset 0).

The definition of A290913 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290913.P11332078932153315875

`ogf(7x/(1-4x-x^2-4x^3+x^4))`
-/

namespace A290913.P11332078932153315875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7] [1, -4, -1, -4, 1] n

end

end A290913.P11332078932153315875

namespace A290913

/-- `ogf(7x/(1-4x-x^2-4x^3+x^4))` -/
def P11332078932153315875.Spec : Prop :=
  ∀ n, P11332078932153315875.a n = A290913 n

/-- Found by the tactic `generating_function`. -/
theorem P11332078932153315875.correct : P11332078932153315875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290913, Nat.add_sub_cancel, A290913.P11332078932153315875.a, A290913.P8217635293525746569.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290913

/-! ## A290913.P8217635293525746569

`4*a(n-1)+a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=7, a(2)=28, a(3)=119`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290913

/-- `4*a(n-1)+a(n-2)+4*a(n-3)-a(n-4)` -/
def P8217635293525746569.Spec : Prop :=
  ∀ n, P8217635293525746569.a n = A290913 n

theorem P8217635293525746569.correct : P8217635293525746569.Spec := by
  intro n
  simp only [A290913]

end A290913

/-! ## A290913.P8454817972405823001

`7*A290914(n)`
-/

namespace A290913.P8454817972405823001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A290914 n

end

end A290913.P8454817972405823001

namespace A290913

/-- `7*A290914(n)` -/
def P8454817972405823001.Spec : Prop :=
  ∀ n, P8454817972405823001.a n = A290913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8454817972405823001.correct : P8454817972405823001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290913] [A290913.P8454817972405823001.a, A290913.P8217635293525746569.a] [A290914, A290914.P11619726461725071325.a]

end A290913

/-! ## A290913.P13923547455615036433

`A008589(A290914(n))`
-/

namespace A290913.P13923547455615036433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (A290914 n).toNat

end

end A290913.P13923547455615036433

namespace A290913

/-- `A008589(A290914(n))` -/
def P13923547455615036433.Spec : Prop :=
  ∀ n, P13923547455615036433.a n = A290913 n

end A290913

/-!
# A290914: a(n) = (1/7)*A290913(n).

The programs for A290914, the canonical program `A290914.P11619726461725071325` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290914 has offset 0).

The definition of A290914 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290914.P18384069116692963469

`ogf(x/(1-4x-x^2-4x^3+x^4))`
-/

namespace A290914.P18384069116692963469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, -1, -4, 1] n

end

end A290914.P18384069116692963469

namespace A290914

/-- `ogf(x/(1-4x-x^2-4x^3+x^4))` -/
def P18384069116692963469.Spec : Prop :=
  ∀ n, P18384069116692963469.a n = A290914 n

/-- Found by the tactic `generating_function`. -/
theorem P18384069116692963469.correct : P18384069116692963469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290914, Nat.add_sub_cancel, A290914.P18384069116692963469.a, A290914.P11619726461725071325.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290914

/-! ## A290914.P11619726461725071325

`4*a(n-1)+a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=17`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290914

/-- `4*a(n-1)+a(n-2)+4*a(n-3)-a(n-4)` -/
def P11619726461725071325.Spec : Prop :=
  ∀ n, P11619726461725071325.a n = A290914 n

theorem P11619726461725071325.correct : P11619726461725071325.Spec := by
  intro n
  simp only [A290914]

end A290914

/-! ## A290914.P15067366551896212157

`1/7*A290913(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290914.P15067366551896212157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 7 * (A290913 n : ℚ)

end

end A290914.P15067366551896212157

namespace A290914

/-- `1/7*A290913(n)` -/
def P15067366551896212157.Spec : Prop :=
  ∀ n, P15067366551896212157.a n = (A290914 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15067366551896212157.correct : P15067366551896212157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290914] [A290914.P15067366551896212157.a, A290914.P11619726461725071325.a] [A290913, A290913.P8217635293525746569.a]

end A290914

/-! ## A290914.P17404584981762006511

`A290913(n)/7`
-/

namespace A290914.P17404584981762006511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290913 n : ℚ) / 7

end

end A290914.P17404584981762006511

namespace A290914

/-- `A290913(n)/7` -/
def P17404584981762006511.Spec : Prop :=
  ∀ n, P17404584981762006511.a n = (A290914 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17404584981762006511.correct : P17404584981762006511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290914] [A290914.P17404584981762006511.a, A290914.P11619726461725071325.a] [A290913, A290913.P8217635293525746569.a]

end A290914

/-!
# A290915: p-INVERT of the positive integers, where p(S) = 1 - 8*S^2.

The programs for A290915, the canonical program `A290915.P4364825466289890159` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290915 has offset 0).

The definition of A290915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290915.P1286581519158775334

`ogf(8x/(1-4x-2x^2-4x^3+x^4))`
-/

namespace A290915.P1286581519158775334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8] [1, -4, -2, -4, 1] n

end

end A290915.P1286581519158775334

namespace A290915

/-- `ogf(8x/(1-4x-2x^2-4x^3+x^4))` -/
def P1286581519158775334.Spec : Prop :=
  ∀ n, P1286581519158775334.a n = A290915 n

/-- Found by the tactic `generating_function`. -/
theorem P1286581519158775334.correct : P1286581519158775334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290915, Nat.add_sub_cancel, A290915.P1286581519158775334.a, A290915.P4364825466289890159.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290915

/-! ## A290915.P4364825466289890159

`4*a(n-1)+2*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=8, a(2)=32, a(3)=144`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290915

/-- `4*a(n-1)+2*a(n-2)+4*a(n-3)-a(n-4)` -/
def P4364825466289890159.Spec : Prop :=
  ∀ n, P4364825466289890159.a n = A290915 n

theorem P4364825466289890159.correct : P4364825466289890159.Spec := by
  intro n
  simp only [A290915]

end A290915

/-! ## A290915.P7474497478453536164

`8*A290916(n)`
-/

namespace A290915.P7474497478453536164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A290916 n

end

end A290915.P7474497478453536164

namespace A290915

/-- `8*A290916(n)` -/
def P7474497478453536164.Spec : Prop :=
  ∀ n, P7474497478453536164.a n = A290915 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7474497478453536164.correct : P7474497478453536164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290915] [A290915.P7474497478453536164.a, A290915.P4364825466289890159.a] [A290916, A290916.P6200435505481793503.a]

end A290915

/-! ## A290915.P10316963326480495115

`Δ[8*floor(A093568(n+1)/16)]`
-/

namespace A290915.P10316963326480495115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * ⌊(A093568 (n + 1) : ℚ) / 16⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290915.P10316963326480495115

namespace A290915

/-- `Δ[8*floor(A093568(n+1)/16)]` -/
def P10316963326480495115.Spec : Prop :=
  ∀ n, P10316963326480495115.a n = A290915 n

end A290915

/-!
# A290916: a(n) = (1/8)*A290915(n).

The programs for A290916, the canonical program `A290916.P6200435505481793503` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290916 has offset 0).

The definition of A290916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290916.P2075226562449595602

`ogf(x/(1-4x-2x^2-4x^3+x^4))`
-/

namespace A290916.P2075226562449595602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, -2, -4, 1] n

end

end A290916.P2075226562449595602

namespace A290916

/-- `ogf(x/(1-4x-2x^2-4x^3+x^4))` -/
def P2075226562449595602.Spec : Prop :=
  ∀ n, P2075226562449595602.a n = A290916 n

/-- Found by the tactic `generating_function`. -/
theorem P2075226562449595602.correct : P2075226562449595602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290916, Nat.add_sub_cancel, A290916.P2075226562449595602.a, A290916.P6200435505481793503.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290916

/-! ## A290916.P6200435505481793503

`4*a(n-1)+2*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=18`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290916

/-- `4*a(n-1)+2*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6200435505481793503.Spec : Prop :=
  ∀ n, P6200435505481793503.a n = A290916 n

theorem P6200435505481793503.correct : P6200435505481793503.Spec := by
  intro n
  simp only [A290916]

end A290916

/-! ## A290916.P9689622602004902440

`1/8*A290915(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290916.P9689622602004902440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 8 * (A290915 n : ℚ)

end

end A290916.P9689622602004902440

namespace A290916

/-- `1/8*A290915(n)` -/
def P9689622602004902440.Spec : Prop :=
  ∀ n, P9689622602004902440.a n = (A290916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9689622602004902440.correct : P9689622602004902440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290916] [A290916.P9689622602004902440.a, A290916.P6200435505481793503.a] [A290915, A290915.P4364825466289890159.a]

end A290916

/-! ## A290916.P16061340266163595865

`A290915(n)/8`
-/

namespace A290916.P16061340266163595865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290915 n : ℚ) / 8

end

end A290916.P16061340266163595865

namespace A290916

/-- `A290915(n)/8` -/
def P16061340266163595865.Spec : Prop :=
  ∀ n, P16061340266163595865.a n = (A290916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16061340266163595865.correct : P16061340266163595865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290916] [A290916.P16061340266163595865.a, A290916.P6200435505481793503.a] [A290915, A290915.P4364825466289890159.a]

end A290916

/-! ## A290916.P17462898186028177351

`Δ[floor(A093568(n+1)/16)]`
-/

namespace A290916.P17462898186028177351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A093568 (n + 1) : ℚ) / 16⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290916.P17462898186028177351

namespace A290916

/-- `Δ[floor(A093568(n+1)/16)]` -/
def P17462898186028177351.Spec : Prop :=
  ∀ n, P17462898186028177351.a n = A290916 n

end A290916

/-!
# A290917: p-INVERT of the positive integers, where p(S) = (1 - S)^2.

The programs for A290917, the canonical program `A290917.P8941503681162220233` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290917 has offset 0).

The definition of A290917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290917.P13130097507647123645

`ogf((2-5x+2x^2)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A290917.P13130097507647123645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5, 2] [1, -6, 11, -6, 1] n

end

end A290917.P13130097507647123645

namespace A290917

/-- `ogf((2-5x+2x^2)/(1-6x+11x^2-6x^3+x^4))` -/
def P13130097507647123645.Spec : Prop :=
  ∀ n, P13130097507647123645.a n = A290917 n

/-- Found by the tactic `generating_function`. -/
theorem P13130097507647123645.correct : P13130097507647123645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290917, Nat.add_sub_cancel, A290917.P13130097507647123645.a, A290917.P8941503681162220233.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290917

/-! ## A290917.P8941503681162220233

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=2, a(1)=7, a(2)=22, a(3)=67`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290917

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P8941503681162220233.Spec : Prop :=
  ∀ n, P8941503681162220233.a n = A290917 n

theorem P8941503681162220233.correct : P8941503681162220233.Spec := by
  intro n
  simp only [A290917]

end A290917

/-! ## A290917.P15119460430559011194

`A291241(Δ[n²])`
-/

namespace A290917.P15119460430559011194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A290917.P15119460430559011194

namespace A290917

/-- `A291241(Δ[n²])` -/
def P15119460430559011194.Spec : Prop :=
  ∀ n, P15119460430559011194.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15119460430559011194.correct : P15119460430559011194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P15119460430559011194.f1, A290917.P15119460430559011194.a, A290917.P8941503681162220233.a] [A291241, A291241.P6020557942906707485.a]

end A290917

/-! ## A290917.P1238603941711874180

`record[A291241((n+1)/gcd(n+1, 256))]`
-/

namespace A290917.P1238603941711874180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) 256 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290917.P1238603941711874180

namespace A290917

/-- `record[A291241((n+1)/gcd(n+1, 256))]` -/
def P1238603941711874180.Spec : Prop :=
  ∀ n, P1238603941711874180.a n = A290917 n

end A290917

/-! ## A290917.P1998517449500680814

`A064831(n)+ceil(ϕ²*a(n-1))` with `a(0)=2`
-/

namespace A290917.P1998517449500680814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A064831 n + ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉

end

end A290917.P1998517449500680814

namespace A290917

/-- `A064831(n)+ceil(ϕ²*a(n-1))` -/
def P1998517449500680814.Spec : Prop :=
  ∀ n, P1998517449500680814.a n = A290917 n

end A290917

/-! ## A290917.P3301086271135715827

`A030267(n+1)+∑[floor(ϕ²*a(n-1))]` with `a(0)=1`
-/

namespace A290917.P3301086271135715827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030267 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290917.P3301086271135715827

namespace A290917

/-- `A030267(n+1)+∑[floor(ϕ²*a(n-1))]` -/
def P3301086271135715827.Spec : Prop :=
  ∀ n, P3301086271135715827.a n = A290917 n

end A290917

/-! ## A290917.P1071944503899301955

`record[A291241(A006257(n+1))]`
-/

namespace A290917.P1071944503899301955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 (A006257 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290917.P1071944503899301955

namespace A290917

/-- `record[A291241(A006257(n+1))]` -/
def P1071944503899301955.Spec : Prop :=
  ∀ n, P1071944503899301955.a n = A290917 n

end A290917

/-! ## A290917.P2844305142382610693

`A238846(n)+A059502(n+1)`
-/

namespace A290917.P2844305142382610693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238846 n + A059502 (n + 1)

end

end A290917.P2844305142382610693

namespace A290917

/-- `A238846(n)+A059502(n+1)` -/
def P2844305142382610693.Spec : Prop :=
  ∀ n, P2844305142382610693.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2844305142382610693.correct : P2844305142382610693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P2844305142382610693.a, A290917.P8941503681162220233.a] [A059502, A059502.P10283954321853873557.a, A238846, A238846.P8140967244062019446.a]

end A290917

/-! ## A290917.P4213366751257413238

`2*A290929(n)-A290890(n)`
-/

namespace A290917.P4213366751257413238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290929 n - A290890 n

end

end A290917.P4213366751257413238

namespace A290917

/-- `2*A290929(n)-A290890(n)` -/
def P4213366751257413238.Spec : Prop :=
  ∀ n, P4213366751257413238.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213366751257413238.correct : P4213366751257413238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P4213366751257413238.a, A290917.P8941503681162220233.a] [A290890, A290890.P16246134009341233150.a, A290929, A290929.P1744597737651927779.a]

end A290917

/-! ## A290917.P4029965710431062634

`∑[A094864(n)+∑[A094864(n)]]`
-/

namespace A290917.P4029965710431062634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290917.P4029965710431062634

namespace A290917

/-- `∑[A094864(n)+∑[A094864(n)]]` -/
def P4029965710431062634.Spec : Prop :=
  ∀ n, P4029965710431062634.a n = A290917 n

end A290917

/-! ## A290917.P18080044342151033371

`A030267(n+1)+A001906(n+1)`
-/

namespace A290917.P18080044342151033371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030267 (n + 1) + A001906 (n + 1)

end

end A290917.P18080044342151033371

namespace A290917

/-- `A030267(n+1)+A001906(n+1)` -/
def P18080044342151033371.Spec : Prop :=
  ∀ n, P18080044342151033371.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18080044342151033371.correct : P18080044342151033371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P18080044342151033371.a, A290917.P8941503681162220233.a] [A001906, A001906.P15149022156944616941.a, A030267, A030267.P5738118166235282641.a]

end A290917

/-! ## A290917.P14343966080651767279

`A088305(n+1)+A030267(n+1)`
-/

namespace A290917.P14343966080651767279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 1) + A030267 (n + 1)

end

end A290917.P14343966080651767279

namespace A290917

/-- `A088305(n+1)+A030267(n+1)` -/
def P14343966080651767279.Spec : Prop :=
  ∀ n, P14343966080651767279.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14343966080651767279.correct : P14343966080651767279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P14343966080651767279.a, A290917.P8941503681162220233.a] [A030267, A030267.P5738118166235282641.a, A088305, A088305.P15158109030213123408.a]

end A290917

/-! ## A290917.P14377641059713868663

`A059502(n+2)-A001519(n+1)`
-/

namespace A290917.P14377641059713868663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 2) - A001519 (n + 1)

end

end A290917.P14377641059713868663

namespace A290917

/-- `A059502(n+2)-A001519(n+1)` -/
def P14377641059713868663.Spec : Prop :=
  ∀ n, P14377641059713868663.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14377641059713868663.correct : P14377641059713868663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P14377641059713868663.a, A290917.P8941503681162220233.a] [A001519, A001519.P3024448327137573148.a, A059502, A059502.P10283954321853873557.a]

end A290917

/-! ## A290917.P14328451547338166940

`∑[A134512(2*n)+A000045(Δ[n²])]`
-/

namespace A290917.P14328451547338166940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134512 (2 * n) + A000045 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290917.P14328451547338166940

namespace A290917

/-- `∑[A134512(2*n)+A000045(Δ[n²])]` -/
def P14328451547338166940.Spec : Prop :=
  ∀ n, P14328451547338166940.a n = A290917 n

end A290917

/-! ## A290917.P12601708422918118674

`A129720(2*n+1)+A088305(n+1)`
-/

namespace A290917.P12601708422918118674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129720 (2 * n + 1) + A088305 (n + 1)

end

end A290917.P12601708422918118674

namespace A290917

/-- `A129720(2*n+1)+A088305(n+1)` -/
def P12601708422918118674.Spec : Prop :=
  ∀ n, P12601708422918118674.a n = A290917 n

end A290917

/-! ## A290917.P16124127998032449913

`A059502(n+2)-A000045(2*n+1)`
-/

namespace A290917.P16124127998032449913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 2) - A000045 (2 * n + 1)

end

end A290917.P16124127998032449913

namespace A290917

/-- `A059502(n+2)-A000045(2*n+1)` -/
def P16124127998032449913.Spec : Prop :=
  ∀ n, P16124127998032449913.a n = A290917 n

end A290917

/-! ## A290917.P6156700252120457506

`∑{#}[n+1, A088305(#)*A088305(n-#+1)]`
-/

namespace A290917.P6156700252120457506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A088305 k * A088305 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A290917.P6156700252120457506

namespace A290917

/-- `∑{#}[n+1, A088305(#)*A088305(n-#+1)]` -/
def P6156700252120457506.Spec : Prop :=
  ∀ n, P6156700252120457506.a n = A290917 n

end A290917

/-! ## A290917.P4158710160776065814

`Δ[A038731(n)]`
-/

namespace A290917.P4158710160776065814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290917.P4158710160776065814

namespace A290917

/-- `Δ[A038731(n)]` -/
def P4158710160776065814.Spec : Prop :=
  ∀ n, P4158710160776065814.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4158710160776065814.correct : P4158710160776065814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P4158710160776065814.f1, A290917.P4158710160776065814.a, A290917.P8941503681162220233.a] [A038731, A038731.P6700874595404502670.a]

end A290917

/-! ## A290917.P7966498248712348620

`Δ[A134512(2*n)]`
-/

namespace A290917.P7966498248712348620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134512 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290917.P7966498248712348620

namespace A290917

/-- `Δ[A134512(2*n)]` -/
def P7966498248712348620.Spec : Prop :=
  ∀ n, P7966498248712348620.a n = A290917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7966498248712348620.correct : P7966498248712348620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290917] [A290917.P7966498248712348620.f1, A290917.P7966498248712348620.a, A290917.P8941503681162220233.a] [A134512, A134512.P14449246097379148271.a, A291241, A291241.P6020557942906707485.a]

end A290917

/-! ## A290917.P3802523075173283655

`Δ[A291241(2*n)]`
-/

namespace A290917.P3802523075173283655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291241 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290917.P3802523075173283655

namespace A290917

/-- `Δ[A291241(2*n)]` -/
def P3802523075173283655.Spec : Prop :=
  ∀ n, P3802523075173283655.a n = A290917 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3802523075173283655.correct : P3802523075173283655.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A290917] [A290917.P3802523075173283655.f1, A290917.P3802523075173283655.a, A290917.P8941503681162220233.a] [A291241, A291241.P6020557942906707485.a]

end A290917

/-!
# A290918: p-INVERT of the positive integers, where p(S) = (1 - S)^3.

The programs for A290918, the canonical program `A290918.P1824967292509468990` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290918 has offset 0).

The definition of A290918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290918.P1824967292509468990

`ogf((3-15x+25x^2-15x^3+3x^4)/(1-9x+30x^2-45x^3+30x^4-9x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290918

/-- `ogf((3-15x+25x^2-15x^3+3x^4)/(1-9x+30x^2-45x^3+30x^4-9x^5+x^6))` -/
def P1824967292509468990.Spec : Prop :=
  ∀ n, P1824967292509468990.a n = A290918 n

theorem P1824967292509468990.correct : P1824967292509468990.Spec := by
  intro n
  simp only [A290918]

end A290918

/-! ## A290918.P16760480478266966149

`A204533(∑[4+n]+9)`
-/

namespace A290918.P16760480478266966149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204533 (∑ j ∈ Finset.range (n + 1), f1 j + 9)

end

end A290918.P16760480478266966149

namespace A290918

/-- `A204533(∑[4+n]+9)` -/
def P16760480478266966149.Spec : Prop :=
  ∀ n, P16760480478266966149.a n = A290918 n

end A290918

/-!
# A290919: p-INVERT of the positive integers, where p(S) = (1 - S)^4.

The programs for A290919, the canonical program `A290919.P6309939708419622509` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290919 has offset 0).

The definition of A290919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290919.P6309939708419622509

`ogf((4-30x+88x^2-125x^3+88x^4-30x^5+4x^6)/(1-12x+58x^2-144x^3+195x^4-144x^5+58x^6-12x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290919

/-- `ogf((4-30x+88x^2-125x^3+88x^4-30x^5+4x^6)/(1-12x+58x^2-144x^3+195x^4-144x^5+58x^6-12x^7+x^8))` -/
def P6309939708419622509.Spec : Prop :=
  ∀ n, P6309939708419622509.a n = A290919 n

theorem P6309939708419622509.correct : P6309939708419622509.Spec := by
  intro n
  simp only [A290919]

end A290919

/-! ## A290919.P7189526931119628257

`A398762(A167614(n+2))`
-/

namespace A290919.P7189526931119628257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398762 (A167614 (n + 2)).toNat

end

end A290919.P7189526931119628257

namespace A290919

/-- `A398762(A167614(n+2))` -/
def P7189526931119628257.Spec : Prop :=
  ∀ n, P7189526931119628257.a n = A290919 n

end A290919

/-! ## A290919.P18185526587523893197

`A204533(A167499(4+n)-1)`
-/

namespace A290919.P18185526587523893197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204533 (A167499 (4 + n) - 1).toNat

end

end A290919.P18185526587523893197

namespace A290919

/-- `A204533(A167499(4+n)-1)` -/
def P18185526587523893197.Spec : Prop :=
  ∀ n, P18185526587523893197.a n = A290919 n

end A290919

/-!
# A290920: p-INVERT of the positive integers, where p(S) = (1 - S)^5.

The programs for A290920, the canonical program `A290920.P13351039164407051353` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290920 has offset 0).

The definition of A290920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290920.P13351039164407051353

`ogf((5-50x+210x^2-475x^3+621x^4-475x^5+210x^6-50x^7+5x^8)/(1-15x+95x^2-330x^3+685x^4-873x^5+685x^6-330x^7+95x^8-15x^9+x^10))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290920

/-- `ogf((5-50x+210x^2-475x^3+621x^4-475x^5+210x^6-50x^7+5x^8)/(1-15x+95x^2-330x^3+685x^4-873x^5+685x^6-330x^7+95x^8-15x^9+x^10))` -/
def P13351039164407051353.Spec : Prop :=
  ∀ n, P13351039164407051353.a n = A290920 n

theorem P13351039164407051353.correct : P13351039164407051353.Spec := by
  intro n
  simp only [A290920]

end A290920

/-! ## A290920.P3911317549399574294

`A204533(A167499(n+5))`
-/

namespace A290920.P3911317549399574294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204533 (A167499 (n + 5)).toNat

end

end A290920.P3911317549399574294

namespace A290920

/-- `A204533(A167499(n+5))` -/
def P3911317549399574294.Spec : Prop :=
  ∀ n, P3911317549399574294.a n = A290920 n

end A290920

/-!
# A290921: p-INVERT of the positive integers, where p(S) = (1 - S)^6.

The programs for A290921, the canonical program `A290921.P15818627159412460858` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290921 has offset 0).

The definition of A290921 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290921.P15818627159412460858

`A204533(A167499(n+6)+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A290921

/-- `A204533(A167499(n+6)+1)` -/
def P15818627159412460858.Spec : Prop :=
  ∀ n, P15818627159412460858.a n = A290921 n

theorem P15818627159412460858.correct : P15818627159412460858.Spec := by
  intro n
  simp only [A290921]

end A290921

/-!
# A290922: p-INVERT of the positive integers, where p(S) = 1 - S - 2*S^2.

The programs for A290922, the canonical program `A290922.P14360928951178167548` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290922 has offset 0).

The definition of A290922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290922.P109476785498589952

`ogf((1+x^2)/(1-5x+6x^2-5x^3+x^4))`
-/

namespace A290922.P109476785498589952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -5, 6, -5, 1] n

end

end A290922.P109476785498589952

namespace A290922

/-- `ogf((1+x^2)/(1-5x+6x^2-5x^3+x^4))` -/
def P109476785498589952.Spec : Prop :=
  ∀ n, P109476785498589952.a n = A290922 n

/-- Found by the tactic `generating_function`. -/
theorem P109476785498589952.correct : P109476785498589952.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290922, Nat.add_sub_cancel, A290922.P109476785498589952.a, A290922.P14360928951178167548.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290922

/-! ## A290922.P14360928951178167548

`5*a(n-1)-6*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=1, a(1)=5, a(2)=20, a(3)=75`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290922

/-- `5*a(n-1)-6*a(n-2)+5*a(n-3)-a(n-4)` -/
def P14360928951178167548.Spec : Prop :=
  ∀ n, P14360928951178167548.a n = A290922 n

theorem P14360928951178167548.correct : P14360928951178167548.Spec := by
  intro n
  simp only [A290922]

end A290922

/-! ## A290922.P5555979134462936220

`round(4/3*A001353(n+1))`
-/

namespace A290922.P5555979134462936220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 : ℚ) / 3 * (A001353 (n + 1) : ℚ))

end

end A290922.P5555979134462936220

namespace A290922

/-- `round(4/3*A001353(n+1))` -/
def P5555979134462936220.Spec : Prop :=
  ∀ n, P5555979134462936220.a n = A290922 n

end A290922

/-! ## A290922.P9847396993011993121

`round(A001834(n)+A001835(n)/3)`
-/

namespace A290922.P9847396993011993121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001834 n : ℚ) + (A001835 n : ℚ) / 3)

end

end A290922.P9847396993011993121

namespace A290922

/-- `round(A001834(n)+A001835(n)/3)` -/
def P9847396993011993121.Spec : Prop :=
  ∀ n, P9847396993011993121.a n = A290922 n

end A290922

/-! ## A290922.P5931046426710470499

`round(A231896(n+1)/3)`
-/

namespace A290922.P5931046426710470499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A231896 (n + 1) : ℚ) / 3)

end

end A290922.P5931046426710470499

namespace A290922

/-- `round(A231896(n+1)/3)` -/
def P5931046426710470499.Spec : Prop :=
  ∀ n, P5931046426710470499.a n = A290922 n

end A290922

/-! ## A290922.P15803803185563174391

`Δ[Δ[round(A052530(n)/3)]]`
-/

namespace A290922.P15803803185563174391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A052530 n : ℚ) / 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290922.P15803803185563174391

namespace A290922

/-- `Δ[Δ[round(A052530(n)/3)]]` -/
def P15803803185563174391.Spec : Prop :=
  ∀ n, P15803803185563174391.a n = A290922 n

end A290922

/-!
# A290923: p-INVERT of the positive integers, where p(S) = 1 - 2*S - 2*S^2.

The programs for A290923, the canonical program `A290923.P16600829635947254968` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290923 has offset 0).

The definition of A290923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290923.P18305336150527751610

`ogf((2-2x+2x^2)/(1-6x+8x^2-6x^3+x^4))`
-/

namespace A290923.P18305336150527751610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, 2] [1, -6, 8, -6, 1] n

end

end A290923.P18305336150527751610

namespace A290923

/-- `ogf((2-2x+2x^2)/(1-6x+8x^2-6x^3+x^4))` -/
def P18305336150527751610.Spec : Prop :=
  ∀ n, P18305336150527751610.a n = A290923 n

/-- Found by the tactic `generating_function`. -/
theorem P18305336150527751610.correct : P18305336150527751610.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290923, Nat.add_sub_cancel, A290923.P18305336150527751610.a, A290923.P16600829635947254968.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290923

/-! ## A290923.P16600829635947254968

`6*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=2, a(1)=10, a(2)=46, a(3)=208`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290923

/-- `6*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` -/
def P16600829635947254968.Spec : Prop :=
  ∀ n, P16600829635947254968.a n = A290923 n

theorem P16600829635947254968.correct : P16600829635947254968.Spec := by
  intro n
  simp only [A290923]

end A290923

/-! ## A290923.P2590707259964844909

`2*A290924(n)`
-/

namespace A290923.P2590707259964844909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290924 n

end

end A290923.P2590707259964844909

namespace A290923

/-- `2*A290924(n)` -/
def P2590707259964844909.Spec : Prop :=
  ∀ n, P2590707259964844909.a n = A290923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2590707259964844909.correct : P2590707259964844909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290923] [A290923.P2590707259964844909.a, A290923.P16600829635947254968.a] [A290924, A290924.P5661918175419311490.a]

end A290923

/-! ## A290923.P15707258307624216959

`∑{#}[n, C(n, #)*A291383(#)]`
-/

namespace A290923.P15707258307624216959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291383 k

end

end A290923.P15707258307624216959

namespace A290923

/-- `∑{#}[n, C(n, #)*A291383(#)]` -/
def P15707258307624216959.Spec : Prop :=
  ∀ n, P15707258307624216959.a n = A290923 n

end A290923

/-! ## A290923.P14934646085916049890

`A290924(n)+record[A290924(A058207(n))]`
-/

namespace A290923.P14934646085916049890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 (A058207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290923.P14934646085916049890

namespace A290923

/-- `A290924(n)+record[A290924(A058207(n))]` -/
def P14934646085916049890.Spec : Prop :=
  ∀ n, P14934646085916049890.a n = A290923 n

end A290923

/-! ## A290923.P16203607758635353960

`A290924(1-A024000(n))+A290924(n)`
-/

namespace A290923.P16203607758635353960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 (1 - A024000 n).toNat + A290924 n

end

end A290923.P16203607758635353960

namespace A290923

/-- `A290924(1-A024000(n))+A290924(n)` -/
def P16203607758635353960.Spec : Prop :=
  ∀ n, P16203607758635353960.a n = A290923 n

end A290923

/-! ## A290923.P15840112311047363388

`A290924(n)+or(A000007(n), A290924(n))`
-/

namespace A290923.P15840112311047363388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 n + Int.lor (A000007 n) (A290924 n)

end

end A290923.P15840112311047363388

namespace A290923

/-- `A290924(n)+or(A000007(n), A290924(n))` -/
def P15840112311047363388.Spec : Prop :=
  ∀ n, P15840112311047363388.a n = A290923 n

end A290923

/-! ## A290923.P11517425693352948913

`A290924(A000194(n²))+A290924(n)`
-/

namespace A290923.P11517425693352948913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 (A000194 (n ^ 2)).toNat + A290924 n

end

end A290923.P11517425693352948913

namespace A290923

/-- `A290924(A000194(n²))+A290924(n)` -/
def P11517425693352948913.Spec : Prop :=
  ∀ n, P11517425693352948913.a n = A290923 n

end A290923

/-! ## A290923.P15278203778229252089

`A290924(n)+record[A290924(A004197(n))]`
-/

namespace A290923.P15278203778229252089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 (A004197 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290924 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290923.P15278203778229252089

namespace A290923

/-- `A290924(n)+record[A290924(A004197(n))]` -/
def P15278203778229252089.Spec : Prop :=
  ∀ n, P15278203778229252089.a n = A290923 n

end A290923

/-!
# A290924: a(n) = (1/2)*A290923(n).

The programs for A290924, the canonical program `A290924.P5661918175419311490` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290924 has offset 0).

The definition of A290924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290924.P2309524509130956090

`ogf((1-x+x^2)/(1-6x+8x^2-6x^3+x^4))`
-/

namespace A290924.P2309524509130956090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -6, 8, -6, 1] n

end

end A290924.P2309524509130956090

namespace A290924

/-- `ogf((1-x+x^2)/(1-6x+8x^2-6x^3+x^4))` -/
def P2309524509130956090.Spec : Prop :=
  ∀ n, P2309524509130956090.a n = A290924 n

/-- Found by the tactic `generating_function`. -/
theorem P2309524509130956090.correct : P2309524509130956090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290924, Nat.add_sub_cancel, A290924.P2309524509130956090.a, A290924.P5661918175419311490.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290924

/-! ## A290924.P5661918175419311490

`6*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=5, a(2)=23, a(3)=104`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290924

/-- `6*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` -/
def P5661918175419311490.Spec : Prop :=
  ∀ n, P5661918175419311490.a n = A290924 n

theorem P5661918175419311490.correct : P5661918175419311490.Spec := by
  intro n
  simp only [A290924]

end A290924

/-! ## A290924.P1753372382004642522

`1/2*A290923(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A290924.P1753372382004642522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A290923 n : ℚ)

end

end A290924.P1753372382004642522

namespace A290924

/-- `1/2*A290923(n)` -/
def P1753372382004642522.Spec : Prop :=
  ∀ n, P1753372382004642522.a n = (A290924 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1753372382004642522.correct : P1753372382004642522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290924] [A290924.P1753372382004642522.a, A290924.P5661918175419311490.a] [A290923, A290923.P16600829635947254968.a]

end A290924

/-! ## A290924.P8076966414146860775

`A290923(n)/2`
-/

namespace A290924.P8076966414146860775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290923 n : ℚ) / 2

end

end A290924.P8076966414146860775

namespace A290924

/-- `A290923(n)/2` -/
def P8076966414146860775.Spec : Prop :=
  ∀ n, P8076966414146860775.a n = (A290924 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8076966414146860775.correct : P8076966414146860775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290924] [A290924.P8076966414146860775.a, A290924.P5661918175419311490.a] [A290923, A290923.P16600829635947254968.a]

end A290924

/-! ## A290924.P2277039725501999511

`∑{#}[n, C(n, #)*A291384(#)]`
-/

namespace A290924.P2277039725501999511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291384 k

end

end A290924.P2277039725501999511

namespace A290924

/-- `∑{#}[n, C(n, #)*A291384(#)]` -/
def P2277039725501999511.Spec : Prop :=
  ∀ n, P2277039725501999511.a n = A290924 n

end A290924

/-! ## A290924.P2494726158344097881

`record[ratio[A290923(A087509(n))]]`
-/

namespace A290924.P2494726158344097881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290923 (A087509 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290924.P2494726158344097881

namespace A290924

/-- `record[ratio[A290923(A087509(n))]]` -/
def P2494726158344097881.Spec : Prop :=
  ∀ n, P2494726158344097881.a n = (A290924 n : ℚ)

end A290924

/-!
# A290925: p-INVERT of the positive integers, where p(S) = 1 - 3*S - 2*S^2.

The programs for A290925, the canonical program `A290925.P18046416046373262665` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290925 has offset 0).

The definition of A290925 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290925.P12801511884001703973

`ogf((3-4x+3x^2)/(1-7x+10x^2-7x^3+x^4))`
-/

namespace A290925.P12801511884001703973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4, 3] [1, -7, 10, -7, 1] n

end

end A290925.P12801511884001703973

namespace A290925

/-- `ogf((3-4x+3x^2)/(1-7x+10x^2-7x^3+x^4))` -/
def P12801511884001703973.Spec : Prop :=
  ∀ n, P12801511884001703973.a n = A290925 n

/-- Found by the tactic `generating_function`. -/
theorem P12801511884001703973.correct : P12801511884001703973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290925, Nat.add_sub_cancel, A290925.P12801511884001703973.a, A290925.P18046416046373262665.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290925

/-! ## A290925.P18046416046373262665

`7*a(n-1)-10*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=3, a(1)=17, a(2)=92, a(3)=495`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290925

/-- `7*a(n-1)-10*a(n-2)+7*a(n-3)-a(n-4)` -/
def P18046416046373262665.Spec : Prop :=
  ∀ n, P18046416046373262665.a n = A290925 n

theorem P18046416046373262665.correct : P18046416046373262665.Spec := by
  intro n
  simp only [A290925]

end A290925

/-!
# A290926: p-INVERT of the positive integers, where p(S) = (1 - S^2)^2.

The programs for A290926, the canonical program `A290926.P2011621308565921920` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290926 has offset 0).

The definition of A290926 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290926.P2011621308565921920

`ogf((2x-8x^2+11x^3-8x^4+2x^5)/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290926

/-- `ogf((2x-8x^2+11x^3-8x^4+2x^5)/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))` -/
def P2011621308565921920.Spec : Prop :=
  ∀ n, P2011621308565921920.a n = A290926 n

theorem P2011621308565921920.correct : P2011621308565921920.Spec := by
  intro n
  simp only [A290926]

end A290926

/-! ## A290926.P14875234713085177128

`A344420(A313866(3^n))+A290890(n)`
-/

namespace A290926.P14875234713085177128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (A313866 (3 ^ n)).toNat + A290890 n

end

end A290926.P14875234713085177128

namespace A290926

/-- `A344420(A313866(3^n))+A290890(n)` -/
def P14875234713085177128.Spec : Prop :=
  ∀ n, P14875234713085177128.a n = A290926 n

end A290926

/-! ## A290926.P14076500259175983136

`A164089(A016064(n))+A290890(n)+n`
-/

namespace A290926.P14076500259175983136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 (A016064 n).toNat + (A290890 n + (n : ℤ))

end

end A290926.P14076500259175983136

namespace A290926

/-- `A164089(A016064(n))+A290890(n)+n` -/
def P14076500259175983136.Spec : Prop :=
  ∀ n, P14076500259175983136.a n = A290926 n

end A290926

/-!
# A290927: p-INVERT of the positive integers, where p(S) = (1 - S^2)^3.

The programs for A290927, the canonical program `A290927.P11782346467334555578` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290927 has offset 0).

The definition of A290927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290927.P11782346467334555578

`ogf((3x-24x^2+81x^3-156x^4+193x^5-156x^6+81x^7-24x^8+3x^9)/(1-12x+63x^2-196x^3+414x^4-636x^5+731x^6-636x^7+414x^8-196x^9+63x^10-12x^11+x^12))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290927

/-- `ogf((3x-24x^2+81x^3-156x^4+193x^5-156x^6+81x^7-24x^8+3x^9)/(1-12x+63x^2-196x^3+414x^4-636x^5+731x^6-636x^7+414x^8-196x^9+63x^10-12x^11+x^12))` -/
def P11782346467334555578.Spec : Prop :=
  ∀ n, P11782346467334555578.a n = A290927 n

theorem P11782346467334555578.correct : P11782346467334555578.Spec := by
  intro n
  simp only [A290927]

end A290927

/-! ## A290927.P12264172729287406897

`A123621(A210448(n)+A052905(n))`
-/

namespace A290927.P12264172729287406897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123621 (A210448 n + A052905 n).toNat

end

end A290927.P12264172729287406897

namespace A290927

/-- `A123621(A210448(n)+A052905(n))` -/
def P12264172729287406897.Spec : Prop :=
  ∀ n, P12264172729287406897.a n = A290927 n

end A290927

/-!
# A290928: p-INVERT of the positive integers, where p(S) = (1 - S^3)^2.

The programs for A290928, the canonical program `A290928.P6937301836046478198` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290928 has offset 0).

The definition of A290928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290928.P6937301836046478198

`ogf((2x^2-12x^3+30x^4-41x^5+30x^6-12x^7+2x^8)/(1-12x+66x^2-222x^3+507x^4-822x^5+965x^6-822x^7+507x^8-222x^9+66x^10-12x^11+x^12))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290928

/-- `ogf((2x^2-12x^3+30x^4-41x^5+30x^6-12x^7+2x^8)/(1-12x+66x^2-222x^3+507x^4-822x^5+965x^6-822x^7+507x^8-222x^9+66x^10-12x^11+x^12))` -/
def P6937301836046478198.Spec : Prop :=
  ∀ n, P6937301836046478198.a n = A290928 n

theorem P6937301836046478198.correct : P6937301836046478198.Spec := by
  intro n
  simp only [A290928]

end A290928

/-! ## A290928.P5223133870054650640

`A342498(∑[floor(5*n/2)])-A074645(n+1)`
-/

namespace A290928.P5223133870054650640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * ((n : ℚ) / 2)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342498 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A074645 (n + 1)

end

end A290928.P5223133870054650640

namespace A290928

/-- `A342498(∑[floor(5*n/2)])-A074645(n+1)` -/
def P5223133870054650640.Spec : Prop :=
  ∀ n, P5223133870054650640.a n = A290928 n

end A290928

/-!
# A290929: p-INVERT of the positive integers, where p(S) = (1 - S)(1 - S^2).

The programs for A290929, the canonical program `A290929.P1744597737651927779` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290929 has offset 0).

The definition of A290929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290929.P1744597737651927779

`ogf((1-3x+3x^2-3x^3+x^4)/(1-7x+18x^2-23x^3+18x^4-7x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290929

/-- `ogf((1-3x+3x^2-3x^3+x^4)/(1-7x+18x^2-23x^3+18x^4-7x^5+x^6))` -/
def P1744597737651927779.Spec : Prop :=
  ∀ n, P1744597737651927779.a n = A290929 n

theorem P1744597737651927779.correct : P1744597737651927779.Spec := by
  intro n
  simp only [A290929]

end A290929

/-! ## A290929.P3196559807862448735

`∑{#}[n, C(n, #)*A291408(#)]`
-/

namespace A290929.P3196559807862448735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291408 k

end

end A290929.P3196559807862448735

namespace A290929

/-- `∑{#}[n, C(n, #)*A291408(#)]` -/
def P3196559807862448735.Spec : Prop :=
  ∀ n, P3196559807862448735.a n = A290929 n

end A290929

/-! ## A290929.P14096020846007279230

`(A290917(n)+A290890(n))/2`
-/

namespace A290929.P14096020846007279230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290917 n + A290890 n : ℚ) / 2

end

end A290929.P14096020846007279230

namespace A290929

/-- `(A290917(n)+A290890(n))/2` -/
def P14096020846007279230.Spec : Prop :=
  ∀ n, P14096020846007279230.a n = (A290929 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14096020846007279230.correct : P14096020846007279230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290929, Nat.add_sub_cancel, A290929.P14096020846007279230.a, A290929.P1744597737651927779.a, A290890, A290890.P16246134009341233150.a, A290917, A290917.P8941503681162220233.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 3, -3, 1] [1, -7, 18, -23, 18, -7, 1] [1] [1, -7, 18, -23, 18, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290929

/-! ## A290929.P13845708916394001297

`(A290917(n)+abs(A113067(n)))/2`
-/

namespace A290929.P13845708916394001297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290917 n + |A113067 n| : ℚ) / 2

end

end A290929.P13845708916394001297

namespace A290929

/-- `(A290917(n)+abs(A113067(n)))/2` -/
def P13845708916394001297.Spec : Prop :=
  ∀ n, P13845708916394001297.a n = (A290929 n : ℚ)

end A290929

/-! ## A290929.P3606811452903635379

`(A290917(n)+Δ[A109961(n)])/2`
-/

namespace A290929.P3606811452903635379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109961 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290917 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A290929.P3606811452903635379

namespace A290929

/-- `(A290917(n)+Δ[A109961(n)])/2` -/
def P3606811452903635379.Spec : Prop :=
  ∀ n, P3606811452903635379.a n = (A290929 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3606811452903635379.correct : P3606811452903635379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290929, Nat.add_sub_cancel, A290929.P3606811452903635379.f1, A290929.P3606811452903635379.a, A290929.P1744597737651927779.a, A109961, A109961.P7477932696457521424.a, A290917, A290917.P8941503681162220233.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 3, -3, 1] [1, -7, 18, -23, 18, -7, 1] [1] [1, -7, 18, -23, 18, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -3, 1] [1, -7, 18, -23, 18, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -3, 1] [1, -7, 18, -23, 18, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290929

/-!
# A290930: p-INVERT of the positive integers, where p(S) = (1 - S^2)(1 - 2*S^2).

The programs for A290930, the canonical program `A290930.P9902583415751597470` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290930 has offset 0).

The definition of A290930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290930.P9902583415751597470

`ogf((3x-12x^2+16x^3-12x^4+3x^5)/(1-8x+25x^2-44x^3+54x^4-44x^5+25x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290930

/-- `ogf((3x-12x^2+16x^3-12x^4+3x^5)/(1-8x+25x^2-44x^3+54x^4-44x^5+25x^6-8x^7+x^8))` -/
def P9902583415751597470.Spec : Prop :=
  ∀ n, P9902583415751597470.a n = A290930 n

theorem P9902583415751597470.correct : P9902583415751597470.Spec := by
  intro n
  simp only [A290930]

end A290930

/-! ## A290930.P2559548672273861222

`2*A290904(n)-A290890(n)`
-/

namespace A290930.P2559548672273861222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290904 n - A290890 n

end

end A290930.P2559548672273861222

namespace A290930

/-- `2*A290904(n)-A290890(n)` -/
def P2559548672273861222.Spec : Prop :=
  ∀ n, P2559548672273861222.a n = A290930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2559548672273861222.correct : P2559548672273861222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290930, Nat.add_sub_cancel, A290930.P2559548672273861222.a, A290930.P9902583415751597470.a, A290890, A290890.P16246134009341233150.a, A290904, A290904.P18029781564949784604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 3, -12, 16, -12, 3] [1, -8, 25, -44, 54, -44, 25, -8, 1] [1] [1, -8, 25, -44, 54, -44, 25, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290930

/-! ## A290930.P2859469230385066780

`4*A290905(n)-A290890(n)`
-/

namespace A290930.P2859469230385066780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A290905 n - A290890 n

end

end A290930.P2859469230385066780

namespace A290930

/-- `4*A290905(n)-A290890(n)` -/
def P2859469230385066780.Spec : Prop :=
  ∀ n, P2859469230385066780.a n = A290930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2859469230385066780.correct : P2859469230385066780.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290930, Nat.add_sub_cancel, A290930.P2859469230385066780.a, A290930.P9902583415751597470.a, A290890, A290890.P16246134009341233150.a, A290905, A290905.P11690926243406987813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 3, -12, 16, -12, 3] [1, -8, 25, -44, 54, -44, 25, -8, 1] [1] [1, -8, 25, -44, 54, -44, 25, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290930

/-! ## A290930.P10425671457378008073

`2*A290904(n)-abs(A113067(n))`
-/

namespace A290930.P10425671457378008073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290904 n - |A113067 n|

end

end A290930.P10425671457378008073

namespace A290930

/-- `2*A290904(n)-abs(A113067(n))` -/
def P10425671457378008073.Spec : Prop :=
  ∀ n, P10425671457378008073.a n = A290930 n

end A290930

/-! ## A290930.P17257317308516584354

`2*A290904(n)-Δ[A109961(n)]`
-/

namespace A290930.P17257317308516584354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109961 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290904 n - (f1 (n + 1) - f1 n)

end

end A290930.P17257317308516584354

namespace A290930

/-- `2*A290904(n)-Δ[A109961(n)]` -/
def P17257317308516584354.Spec : Prop :=
  ∀ n, P17257317308516584354.a n = A290930 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17257317308516584354.correct : P17257317308516584354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290930, Nat.add_sub_cancel, A290930.P17257317308516584354.f1, A290930.P17257317308516584354.a, A290930.P9902583415751597470.a, A109961, A109961.P7477932696457521424.a, A290904, A290904.P18029781564949784604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 3, -12, 16, -12, 3] [1, -8, 25, -44, 54, -44, 25, -8, 1] [1] [1, -8, 25, -44, 54, -44, 25, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -4, 4, -4, 1] [1, -8, 25, -44, 54, -44, 25, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -4, 4, -4, 1] [1, -8, 25, -44, 54, -44, 25, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290930

/-!
# A290932: Sum of the LCM of cycle lengths over all endofunctions on [n].

The programs for A290932, there is no canonical definition to state claims against.
-/

/-! ## A290932.P5562430254971785590

`or(A046523(A005121(n+1)), A208248(n))`
-/

namespace A290932.P5562430254971785590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A046523 (A005121 (n + 1)).toNat) (A208248 n)

end

end A290932.P5562430254971785590

/-!
# A290934: a(n) equals the sum of the squares of the digits of A254958(n).

The programs for A290934, the canonical program `A290934.P7844650450766636919` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290934 has offset 1).

The definition of A290934 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290934.P7844650450766636919

`∑{digits}[A254958(n+1), #²]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A290934

/-- `∑{digits}[A254958(n+1), #²]` -/
def P7844650450766636919.Spec : Prop :=
  ∀ n, (P7844650450766636919.a n : ℤ) = A290934 (n + 1)

theorem P7844650450766636919.correct : P7844650450766636919.Spec := by
  intro n
  simp only [A290934, Nat.add_sub_cancel]

end A290934

/-! ## A290934.P4364998119473549907

`∑{digits}[∩[A052382(n+1), A175396(n+1)], #²]`
-/

namespace A290934.P4364998119473549907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175396 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ 2).sum

end

end A290934.P4364998119473549907

namespace A290934

/-- `∑{digits}[∩[A052382(n+1), A175396(n+1)], #²]` -/
def P4364998119473549907.Spec : Prop :=
  ∀ n, (P4364998119473549907.a n : ℤ) = A290934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364998119473549907.correct : P4364998119473549907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290934] [A290934.P4364998119473549907.f2, A290934.P4364998119473549907.f3, A290934.P4364998119473549907.f1, A290934.P4364998119473549907.a, A290934.P7844650450766636919.f1, A290934.P7844650450766636919.a] [A052382, A052382.P13019725597381148511.f1, A052382.P13019725597381148511.f2, A052382.P13019725597381148511.a, A175396, A175396.P3615558224982143830.f1, A175396.P3615558224982143830.f2, A175396.P3615558224982143830.a, A254958, A254958.P15726477760308022044.f1, A254958.P15726477760308022044.f2, A254958.P15726477760308022044.a, A003132, A003132.P15693766495744030229.f1, A003132.P15693766495744030229.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a]

end A290934

/-! ## A290934.P9440946187071669824

`A003132(A254958(1+n))`
-/

namespace A290934.P9440946187071669824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A254958 (1 + n)).toNat

end

end A290934.P9440946187071669824

namespace A290934

/-- `A003132(A254958(1+n))` -/
def P9440946187071669824.Spec : Prop :=
  ∀ n, P9440946187071669824.a n = A290934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9440946187071669824.correct : P9440946187071669824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290934] [A290934.P9440946187071669824.a, A290934.P7844650450766636919.f1, A290934.P7844650450766636919.a] [A003132, A003132.P15693766495744030229.f1, A003132.P15693766495744030229.a, A254958, A254958.P15726477760308022044.f1, A254958.P15726477760308022044.f2, A254958.P15726477760308022044.a, A052382, A052382.P13019725597381148511.f1, A052382.P13019725597381148511.f2, A052382.P13019725597381148511.a, A175396, A175396.P3615558224982143830.f1, A175396.P3615558224982143830.f2, A175396.P3615558224982143830.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a]

end A290934

/-!
# A290935: Number of ways to write 2*n+1 as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such that p = x^2 + 3*y^2 + 5*z^2 + 7*w^2 and p - 2 are twin prime.

The programs for A290935, there is no canonical definition to state claims against.
-/

/-! ## A290935.P16598508959413968395

`A326130(A174642(n+1)+A000041(3*(n+1)))`
-/

namespace A290935.P16598508959413968395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326130 (A174642 (n + 1) + A000041 (3 * (n + 1))).toNat

end

end A290935.P16598508959413968395

/-! ## A290935.P11959251488552183864

`A374629(A000978(n+1)+char[∏{p}[n, #]-1])`
-/

namespace A290935.P11959251488552183864
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374629 (A000978 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A290935.P11959251488552183864

/-! ## A290935.P8841600274988876450

`A306737(or(A024450(n+1), A132333(n)))`
-/

namespace A290935.P8841600274988876450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306737 (Int.lor (A024450 (n + 1)) (A132333 n)).toNat

end

end A290935.P8841600274988876450

/-! ## A290935.P16074929778825104850

`A001222(A267974(n+1)+A033264(n+1))`
-/

namespace A290935.P16074929778825104850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A267974 (n + 1) + A033264 (n + 1)).toNat

end

end A290935.P16074929778825104850

/-! ## A290935.P18424325716254519156

`gcd(A051827(A051850(n+3)), A051861(n+1))`
-/

namespace A290935.P18424325716254519156
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051827 (A051850 (n + 3)).toNat) (A051861 (n + 1))

end

end A290935.P18424325716254519156

/-!
# A290938: Number of dominating sets in the n-gear graph.

The programs for A290938, the canonical program `A290938.P681804721216995992` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290938 has offset 1).

The definition of A290938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290938.P681804721216995992

`ogf((5-12x-18x^2-4x^3+5x^4+8x^5)/(1-7x+12x^2+2x^3-3x^4-3x^5-2x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290938

/-- `ogf((5-12x-18x^2-4x^3+5x^4+8x^5)/(1-7x+12x^2+2x^3-3x^4-3x^5-2x^6))` -/
def P681804721216995992.Spec : Prop :=
  ∀ n, P681804721216995992.a n = A290938 (n + 1)

theorem P681804721216995992.correct : P681804721216995992.Spec := by
  intro n
  simp only [A290938, Nat.add_sub_cancel]

end A290938

/-!
# A290939: Number of 5-cycles in the n-triangular graph.

The programs for A290939, the canonical program `A290939.P4414167975542674585` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290939 has offset 2).

The definition of A290939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290939.P50496757305395802

`ogf((24x^2+144x^3-96x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A290939.P50496757305395802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 24, 144, -96] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A290939.P50496757305395802

namespace A290939

/-- `ogf((24x^2+144x^3-96x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P50496757305395802.Spec : Prop :=
  ∀ n, P50496757305395802.a n = A290939 (n + 2)

end A290939

/-! ## A290939.P4414167975542674585

`12/5*C(n+2, 4)*((n+2)²+7*(n+2)-34)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290939

/-- `12/5*C(n+2, 4)*((n+2)²+7*(n+2)-34)` -/
def P4414167975542674585.Spec : Prop :=
  ∀ n, P4414167975542674585.a n = (A290939 (n + 2) : ℚ)

end A290939

/-!
# A290940: Number of 6-cycles in the n-triangular graph.

The programs for A290940, the canonical program `A290940.P15104280175378170632` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290940 has offset 2).

The definition of A290940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290940.P15104280175378170632

`2*C(n+2, 4)*((n+2)^3+27*(n+2)²-220*(n+2)+392)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290940

/-- `2*C(n+2, 4)*((n+2)^3+27*(n+2)²-220*(n+2)+392)` -/
def P15104280175378170632.Spec : Prop :=
  ∀ n, P15104280175378170632.a n = A290940 (n + 2)

theorem P15104280175378170632.correct : P15104280175378170632.Spec := by
  intro n
  simp only [A290940, Nat.add_sub_cancel]

end A290940

/-!
# A290942: Number of partitions of n into distinct generalized pentagonal numbers (A001318).

The programs for A290942, there is no canonical definition to state claims against.
-/

/-! ## A290942.P15177306692441081122

`A303907(A008585(n))-A335520(A264762(n+1))`
-/

namespace A290942.P15177306692441081122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303907 (A008585 n).toNat - A335520 (A264762 (n + 1)).toNat

end

end A290942.P15177306692441081122

/-!
# A290943: Number of ways to write n as an ordered sum of 3 generalized pentagonal numbers (A001318).

The programs for A290943, there is no canonical definition to state claims against.
-/

/-! ## A290943.P8722468409080858678

`A245669(8*n+1)`
-/

namespace A290943.P8722468409080858678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245669 (8 * n + 1)

end

end A290943.P8722468409080858678

/-! ## A290943.P8714587334232505053

`A298932(12*n+1)`
-/

namespace A290943.P8714587334232505053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298932 (12 * n + 1)

end

end A290943.P8714587334232505053

/-! ## A290943.P756688221143970706

`A298931(A008585(1+6*n+6*n))`
-/

namespace A290943.P756688221143970706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298931 (A008585 (1 + 6 * n + 6 * n)).toNat

end

end A290943.P756688221143970706

/-! ## A290943.P13833549112684069989

`A005885(A158057(n))`
-/

namespace A290943.P13833549112684069989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005885 (A158057 n).toNat

end

end A290943.P13833549112684069989

/-! ## A290943.P5589779248685957368

`A045827(9*A017077(n))`
-/

namespace A290943.P5589779248685957368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045827 (9 * A017077 n).toNat

end

end A290943.P5589779248685957368

/-!
# A290944: Primes p such that sum of digits of p^3 is a perfect square.

The programs for A290944, there is no canonical definition to state claims against.
-/

/-! ## A290944.P6843026729840077528

`p?[A290843(n+1)%A052279(4*n+2)]`
-/

namespace A290944.P6843026729840077528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290843 (n + 1)) (A052279 (4 * n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290944.P6843026729840077528

/-! ## A290944.P7663345212217561702

`p?[A330396(p?[A237525(n+1)])]`
-/

namespace A290944.P7663345212217561702
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237525 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330396 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290944.P7663345212217561702

/-! ## A290944.P5354869484000326678

`p?[A014963(n+2)*A237525(n+1)]`
-/

namespace A290944.P5354869484000326678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2) * A237525 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290944.P5354869484000326678

/-!
# A290945: Triangular Carmichael numbers.

The programs for A290945, there is no canonical definition to state claims against.
-/

/-! ## A290945.P5114756074103542970

`∩[A002997(n+1), A293622(n+1)]`
-/

namespace A290945.P5114756074103542970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290945.P5114756074103542970

/-! ## A290945.P14304086336534120090

`∩[A087442(n+1), A293622(n+1)]`
-/

namespace A290945.P14304086336534120090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290945.P14304086336534120090

/-! ## A290945.P14186109582836725245

`∩[A080062(n+1), A293622(n+1)]`
-/

namespace A290945.P14186109582836725245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290945.P14186109582836725245

/-! ## A290945.P15176178451487382496

`∩[A002997(n+1), A014493(n+1)]`
-/

namespace A290945.P15176178451487382496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290945.P15176178451487382496

/-! ## A290945.P14282680643652901877

`∩[A002997(n+1), C(A120944(n+1), 2)]`
-/

namespace A290945.P14282680643652901877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A120944 (n + 1)).toNat 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A290945.P14282680643652901877

/-!
# A290947: Primes p1 > 3, such that p2 = 3p1-2 and p3 = (p1*p2+1)/2 are also primes, so p1*p2*p3 is a triangular 3-Carmichael number.

The programs for A290947, there is no canonical definition to state claims against.
-/

/-! ## A290947.P14124677628265542941

`A088513(record[A260148(n)])`
-/

namespace A290947.P14124677628265542941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260148 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088513 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A290947.P14124677628265542941

/-! ## A290947.P9780302831486993538

`A092789(A153443(n+1))`
-/

namespace A290947.P9780302831486993538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092789 (A153443 (n + 1)).toNat

end

end A290947.P9780302831486993538

/-!
# A290948: Numbers not in any sequence defined by a recurrence b(n) = 3*b(n-1) + b(n-2) having initial values b(0), b(1) in {0 ... 9}.

The programs for A290948, there is no canonical definition to state claims against.
-/

/-! ## A290948.P3140607034964855984

`A098760(A257591(n+1)+5)`
-/

namespace A290948.P3140607034964855984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098760 (A257591 (n + 1) + 5).toNat

end

end A290948.P3140607034964855984

/-! ## A290948.P6077399785409949310

`A325282(A093043(n))+A134496(n+1)`
-/

namespace A290948.P6077399785409949310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325282 (A093043 n).toNat + A134496 (n + 1)

end

end A290948.P6077399785409949310

/-!
# A290950: Positive integers whose digits are in increasing order and whose successive digits differ by exactly 2.

The programs for A290950, there is no canonical definition to state claims against.
-/

/-! ## A290950.P15856477969076458861

`∩[A009993(n+1), A033088(n+1)]`
-/

namespace A290950.P15856477969076458861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290950.P15856477969076458861

/-! ## A290950.P66730471507742920

`∩[A009994(n+1), A033088(n+1)]`
-/

namespace A290950.P66730471507742920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290950.P66730471507742920

/-! ## A290950.P7589958161008088864

`record[A180410(A033088(n+1))]`
-/

namespace A290950.P7589958161008088864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180410 (A033088 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290950.P7589958161008088864

/-! ## A290950.P14344409416338484221

`record[A004086(A290951(n+1))]`
-/

namespace A290950.P14344409416338484221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A290951 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290950.P14344409416338484221

/-! ## A290950.P5816923396894572616

`record[A004185(A290951(A025783(n)))]`
-/

namespace A290950.P5816923396894572616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (A290951 (A025783 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290950.P5816923396894572616

/-!
# A290951: Positive integers with digits in decreasing order that differ by 2.

The programs for A290951, there is no canonical definition to state claims against.
-/

/-! ## A290951.P15792676546568604180

`∩[A009995(n+1), A033088(n+1)]`
-/

namespace A290951.P15792676546568604180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290951.P15792676546568604180

/-! ## A290951.P12145452442748878476

`∩[A009996(n+1), A033088(n+1)]`
-/

namespace A290951.P12145452442748878476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290951.P12145452442748878476

/-! ## A290951.P7269234637648983864

`∩[A033088(n+1), A308393(n+1)]`
-/

namespace A290951.P7269234637648983864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A290951.P7269234637648983864

/-! ## A290951.P9746078351217306888

`eq[n%11, A072139(n)]`
-/

namespace A290951.P9746078351217306888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072139 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A290951.P9746078351217306888

/-! ## A290951.P13535080384322613062

`A262557(A101440(n+1))`
-/

namespace A290951.P13535080384322613062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262557 (A101440 (n + 1)).toNat

end

end A290951.P13535080384322613062

/-!
# A290952: Multi de Bruijn Sequences: Number of ways to arrange 2^(n+1) binary digits in a circle so that every length n binary string occurs exactly twice.

The programs for A290952, the canonical program `A290952.P8594250290090359341` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290952 has offset 1).

The definition of A290952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290952.P8594250290090359341

`(6^2^n+2^2^n)/2^(n+2)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290952

/-- `(6^2^n+2^2^n)/2^(n+2)` -/
def P8594250290090359341.Spec : Prop :=
  ∀ n, P8594250290090359341.a n = (A290952 (n + 1) : ℚ)

end A290952

/-! ## A290952.P9044374090013933305

`A000079(A000295(n))*A007051(A000079(n))`
-/

namespace A290952.P9044374090013933305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000295 n).toNat * A007051 (A000079 n).toNat

end

end A290952.P9044374090013933305

namespace A290952

/-- `A000079(A000295(n))*A007051(A000079(n))` -/
def P9044374090013933305.Spec : Prop :=
  ∀ n, P9044374090013933305.a n = A290952 (n + 1)

end A290952

/-!
# A290953: The number of permutations in S_n for which the number of reduced words is maximized with respect to the numbers of braid and commutation classes: |R(w)| = |B(w)| * |C(w)|.

The programs for A290953, there is no canonical definition to state claims against.
-/

/-! ## A290953.P16713632750336353554

`∑[abs(Δ[(4-6/(n+1))*a(n-1)])]+n` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A290953.P16713632750336353554
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 2] fun n f2 =>
  (4 - 6 / (n + 1 : ℚ)) * f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℚ)

end

end A290953.P16713632750336353554

/-! ## A290953.P12313805104411624832

`comp[2*(n+1)]+∏[2*(2*n+1)/(n+2)]-n`
-/

namespace A290953.P12313805104411624832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((2 * n + 1 : ℚ) / (n + 2 : ℚ))

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) + (∏ j ∈ Finset.range (n + 1), f2 j - (n : ℚ))

end

end A290953.P12313805104411624832

/-! ## A290953.P13110854822252780779

`record[abs(A120304(n)+n)]`
-/

namespace A290953.P13110854822252780779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A120304 n + (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290953.P13110854822252780779

/-! ## A290953.P12337243372108429943

`∑[A000245(n-char[1])+1]`
-/

namespace A290953.P12337243372108429943
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n - (if ∃ j, f2 j = n then 1 else 0)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290953.P12337243372108429943

/-! ## A290953.P12367016825943399433

`record[abs(2-(A000108(n)+n))]`
-/

namespace A290953.P12367016825943399433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A000108 n + (n : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290953.P12367016825943399433

/-!
# A290954: The number of permutations in S_n for which the number of reduced words is minimized with respect to the numbers of braid and commutation classes: |R(w)| = |B(w)| + |C(w)| - 1.

The programs for A290954, there is no canonical definition to state claims against.
-/

/-! ## A290954.P6446996167630166841

`A018042(n)-A004198(A004987(n))`
-/

namespace A290954.P6446996167630166841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n - A004198 (A004987 n).toNat

end

end A290954.P6446996167630166841

/-! ## A290954.P13398427761525475522

`A324748(3*n+2)+A324701(A000293(n))`
-/

namespace A290954.P13398427761525475522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324748 (3 * n + 2) + A324701 (A000293 n).toNat

end

end A290954.P13398427761525475522

/-!
# A290957: G.f. A(x) satisfies: A( 2*A(x)^2 - 4*A(x)^3 ) = 2*x^2 + 4*x^3.

The programs for A290957, there is no canonical definition to state claims against.
-/

/-! ## A290957.P15843696425516551312

`A193909(A027375(n))`
-/

namespace A290957.P15843696425516551312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193909 (A027375 n).toNat

end

end A290957.P15843696425516551312

/-! ## A290957.P6933702737526240771

`A002372(A215882(n)+2)`
-/

namespace A290957.P6933702737526240771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002372 (A215882 n + 2).toNat

end

end A290957.P6933702737526240771

/-!
# A290959: Matrix rank of the number of dots in the pairwise intersections of Ferrers diagrams.

The programs for A290959, there is no canonical definition to state claims against.
-/

/-! ## A290959.P6602534327720238251

`∑[∏{e}[C(3, n)-(n+1), #+1]]`
-/

namespace A290959.P6602534327720238251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 3 n : ℤ) - (n + 1 : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, (Nat.factorization (f2 n).natAbs p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290959.P6602534327720238251

/-! ## A290959.P6545578213474461946

`record[A135539(n+1)+T(n-1,k)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A290959.P6545578213474461946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  A135539 (n + 1) + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A290959.P6545578213474461946

/-! ## A290959.P6878439756640201983

`∑[xor(C(3, n), A000005(n+1))]+1`
-/

namespace A290959.P6878439756640201983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Nat.choose 3 n : ℤ) (A000005 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A290959.P6878439756640201983

/-! ## A290959.P175993182197191232

`Δ[A006218(n)]+a(n-1)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5`
-/

namespace A290959.P175993182197191232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 5] fun n a =>
  f1 (n + 1) - f1 n + a (n - 1)

end

end A290959.P175993182197191232

/-! ## A290959.P17385981343476112613

`∑[A000005(a(and(1, n))+n)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A290959.P17385981343476112613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n f1 =>
  A000005 (f1 (Nat.land 1 n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290959.P17385981343476112613

/-!
# A290960: Numbers k such that A276976(k) > A270096(k).

The programs for A290960, there is no canonical definition to state claims against.
-/

/-! ## A290960.P16339847220814822712

`lt[A270096(n+1), A276976(n+1)]+1`
-/

namespace A290960.P16339847220814822712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276976 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A290960.P16339847220814822712

/-! ## A290960.P16355126973686127121

`and(A068700(A281831(n+1)), A271269(n+5))`
-/

namespace A290960.P16355126973686127121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A068700 (A281831 (n + 1)).toNat) (A271269 (n + 5))

end

end A290960.P16355126973686127121

/-! ## A290960.P14446414953390163085

`A298036(2*n+1)-A046109(A023094(n+3))`
-/

namespace A290960.P14446414953390163085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298036 (2 * n + 1) - A046109 (A023094 (n + 3)).toNat

end

end A290960.P14446414953390163085

/-!
# A290961: Number of endofunctions on [n] such that the LCM of their cycle lengths equals n.

The programs for A290961, there is no canonical definition to state claims against.
-/

/-! ## A290961.P14187350939580178354

`A222029(∑[A000793(n)]+n)`
-/

namespace A290961.P14187350939580178354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222029 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A290961.P14187350939580178354

/-! ## A290961.P3033597746779169093

`lcm(n!, A318882(n!))`
-/

namespace A290961.P3033597746779169093
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial n : ℤ) (A318882 (Nat.factorial n))

end

end A290961.P3033597746779169093

/-! ## A290961.P3610756823747321325

`n!*A325634(n!+1)`
-/

namespace A290961.P3610756823747321325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A325634 (Nat.factorial n + 1)

end

end A290961.P3610756823747321325

/-! ## A290961.P15646416867375954246

`n!*A109010(A097551(n))`
-/

namespace A290961.P15646416867375954246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A109010 (A097551 n).toNat

end

end A290961.P15646416867375954246

/-! ## A290961.P4916457442498005349

`gcd(A174253(n), A383145(n))*n!`
-/

namespace A290961.P4916457442498005349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A174253 n) (A383145 n) * Nat.factorial n

end

end A290961.P4916457442498005349

/-!
# A290963: Primes p such that sum of digits of p^3 is semiprime.

The programs for A290963, there is no canonical definition to state claims against.
-/

/-! ## A290963.P13844392352658907196

`p?[eq[A070100(n+1), A099362(n+1)]]`
-/

namespace A290963.P13844392352658907196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070100 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099362 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A290963.P13844392352658907196

/-! ## A290963.P5947615119220340146

`A000040(lt[A339030(2*(n+1)), A008327(3*n+1)])`
-/

namespace A290963.P5947615119220340146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339030 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008327 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A290963.P5947615119220340146

/-!
# A290965: Let n = p1^e1*...*pj^ej*...*pm^em be the prime factorization of n > 1, with the primes in increasing order and ej > 0. If for some j < m the sum p1^2 + ... + pj^2 > p(j+1), then n is in the sequence.

The programs for A290965, there is no canonical definition to state claims against.
-/

/-! ## A290965.P3320495971769621440

`∪[A000977(n+1), A397805(n+1)]`
-/

namespace A290965.P3320495971769621440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A290965.P3320495971769621440

/-! ## A290965.P9798817162080578245

`∪[A033992(n+1), A397805(n+1)]`
-/

namespace A290965.P9798817162080578245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A290965.P9798817162080578245

/-! ## A290965.P16072609008461129824

`∪[A349794(n+1), A397805(n+1)]`
-/

namespace A290965.P16072609008461129824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A290965.P16072609008461129824

/-! ## A290965.P354317022632500204

`lt[A111089(n+1), A293810(n+1)²]+1`
-/

namespace A290965.P354317022632500204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293810 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A290965.P354317022632500204

/-! ## A290965.P6806314004196517543

`A065475(lt[A111089(n+1), A293810(n+1)²])`
-/

namespace A290965.P6806314004196517543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293810 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A290965.P6806314004196517543

/-!
# A290966: The number of convex layers in an n X n grid of points.

The programs for A290966, there is no canonical definition to state claims against.
-/

/-! ## A290966.P8422206879552988981

`∑[floor(log(A336173(3*n+1)))]`
-/

namespace A290966.P8422206879552988981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A336173 (3 * n + 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290966.P8422206879552988981

/-! ## A290966.P1709756744005324506

`char[2*n]+A105564(A008805(n))+n`
-/

namespace A290966.P1709756744005324506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A105564 (A008805 n).toNat + (n : ℤ))

end

end A290966.P1709756744005324506

/-! ## A290966.P3763849362360194995

`A109613(n)+A105564(A008805(n))`
-/

namespace A290966.P3763849362360194995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n + A105564 (A008805 n).toNat

end

end A290966.P3763849362360194995

/-! ## A290966.P3442532674642762140

`A105564(A008805(n))+A004525(2*n+1)`
-/

namespace A290966.P3442532674642762140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105564 (A008805 n).toNat + A004525 (2 * n + 1)

end

end A290966.P3442532674642762140

/-! ## A290966.P16270668990776176400

`A220104(A008619(n)²²)`
-/

namespace A290966.P16270668990776176400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220104 ((A008619 n ^ 2) ^ 2).toNat

end

end A290966.P16270668990776176400

/-!
# A290968: a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-4) + a(n-5), with a(0)=a(1)=a(2)=1, a(3)=-1 and a(4)=1.

The programs for A290968, the canonical program `A290968.P6643083161883885130` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290968 has offset 0).

The definition of A290968 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-a(n-3)+a(n-4)+a(n-5)` (program `A290968.P6643083161883885130`, by `A290968.P6643083161883885130.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290968.P13659885243345251281

`ogf((1-x^2-2x^3+x^4)/(1-x-x^2+x^3-x^4-x^5))`
-/

namespace A290968.P13659885243345251281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, -2, 1] [1, -1, -1, 1, -1, -1] n

end

end A290968.P13659885243345251281

namespace A290968

/-- `ogf((1-x^2-2x^3+x^4)/(1-x-x^2+x^3-x^4-x^5))` -/
def P13659885243345251281.Spec : Prop :=
  ∀ n, P13659885243345251281.a n = A290968 n

/-- Found by the tactic `generating_function`. -/
theorem P13659885243345251281.correct : P13659885243345251281.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290968, Nat.add_sub_cancel, A290968.P13659885243345251281.a, A290968.P6643083161883885130.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290968

/-! ## A290968.P6643083161883885130

`a(n-1)+a(n-2)-a(n-3)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=-1, a(4)=1`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290968

/-- `a(n-1)+a(n-2)-a(n-3)+a(n-4)+a(n-5)` -/
def P6643083161883885130.Spec : Prop :=
  ∀ n, P6643083161883885130.a n = A290968 n

theorem P6643083161883885130.correct : P6643083161883885130.Spec := by
  intro n
  simp only [A290968]

end A290968

/-! ## A290968.P13667047604862243032

`A130151(n)+2*A293014(n)`
-/

namespace A290968.P13667047604862243032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130151 n + 2 * A293014 n

end

end A290968.P13667047604862243032

namespace A290968

/-- `A130151(n)+2*A293014(n)` -/
def P13667047604862243032.Spec : Prop :=
  ∀ n, P13667047604862243032.a n = A290968 n

end A290968

/-! ## A290968.P9020161494476040555

`A010892(n)+A078024(n)-A033999(n)`
-/

namespace A290968.P9020161494476040555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n + (A078024 n - A033999 n)

end

end A290968.P9020161494476040555

namespace A290968

/-- `A010892(n)+A078024(n)-A033999(n)` -/
def P9020161494476040555.Spec : Prop :=
  ∀ n, P9020161494476040555.a n = A290968 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9020161494476040555.correct : P9020161494476040555.Spec := by
  sequence_tactic Tactics.window7_closers_references [A290968] [A290968.P9020161494476040555.a, A290968.P6643083161883885130.a] [A010892, A010892.P4802983290749115514.a, A033999, A033999.P17703899380244199787.a, A078024, A078024.P4218849441744300319.a]

end A290968

/-! ## A290968.P6814111195919718031

`2*A000045(n-3)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A290968.P6814111195919718031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * A000045 (n - 3) - a (n - 3)

end

end A290968.P6814111195919718031

namespace A290968

/-- `2*A000045(n-3)-a(n-3)` -/
def P6814111195919718031.Spec : Prop :=
  ∀ n, P6814111195919718031.a n = A290968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6814111195919718031.correct : P6814111195919718031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290968] [A290968.P6814111195919718031.a, A290968.P6643083161883885130.a] [A000045, A000045.P11838749114346432762.a]

end A290968

/-! ## A290968.P15721426983717465551

`A141325(n)-Δ[A141325(n)]`
-/

namespace A290968.P15721426983717465551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141325 n - (f1 (n + 1) - f1 n)

end

end A290968.P15721426983717465551

namespace A290968

/-- `A141325(n)-Δ[A141325(n)]` -/
def P15721426983717465551.Spec : Prop :=
  ∀ n, P15721426983717465551.a n = A290968 n

end A290968

/-! ## A290968.P4391870038239146267

`A141325(n)+A141325(n)-A141325(n+1)`
-/

namespace A290968.P4391870038239146267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141325 n + (A141325 n - A141325 (n + 1))

end

end A290968.P4391870038239146267

namespace A290968

/-- `A141325(n)+A141325(n)-A141325(n+1)` -/
def P4391870038239146267.Spec : Prop :=
  ∀ n, P4391870038239146267.a n = A290968 n

end A290968

/-! ## A290968.P17172855623388507736

`2*A141325(n)-A141325(n+1)`
-/

namespace A290968.P17172855623388507736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A141325 n - A141325 (n + 1)

end

end A290968.P17172855623388507736

namespace A290968

/-- `2*A141325(n)-A141325(n+1)` -/
def P17172855623388507736.Spec : Prop :=
  ∀ n, P17172855623388507736.a n = A290968 n

end A290968

/-!
# A290969: The least positive integer that is a repdigit with length > 2 in exactly n bases.

The programs for A290969, there is no canonical definition to state claims against.
-/

/-! ## A290969.P7292585157353692053

`∑{d}[A173122(A008589(3*n)), #]`
-/

namespace A290969.P7292585157353692053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173122 (A008589 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A290969.P7292585157353692053

/-!
# A290972: Primes p such that the sum of the squares of digits of p equals the sum of digits of p^2.

The programs for A290972, there is no canonical definition to state claims against.
-/

/-! ## A290972.P1500738623386609990

`p?[A165550(n+1)]`
-/

namespace A290972.P1500738623386609990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290972.P1500738623386609990

/-! ## A290972.P4355587051474473130

`p?[record[A165550(A133310(n))]]`
-/

namespace A290972.P4355587051474473130
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165550 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290972.P4355587051474473130

/-! ## A290972.P18284670074217046646

`p?[A165550(A028310(n))-A000007(n)]`
-/

namespace A290972.P18284670074217046646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165550 (A028310 n).toNat - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290972.P18284670074217046646

/-! ## A290972.P10838262489972848076

`p?[A165550(A028310(n))-A000038(n)]`
-/

namespace A290972.P10838262489972848076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165550 (A028310 n).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290972.P10838262489972848076

/-! ## A290972.P16537225085215478811

`p?[A165550(A028310(n))%A017331(n)]`
-/

namespace A290972.P16537225085215478811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A165550 (A028310 n).toNat) (A017331 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A290972.P16537225085215478811

/-!
# A290974: Alternating sum of row 2n of A022166.

The programs for A290974, the canonical program `A290974.P16265318135291676534` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290974 has offset 0).

The definition of A290974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290974.P16265318135291676534

`(1-2^(2*n-1))*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290974

/-- `(1-2^(2*n-1))*a(n-1)` -/
def P16265318135291676534.Spec : Prop :=
  ∀ n, P16265318135291676534.a n = (A290974 n : ℚ)

end A290974

/-! ## A290974.P676160188247980191

`∏[1-floor(4^n/2)]`
-/

namespace A290974.P676160188247980191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊(4 ^ n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A290974.P676160188247980191

namespace A290974

/-- `∏[1-floor(4^n/2)]` -/
def P676160188247980191.Spec : Prop :=
  ∀ n, P676160188247980191.a n = A290974 n

end A290974

/-! ## A290974.P6604926545574699126

`-(a(n-1)*A078485(2*n))` with `a(0)=1`
-/

namespace A290974.P6604926545574699126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -(a (n - 1) * A078485 (2 * n))

end

end A290974.P6604926545574699126

namespace A290974

/-- `-(a(n-1)*A078485(2*n))` -/
def P6604926545574699126.Spec : Prop :=
  ∀ n, P6604926545574699126.a n = A290974 n

end A290974

/-! ## A290974.P5943092980297398028

`-∏[-A004070(A077591(n))]`
-/

namespace A290974.P5943092980297398028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A004070 (A077591 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A290974.P5943092980297398028

namespace A290974

/-- `-∏[-A004070(A077591(n))]` -/
def P5943092980297398028.Spec : Prop :=
  ∀ n, P5943092980297398028.a n = A290974 n

end A290974

/-! ## A290974.P3174777441802964218

`∏[A001896(n)]/∏[A000367(n)]`
-/

namespace A290974.P3174777441802964218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000367 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / ((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

end

end A290974.P3174777441802964218

namespace A290974

/-- `∏[A001896(n)]/∏[A000367(n)]` -/
def P3174777441802964218.Spec : Prop :=
  ∀ n, P3174777441802964218.a n = (A290974 n : ℚ)

end A290974

/-!
# A290975: Expansion of 1 - x/(1 - x^4/(1 - x^9/(1 - x^16/(1 - x^25/(1 - x^36/(1 - ... - x^(n^2)/(1 - ...))))))), a continued fraction.

The programs for A290975, there is no canonical definition to state claims against.
-/

/-! ## A290975.P12057017739052588747

`A276516(A074323(n))^A005213(A028720(n))`
-/

namespace A290975.P12057017739052588747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276516 (A074323 n).toNat : ℚ) ^ (A005213 (A028720 n).toNat : ℤ)

end

end A290975.P12057017739052588747

/-! ## A290975.P9509070668283996000

`A276516(A074323(n))^A161468(A109199(n))`
-/

namespace A290975.P9509070668283996000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276516 (A074323 n).toNat : ℚ) ^ (A161468 (A109199 n).toNat : ℤ)

end

end A290975.P9509070668283996000

/-! ## A290975.P13907258522343888267

`A276516(A074323(n))^A325236(A103516(n))`
-/

namespace A290975.P13907258522343888267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276516 (A074323 n).toNat : ℚ) ^ (A325236 (A103516 n).toNat : ℤ)

end

end A290975.P13907258522343888267

/-! ## A290975.P7557313187299029298

`A276516(A074323(n))^A014963(A057312(n+1))`
-/

namespace A290975.P7557313187299029298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276516 (A074323 n).toNat : ℚ) ^ (A014963 (A057312 (n + 1)).toNat : ℤ)

end

end A290975.P7557313187299029298

/-! ## A290975.P5560880592116950606

`A291147(A386687(n+1))`
-/

namespace A290975.P5560880592116950606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291147 (A386687 (n + 1)).toNat

end

end A290975.P5560880592116950606

/-!
# A290976: Expansion of 1 - x/(1 - x^3/(1 - x^6/(1 - x^10/(1 - x^15/(1 - x^21/(1 - ... - x^(n*(n+1)/2)/(1 - ...))))))), a continued fraction.

The programs for A290976, there is no canonical definition to state claims against.
-/

/-! ## A290976.P15933400339372811734

`A000700(n)*A049347(A227363(n))`
-/

namespace A290976.P15933400339372811734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n * A049347 (A227363 n).toNat

end

end A290976.P15933400339372811734

/-! ## A290976.P15582912692325199965

`A008966(A130752(n))*A137569(n)`
-/

namespace A290976.P15582912692325199965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A130752 n).toNat * A137569 n

end

end A290976.P15582912692325199965

/-! ## A290976.P6345132418863643367

`A000700(n)*A353354(A042950(n))`
-/

namespace A290976.P6345132418863643367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n * A353354 (A042950 n).toNat

end

end A290976.P6345132418863643367

/-! ## A290976.P16267519991853592155

`A000038(n)-A007814(A297981(n+2))`
-/

namespace A290976.P16267519991853592155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A007814 (A297981 (n + 2)).toNat

end

end A290976.P16267519991853592155

/-! ## A290976.P10016926043454776953

`A007814(A297981(n+2))*A049347(n)`
-/

namespace A290976.P10016926043454776953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A297981 (n + 2)).toNat * A049347 n

end

end A290976.P10016926043454776953

/-!
# A290978: The arithmetic function v_2(n,5).

The programs for A290978, there is no canonical definition to state claims against.
-/

/-! ## A290978.P10995605494921558719

`A289437(n+2)+A133944(A088813(n))`
-/

namespace A290978.P10995605494921558719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289437 (n + 2) + A133944 (A088813 n).toNat

end

end A290978.P10995605494921558719

/-! ## A290978.P11055825835651079439

`A289437(n+2)-A122840(∑[A037095(n)])`
-/

namespace A290978.P11055825835651079439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289437 (n + 2) - A122840 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A290978.P11055825835651079439

/-! ## A290978.P12215650037639563787

`A133944(A088813(n))+ceil(A289438(2*(n+2))/2)`
-/

namespace A290978.P12215650037639563787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133944 (A088813 n).toNat + ⌈(A289438 (2 * (n + 2)) : ℚ) / 2⌉

end

end A290978.P12215650037639563787

/-! ## A290978.P5795391399574554551

`A133944(A088813(n))+round(A289438(2*n+4)/2)`
-/

namespace A290978.P5795391399574554551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133944 (A088813 n).toNat + SequenceMachineLib.roundAway ((A289438 (2 * n + 4) : ℚ) / 2)

end

end A290978.P5795391399574554551

/-! ## A290978.P11981183238420296460

`A133944(A088813(n))+A110654(A289438(2*(n+2)))`
-/

namespace A290978.P11981183238420296460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133944 (A088813 n).toNat + A110654 (A289438 (2 * (n + 2))).toNat

end

end A290978.P11981183238420296460

/-!
# A290979: The arithmetic function v_2(n,6).

The programs for A290979, there is no canonical definition to state claims against.
-/

/-! ## A290979.P18386950537458100630

`A001222(A221057(∑[A079317(n)]))`
-/

namespace A290979.P18386950537458100630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A221057 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A290979.P18386950537458100630

/-! ## A290979.P12499580030320235807

`A117910(n)+A016351(A019565(n))`
-/

namespace A290979.P12499580030320235807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 n + A016351 (A019565 n).toNat

end

end A290979.P12499580030320235807

/-! ## A290979.P230073172943278390

`A087116(A001936(n)*A036989(n))`
-/

namespace A290979.P230073172943278390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 (A001936 n * A036989 n).toNat

end

end A290979.P230073172943278390

/-! ## A290979.P3583259162878699950

`∑{p}[∑[(n+3)^A005044(n+1)], A001221(#)]`
-/

namespace A290979.P3583259162878699950
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) ^ (A005044 (n + 1) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, A001221 p

end

end A290979.P3583259162878699950

/-! ## A290979.P1718438791644794733

`and(A087204(A014236(n)), A117910(n))`
-/

namespace A290979.P1718438791644794733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087204 (A014236 n).toNat) (A117910 n)

end

end A290979.P1718438791644794733

/-!
# A290980: The arithmetic function v_3(n,6).

The programs for A290980, there is no canonical definition to state claims against.
-/

/-! ## A290980.P14589736499209980884

`A289435(n+2)/(1+n%2)`
-/

namespace A290980.P14589736499209980884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / ((1 + n % 2 : ℕ) : ℚ)

end

end A290980.P14589736499209980884

/-! ## A290980.P1746451890184206103

`A289435(n+2)/A000034(n)`
-/

namespace A290980.P1746451890184206103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (A000034 n : ℚ)

end

end A290980.P1746451890184206103

/-! ## A290980.P2784385520091454851

`A289435(n+2)/A084642(n)`
-/

namespace A290980.P2784385520091454851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (A084642 n : ℚ)

end

end A290980.P2784385520091454851

/-! ## A290980.P15009330238350437411

`A289435(n+2)/sqrt(A010685(n))`
-/

namespace A290980.P15009330238350437411
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℝ) / Real.sqrt (A010685 n : ℝ)

end

end A290980.P15009330238350437411

/-! ## A290980.P1251871255486813115

`A289435(n+2)/A010673(n)!`
-/

namespace A290980.P1251871255486813115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (Nat.factorial (A010673 n).toNat : ℚ)

end

end A290980.P1251871255486813115

/-! ## A290980.P4154908519971235911

`A289435(n+2)/Δ[A032766(n)]`
-/

namespace A290980.P4154908519971235911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A290980.P4154908519971235911

/-! ## A290980.P9901514498380835412

`A289435(n+2)/(A000035(n)+1)`
-/

namespace A290980.P9901514498380835412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (A000035 n + 1 : ℚ)

end

end A290980.P9901514498380835412

/-! ## A290980.P6099761807964802580

`A289435(n+2)/A014963(A006519(n+1))`
-/

namespace A290980.P6099761807964802580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (A014963 (A006519 (n + 1)).toNat : ℚ)

end

end A290980.P6099761807964802580

/-! ## A290980.P14720632232647999929

`floor(A211316(n+2)/A000034(n))`
-/

namespace A290980.P14720632232647999929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A211316 (n + 2) : ℚ) / (A000034 n : ℚ)⌋

end

end A290980.P14720632232647999929

/-! ## A290980.P133184908421271833

`floor(A211316(n+2)/A084642(n))`
-/

namespace A290980.P133184908421271833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A211316 (n + 2) : ℚ) / (A084642 n : ℚ)⌋

end

end A290980.P133184908421271833

/-! ## A290980.P15253311604617570369

`A358370(A066070(n+2))`
-/

namespace A290980.P15253311604617570369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358370 (A066070 (n + 2)).toNat

end

end A290980.P15253311604617570369

/-! ## A290980.P10012960092103634076

`A289435(n+2)/ratio[A016116(n)]`
-/

namespace A290980.P10012960092103634076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A290980.P10012960092103634076

/-! ## A290980.P2507901854311428225

`A289435(n+2)/A006519(n²+1)`
-/

namespace A290980.P2507901854311428225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289435 (n + 2) : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A290980.P2507901854311428225

/-!
# A290981: The arithmetic function v_4(n,6).

The programs for A290981, there is no canonical definition to state claims against.
-/

/-! ## A290981.P8518959296780181077

`A117910(n+3)-A316829(A335238(3*n+5))`
-/

namespace A290981.P8518959296780181077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 (n + 3) - A316829 (A335238 (3 * n + 5)).toNat

end

end A290981.P8518959296780181077

/-! ## A290981.P8914724982230683130

`A331194(A228207(n+1))%A006530(A331200(n+1))`
-/

namespace A290981.P8914724982230683130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331194 (A228207 (n + 1)).toNat) (A006530 (A331200 (n + 1)).toNat)

end

end A290981.P8914724982230683130

/-! ## A290981.P10352192087368783337

`A117910(n)-A069842(A000079(n))`
-/

namespace A290981.P10352192087368783337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 n - A069842 (A000079 n).toNat

end

end A290981.P10352192087368783337

/-! ## A290981.P13409049431350237265

`A117910(n)-A010051(A101587(n+1))`
-/

namespace A290981.P13409049431350237265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 n - A010051 (A101587 (n + 1)).toNat

end

end A290981.P13409049431350237265

/-!
# A290982: The arithmetic function v_5(n,6).

The programs for A290982, there is no canonical definition to state claims against.
-/

/-! ## A290982.P11722516271617611364

`A289187(n+2)-A318875(A055773(n))`
-/

namespace A290982.P11722516271617611364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289187 (n + 2) - A318875 (A055773 n).toNat

end

end A290982.P11722516271617611364

/-! ## A290982.P9619070377873663268

`A263243(A006128(n))*A289187(n+2)`
-/

namespace A290982.P9619070377873663268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263243 (A006128 n).toNat * A289187 (n + 2)

end

end A290982.P9619070377873663268

/-! ## A290982.P1554515001173949581

`A289187(n+2)+A008683(A027423(n+3))`
-/

namespace A290982.P1554515001173949581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289187 (n + 2) + A008683 (A027423 (n + 3)).toNat

end

end A290982.P1554515001173949581

/-! ## A290982.P11264117992788101541

`A289187(n+2)%A318393(A384714(n+2))`
-/

namespace A290982.P11264117992788101541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289187 (n + 2)) (A318393 (A384714 (n + 2)).toNat)

end

end A290982.P11264117992788101541

/-! ## A290982.P9251476003763824305

`A263243(∑[A114034(n+1)])*A289187(n+2)`
-/

namespace A290982.P9251476003763824305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263243 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A289187 (n + 2)

end

end A290982.P9251476003763824305

/-!
# A290983: The arithmetic function v_6(n,6).

The programs for A290983, there is no canonical definition to state claims against.
-/

/-! ## A290983.P9167843118301005702

`floor(A289435(A289435(3*(n+2)))/3)`
-/

namespace A290983.P9167843118301005702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A289435 (A289435 (3 * (n + 2))).toNat : ℚ) / 3⌋

end

end A290983.P9167843118301005702

/-! ## A290983.P13042785099296601521

`A112505(A073171(n+1))-1`
-/

namespace A290983.P13042785099296601521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112505 (A073171 (n + 1)).toNat - 1

end

end A290983.P13042785099296601521

/-! ## A290983.P17300813927613600314

`A102669(A007455(n)-A048766(n))`
-/

namespace A290983.P17300813927613600314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102669 (A007455 n - A048766 n).toNat

end

end A290983.P17300813927613600314

/-! ## A290983.P5975788728719659891

`A102671(A323585(n+1))`
-/

namespace A290983.P5975788728719659891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102671 (A323585 (n + 1)).toNat

end

end A290983.P5975788728719659891

/-! ## A290983.P12304412511801471145

`A303975(A294558(n))`
-/

namespace A290983.P12304412511801471145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303975 (A294558 n).toNat

end

end A290983.P12304412511801471145

/-!
# A290986: Expansion of x^6/((1 - x)^2*(1 - 2*x + x^3 - x^4)).

The programs for A290986, the canonical program `A290986.P17978380317713035197` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290986 has offset 6).

The definition of A290986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))` (program `A290986.P17978380317713035197`, by `A290986.P17978380317713035197.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290986.P17978380317713035197

`ogf(1/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290986

/-- `ogf(1/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))` -/
def P17978380317713035197.Spec : Prop :=
  ∀ n, P17978380317713035197.a n = A290986 (n + 6)

theorem P17978380317713035197.correct : P17978380317713035197.Spec := by
  intro n
  simp only [A290986, Nat.add_sub_cancel]

end A290986

/-! ## A290986.P71251470249909240

`A049858(n+4)-(n+4)`
-/

namespace A290986.P71251470249909240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049858 (n + 4) - (n + 4 : ℤ)

end

end A290986.P71251470249909240

namespace A290986

/-- `A049858(n+4)-(n+4)` -/
def P71251470249909240.Spec : Prop :=
  ∀ n, P71251470249909240.a n = A290986 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P71251470249909240.correct : P71251470249909240.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290986, Nat.add_sub_cancel, A290986.P71251470249909240.a, A290986.P17978380317713035197.a, A049858, A049858.P15947996885291988385.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290986

/-! ## A290986.P12461260171987334140

`∑[ogf(1/(1-3x+2x^2+x^3-2x^4+x^5))]`
-/

namespace A290986.P12461260171987334140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 2, 1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P12461260171987334140

namespace A290986

/-- `∑[ogf(1/(1-3x+2x^2+x^3-2x^4+x^5))]` -/
def P12461260171987334140.Spec : Prop :=
  ∀ n, P12461260171987334140.a n = A290986 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P12461260171987334140.correct : P12461260171987334140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290986, Nat.add_sub_cancel, A290986.P12461260171987334140.f1, A290986.P12461260171987334140.a, A290986.P17978380317713035197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -3, 2, 1, -2, 1] [1] [1, -3, 2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290986

/-! ## A290986.P9066150036438398260

`∑[∑[round(a(n-1)+ϕ*a(n-2))]]` with `a(0)=1, a(1)=2`
-/

namespace A290986.P9066150036438398260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  SequenceMachineLib.roundAway ((f2 (n - 1) : ℝ) + Real.goldenRatio * (f2 (n - 2) : ℝ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P9066150036438398260

namespace A290986

/-- `∑[∑[round(a(n-1)+ϕ*a(n-2))]]` -/
def P9066150036438398260.Spec : Prop :=
  ∀ n, P9066150036438398260.a n = A290986 (n + 6)

end A290986

/-! ## A290986.P9150253160923974803

`∑[∑[2*a(n-1)-(a(n-3)-a(n-4))]]` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A290986.P9150253160923974803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 7] fun n f2 =>
  2 * f2 (n - 1) - (f2 (n - 3) - f2 (n - 4))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P9150253160923974803

namespace A290986

/-- `∑[∑[2*a(n-1)-(a(n-3)-a(n-4))]]` -/
def P9150253160923974803.Spec : Prop :=
  ∀ n, P9150253160923974803.a n = A290986 (n + 6)

/-- Found by the tactic `keepers_merged`. -/
theorem P9150253160923974803.correct : P9150253160923974803.Spec := by
  sequence_tactic Tactics.keepers_merged [A290986] [A290986.P9150253160923974803.f2, A290986.P9150253160923974803.f1, A290986.P9150253160923974803.a, A290986.P17978380317713035197.a] []

end A290986

/-! ## A290986.P14430468007950048217

`∑[∑[A059633(n+3)]]`
-/

namespace A290986.P14430468007950048217
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059633 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P14430468007950048217

namespace A290986

/-- `∑[∑[A059633(n+3)]]` -/
def P14430468007950048217.Spec : Prop :=
  ∀ n, P14430468007950048217.a n = A290986 (n + 6)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14430468007950048217.correct : P14430468007950048217.Spec := by
  sequence_tactic Tactics.window7_closers_references [A290986] [A290986.P14430468007950048217.f2, A290986.P14430468007950048217.f1, A290986.P14430468007950048217.a, A290986.P17978380317713035197.a] [A059633, A059633.P3179263404459243636.a]

end A290986

/-! ## A290986.P1122934032603392358

`∑[A049864(n+3)-1]`
-/

namespace A290986.P1122934032603392358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 (n + 3) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P1122934032603392358

namespace A290986

/-- `∑[A049864(n+3)-1]` -/
def P1122934032603392358.Spec : Prop :=
  ∀ n, P1122934032603392358.a n = A290986 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P1122934032603392358.correct : P1122934032603392358.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290986, Nat.add_sub_cancel, A290986.P1122934032603392358.f1, A290986.P1122934032603392358.a, A290986.P17978380317713035197.a, A049864, A049864.P15758822881774029464.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290986

/-! ## A290986.P8989998284235890323

`∑[∑[∑[A049856(n+2)]]]`
-/

namespace A290986.P8989998284235890323
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049856 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P8989998284235890323

namespace A290986

/-- `∑[∑[∑[A049856(n+2)]]]` -/
def P8989998284235890323.Spec : Prop :=
  ∀ n, P8989998284235890323.a n = A290986 (n + 6)

end A290986

/-! ## A290986.P11927084040918267400

`Δ[A290987(n+2)]-(n+3)`
-/

namespace A290986.P11927084040918267400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290987 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n + 3 : ℤ)

end

end A290986.P11927084040918267400

namespace A290986

/-- `Δ[A290987(n+2)]-(n+3)` -/
def P11927084040918267400.Spec : Prop :=
  ∀ n, P11927084040918267400.a n = A290986 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P11927084040918267400.correct : P11927084040918267400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290986, Nat.add_sub_cancel, A290986.P11927084040918267400.f1, A290986.P11927084040918267400.a, A290986.P17978380317713035197.a, A290987, A290987.P10744020160028911829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -2, 1, 1, -1, 1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -2, 1, 1, -1, 1] [1, -4, 5, -1, -3, 3, -1] [1] [1, -4, 5, -1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290986

/-! ## A290986.P15036348359726980184

`∑[sqrt(A189336(n+1))-1]`
-/

namespace A290986.P15036348359726980184
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A189336 (n + 1) : ℝ) - 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290986.P15036348359726980184

namespace A290986

/-- `∑[sqrt(A189336(n+1))-1]` -/
def P15036348359726980184.Spec : Prop :=
  ∀ n, P15036348359726980184.a n = (A290986 (n + 6) : ℝ)

end A290986

/-!
# A290987: Expansion of (1 - 2*x + x^2 - x^4 + x^3 + x^5)/((1 - x)^2*(1 - 2*x + x^3 - x^4)).

The programs for A290987, the canonical program `A290987.P10744020160028911829` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290987 has offset 0).

The definition of A290987 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2+x^3-x^4+x^5)/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))` (program `A290987.P10744020160028911829`, by `A290987.P10744020160028911829.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290987.P10744020160028911829

`ogf((1-2x+x^2+x^3-x^4+x^5)/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290987

/-- `ogf((1-2x+x^2+x^3-x^4+x^5)/(1-4x+5x^2-x^3-3x^4+3x^5-x^6))` -/
def P10744020160028911829.Spec : Prop :=
  ∀ n, P10744020160028911829.a n = A290987 n

theorem P10744020160028911829.correct : P10744020160028911829.Spec := by
  intro n
  simp only [A290987]

end A290987

/-! ## A290987.P12111652506567121318

`∑[∑[A049864(n)]]-n`
-/

namespace A290987.P12111652506567121318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A290987.P12111652506567121318

namespace A290987

/-- `∑[∑[A049864(n)]]-n` -/
def P12111652506567121318.Spec : Prop :=
  ∀ n, P12111652506567121318.a n = A290987 n

end A290987

/-! ## A290987.P12250727466730785858

`∑[A049858(1+n)]-n`
-/

namespace A290987.P12250727466730785858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049858 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A290987.P12250727466730785858

namespace A290987

/-- `∑[A049858(1+n)]-n` -/
def P12250727466730785858.Spec : Prop :=
  ∀ n, P12250727466730785858.a n = A290987 n

end A290987

/-! ## A290987.P7162862816876418714

`A001489(n)+∑[∑[A049864(n)]]`
-/

namespace A290987.P7162862816876418714
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290987.P7162862816876418714

namespace A290987

/-- `A001489(n)+∑[∑[A049864(n)]]` -/
def P7162862816876418714.Spec : Prop :=
  ∀ n, P7162862816876418714.a n = A290987 n

end A290987

/-! ## A290987.P5530361548632576082

`∑[A057428(n)+∑[A049864(n)]]`
-/

namespace A290987.P5530361548632576082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290987.P5530361548632576082

namespace A290987

/-- `∑[A057428(n)+∑[A049864(n)]]` -/
def P5530361548632576082.Spec : Prop :=
  ∀ n, P5530361548632576082.a n = A290987 n

end A290987

/-! ## A290987.P4243752568791590619

`∑[∑[A049864(n)*A060576(n)]]`
-/

namespace A290987.P4243752568791590619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 n * A060576 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290987.P4243752568791590619

namespace A290987

/-- `∑[∑[A049864(n)*A060576(n)]]` -/
def P4243752568791590619.Spec : Prop :=
  ∀ n, P4243752568791590619.a n = A290987 n

end A290987

/-! ## A290987.P15614122107519785540

`A001057(2*n)+∑[∑[A049864(n)]]`
-/

namespace A290987.P15614122107519785540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290987.P15614122107519785540

namespace A290987

/-- `A001057(2*n)+∑[∑[A049864(n)]]` -/
def P15614122107519785540.Spec : Prop :=
  ∀ n, P15614122107519785540.a n = A290987 n

end A290987

/-!
# A290988: The arithmetic function v+-(n,3).

The programs for A290988, the canonical program `A290988.P5008520874003011289` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290988 has offset 2).

The definition of A290988 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A290988.P12502659628995037627

`gcd(n, ∑[n])%Δ[floor(n*(n+2)/3)]+1`
-/

namespace A290988.P12502659628995037627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (n + 2) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) (f2 (n + 1) - f2 n) + 1

end

end A290988.P12502659628995037627

namespace A290988

/-- `gcd(n, ∑[n])%Δ[floor(n*(n+2)/3)]+1` -/
def P12502659628995037627.Spec : Prop :=
  ∀ n, P12502659628995037627.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P5008520874003011289

`∑[(n+1)%(3-a(n-2))]-a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290988

/-- `∑[(n+1)%(3-a(n-2))]-a(n-1)` -/
def P5008520874003011289.Spec : Prop :=
  ∀ n, P5008520874003011289.a n = A290988 (n + 2)

theorem P5008520874003011289.correct : P5008520874003011289.Spec := by
  intro n
  simp only [A290988, Nat.add_sub_cancel]

end A290988

/-! ## A290988.P13213091808004800166

`A242112(n)-(1-A093718(n))²`
-/

namespace A290988.P13213091808004800166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242112 n - (1 - A093718 n) ^ 2

end

end A290988.P13213091808004800166

namespace A290988

/-- `A242112(n)-(1-A093718(n))²` -/
def P13213091808004800166.Spec : Prop :=
  ∀ n, P13213091808004800166.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P12167090556084620374

`A008619(n)-A008611(A152271(n))`
-/

namespace A290988.P12167090556084620374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A008611 (A152271 n).toNat

end

end A290988.P12167090556084620374

namespace A290988

/-- `A008619(n)-A008611(A152271(n))` -/
def P12167090556084620374.Spec : Prop :=
  ∀ n, P12167090556084620374.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P16923924465608439552

`A004526(n)+A154958(n)-A002264(n+1)`
-/

namespace A290988.P16923924465608439552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + (A154958 n - A002264 (n + 1))

end

end A290988.P16923924465608439552

namespace A290988

/-- `A004526(n)+A154958(n)-A002264(n+1)` -/
def P16923924465608439552.Spec : Prop :=
  ∀ n, P16923924465608439552.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P5737385675142951349

`A065033(n+1)-A008611(A152271(n))`
-/

namespace A290988.P5737385675142951349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (n + 1) - A008611 (A152271 n).toNat

end

end A290988.P5737385675142951349

namespace A290988

/-- `A065033(n+1)-A008611(A152271(n))` -/
def P5737385675142951349.Spec : Prop :=
  ∀ n, P5737385675142951349.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P12462467523400504545

`A008611(A027656(n)-1+n)`
-/

namespace A290988.P12462467523400504545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A027656 n - 1 + (n : ℤ)).toNat

end

end A290988.P12462467523400504545

namespace A290988

/-- `A008611(A027656(n)-1+n)` -/
def P12462467523400504545.Spec : Prop :=
  ∀ n, P12462467523400504545.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P87973582658803037

`A008612(n^val(or(2, n), 2)+2*n)`
-/

namespace A290988.P87973582658803037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (n ^ SequenceMachineLib.valuation (Nat.lor 2 n) 2 + 2 * n)

end

end A290988.P87973582658803037

namespace A290988

/-- `A008612(n^val(or(2, n), 2)+2*n)` -/
def P87973582658803037.Spec : Prop :=
  ∀ n, P87973582658803037.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P13931904845993584431

`A072738(A260699(n+1))`
-/

namespace A290988.P13931904845993584431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072738 (A260699 (n + 1)).toNat

end

end A290988.P13931904845993584431

namespace A290988

/-- `A072738(A260699(n+1))` -/
def P13931904845993584431.Spec : Prop :=
  ∀ n, P13931904845993584431.a n = A290988 (n + 2)

end A290988

/-! ## A290988.P1133367897184154229

`1+A357866(n+1)`
-/

namespace A290988.P1133367897184154229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A357866 (n + 1)

end

end A290988.P1133367897184154229

namespace A290988

/-- `1+A357866(n+1)` -/
def P1133367897184154229.Spec : Prop :=
  ∀ n, P1133367897184154229.a n = A290988 (n + 2)

end A290988

/-!
# A290989: Expansion of x^6*(1 + x^3)/(1 - 4*x + 5*x^2 - x^3 - 2*x^4 + x^6 + x^7 - 2*x^8 + x^9).

The programs for A290989, the canonical program `A290989.P11247072808886372281` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290989 has offset 6).

The definition of A290989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^3)/(1-4x+5x^2-x^3-2x^4+x^6+x^7-2x^8+x^9))` (program `A290989.P11247072808886372281`, by `A290989.P11247072808886372281.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A290989.P11247072808886372281

`ogf((1+x^3)/(1-4x+5x^2-x^3-2x^4+x^6+x^7-2x^8+x^9))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290989

/-- `ogf((1+x^3)/(1-4x+5x^2-x^3-2x^4+x^6+x^7-2x^8+x^9))` -/
def P11247072808886372281.Spec : Prop :=
  ∀ n, P11247072808886372281.a n = A290989 (n + 6)

theorem P11247072808886372281.correct : P11247072808886372281.Spec := by
  intro n
  simp only [A290989, Nat.add_sub_cancel]

end A290989

/-! ## A290989.P10114847045018010279

`A087823(A193655(n))`
-/

namespace A290989.P10114847045018010279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087823 (A193655 n).toNat

end

end A290989.P10114847045018010279

namespace A290989

/-- `A087823(A193655(n))` -/
def P10114847045018010279.Spec : Prop :=
  ∀ n, P10114847045018010279.a n = A290989 (n + 6)

end A290989

/-! ## A290989.P4159531458942597710

`∑[∑[A118759(A164150(n))]]`
-/

namespace A290989.P4159531458942597710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A164150 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290989.P4159531458942597710

namespace A290989

/-- `∑[∑[A118759(A164150(n))]]` -/
def P4159531458942597710.Spec : Prop :=
  ∀ n, P4159531458942597710.a n = A290989 (n + 6)

end A290989

/-! ## A290989.P9103309744507934267

`∑[∑[A118759(A164387(n))]]`
-/

namespace A290989.P9103309744507934267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A164387 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290989.P9103309744507934267

namespace A290989

/-- `∑[∑[A118759(A164387(n))]]` -/
def P9103309744507934267.Spec : Prop :=
  ∀ n, P9103309744507934267.a n = A290989 (n + 6)

end A290989

/-!
# A290990: p-INVERT of the nonnegative integers (A000027), where p(S) = 1 - S - S^2.

The programs for A290990, the canonical program `A290990.P4198058152930128325` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290990 has offset 0).

The definition of A290990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290990.P9185002176051373800

`ogf((x-2x^2+2x^3)/(1-4x+5x^2-2x^3-x^4))`
-/

namespace A290990.P9185002176051373800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 2] [1, -4, 5, -2, -1] n

end

end A290990.P9185002176051373800

namespace A290990

/-- `ogf((x-2x^2+2x^3)/(1-4x+5x^2-2x^3-x^4))` -/
def P9185002176051373800.Spec : Prop :=
  ∀ n, P9185002176051373800.a n = A290990 n

/-- Found by the tactic `generating_function`. -/
theorem P9185002176051373800.correct : P9185002176051373800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290990, Nat.add_sub_cancel, A290990.P9185002176051373800.a, A290990.P4198058152930128325.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290990

/-! ## A290990.P4198058152930128325

`4*a(n-1)-5*a(n-2)+2*a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290990

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)+a(n-4)` -/
def P4198058152930128325.Spec : Prop :=
  ∀ n, P4198058152930128325.a n = A290990 n

theorem P4198058152930128325.correct : P4198058152930128325.Spec := by
  intro n
  simp only [A290990]

end A290990

/-! ## A290990.P14227895266462163558

`A129988(n)-A011782(n)`
-/

namespace A290990.P14227895266462163558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A011782 n

end

end A290990.P14227895266462163558

namespace A290990

/-- `A129988(n)-A011782(n)` -/
def P14227895266462163558.Spec : Prop :=
  ∀ n, P14227895266462163558.a n = A290990 n

/-- Found by the tactic `unfold_references`. -/
theorem P14227895266462163558.correct : P14227895266462163558.Spec := by
  intro n
  simp only [A290990, Nat.add_sub_cancel, A290990.P14227895266462163558.a, A290990.P4198058152930128325.a, A011782, A011782.P7461078519819856082.a, A129988, A129988.P17125705088209517440.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A290990

/-! ## A290990.P13697032882830262517

`Δ[A101891(n)]`
-/

namespace A290990.P13697032882830262517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P13697032882830262517

namespace A290990

/-- `Δ[A101891(n)]` -/
def P13697032882830262517.Spec : Prop :=
  ∀ n, P13697032882830262517.a n = A290990 n

end A290990

/-! ## A290990.P11419571775803574260

`Δ[A129987(n)]-A011782(n)`
-/

namespace A290990.P11419571775803574260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129987 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A011782 n

end

end A290990.P11419571775803574260

namespace A290990

/-- `Δ[A129987(n)]-A011782(n)` -/
def P11419571775803574260.Spec : Prop :=
  ∀ n, P11419571775803574260.a n = A290990 n

end A290990

/-! ## A290990.P89258919684578126

`Δ[A129987(n)-A056469(n)]`
-/

namespace A290990.P89258919684578126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129987 n - A056469 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P89258919684578126

namespace A290990

/-- `Δ[A129987(n)-A056469(n)]` -/
def P89258919684578126.Spec : Prop :=
  ∀ n, P89258919684578126.a n = A290990 n

end A290990

/-! ## A290990.P6370409943677455713

`Δ[A129987(n)-A094373(n)]`
-/

namespace A290990.P6370409943677455713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129987 n - A094373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P6370409943677455713

namespace A290990

/-- `Δ[A129987(n)-A094373(n)]` -/
def P6370409943677455713.Spec : Prop :=
  ∀ n, P6370409943677455713.a n = A290990 n

end A290990

/-! ## A290990.P16260738643587936377

`Δ[A129987(n)-A131577(n)]`
-/

namespace A290990.P16260738643587936377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129987 n - A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P16260738643587936377

namespace A290990

/-- `Δ[A129987(n)-A131577(n)]` -/
def P16260738643587936377.Spec : Prop :=
  ∀ n, P16260738643587936377.a n = A290990 n

end A290990

/-! ## A290990.P2954448090570434048

`A101891(n+1)-A101891(n)`
-/

namespace A290990.P2954448090570434048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101891 (n + 1) - A101891 n

end

end A290990.P2954448090570434048

namespace A290990

/-- `A101891(n+1)-A101891(n)` -/
def P2954448090570434048.Spec : Prop :=
  ∀ n, P2954448090570434048.a n = A290990 n

end A290990

/-! ## A290990.P2364663065707270174

`Δ[Δ[Δ[A101890(n)]]]`
-/

namespace A290990.P2364663065707270174
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101890 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P2364663065707270174

namespace A290990

/-- `Δ[Δ[Δ[A101890(n)]]]` -/
def P2364663065707270174.Spec : Prop :=
  ∀ n, P2364663065707270174.a n = A290990 n

end A290990

/-! ## A290990.P14758562132416538810

`Δ[Δ[A129988(n)-A129983(n)]]`
-/

namespace A290990.P14758562132416538810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A129983 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P14758562132416538810

namespace A290990

/-- `Δ[Δ[A129988(n)-A129983(n)]]` -/
def P14758562132416538810.Spec : Prop :=
  ∀ n, P14758562132416538810.a n = A290990 n

end A290990

/-! ## A290990.P18105128740657973283

`Δ[Δ[A129988(n)]-A129984(n)]`
-/

namespace A290990.P18105128740657973283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A129984 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290990.P18105128740657973283

namespace A290990

/-- `Δ[Δ[A129988(n)]-A129984(n)]` -/
def P18105128740657973283.Spec : Prop :=
  ∀ n, P18105128740657973283.a n = A290990 n

end A290990

/-! ## A290990.P8478358787493587377

`Δ[Δ[A129988(n)]]-A129986(n)`
-/

namespace A290990.P8478358787493587377
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A129986 n

end

end A290990.P8478358787493587377

namespace A290990

/-- `Δ[Δ[A129988(n)]]-A129986(n)` -/
def P8478358787493587377.Spec : Prop :=
  ∀ n, P8478358787493587377.a n = A290990 n

end A290990

/-!
# A290991: p-INVERT of (0,0,1,2,3,4,5,...), the nonnegative integers A000027 preceded by one zero, where p(S) = 1 - S - S^2.

The programs for A290991, the canonical program `A290991.P6878027201024520523` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290991 has offset 0).

The definition of A290991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290991.P6878027201024520523

`ogf((x^2-2x^3+x^4+x^5)/(1-4x+6x^2-5x^3+3x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290991

/-- `ogf((x^2-2x^3+x^4+x^5)/(1-4x+6x^2-5x^3+3x^4-x^5-x^6))` -/
def P6878027201024520523.Spec : Prop :=
  ∀ n, P6878027201024520523.a n = A290991 n

theorem P6878027201024520523.correct : P6878027201024520523.Spec := by
  intro n
  simp only [A290991]

end A290991

/-! ## A290991.P17145126395076343785

`A127708(A000041(n))+Δ[A136444(n)]`
-/

namespace A290991.P17145126395076343785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127708 (A000041 n).toNat + (f1 (n + 1) - f1 n)

end

end A290991.P17145126395076343785

namespace A290991

/-- `A127708(A000041(n))+Δ[A136444(n)]` -/
def P17145126395076343785.Spec : Prop :=
  ∀ n, P17145126395076343785.a n = A290991 n

end A290991

/-! ## A290991.P9326352895480602435

`A135662(A341071(n))`
-/

namespace A290991.P9326352895480602435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135662 (A341071 n).toNat

end

end A290991.P9326352895480602435

namespace A290991

/-- `A135662(A341071(n))` -/
def P9326352895480602435.Spec : Prop :=
  ∀ n, P9326352895480602435.a n = A290991 n

end A290991

/-! ## A290991.P3650746907130464073

`A114539(A203175(n+1))`
-/

namespace A290991.P3650746907130464073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114539 (A203175 (n + 1)).toNat

end

end A290991.P3650746907130464073

namespace A290991

/-- `A114539(A203175(n+1))` -/
def P3650746907130464073.Spec : Prop :=
  ∀ n, P3650746907130464073.a n = A290991 n

end A290991

/-!
# A290992: p-INVERT of (0,0,0,1,2,3,4,5,...), the nonnegative integers A000027 preceded by two zeros, where p(S) = 1 - S - S^2.

The programs for A290992, the canonical program `A290992.P15336226558919754948` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290992 has offset 0).

The definition of A290992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290992.P15336226558919754948

`ogf((x^3-2x^4+x^5+x^7)/(1-4x+6x^2-4x^3+2x^5-x^6-x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290992

/-- `ogf((x^3-2x^4+x^5+x^7)/(1-4x+6x^2-4x^3+2x^5-x^6-x^8))` -/
def P15336226558919754948.Spec : Prop :=
  ∀ n, P15336226558919754948.a n = A290992 n

theorem P15336226558919754948.correct : P15336226558919754948.Spec := by
  intro n
  simp only [A290992]

end A290992

/-!
# A290993: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S^6.

The programs for A290993, the canonical program `A290993.P13518551992393626238` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290993 has offset 0).

The definition of A290993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290993.P13518551992393626238

`ogf(x^5/(1-6x+15x^2-20x^3+15x^4-6x^5))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290993

/-- `ogf(x^5/(1-6x+15x^2-20x^3+15x^4-6x^5))` -/
def P13518551992393626238.Spec : Prop :=
  ∀ n, P13518551992393626238.a n = A290993 n

theorem P13518551992393626238.correct : P13518551992393626238.Spec := by
  intro n
  simp only [A290993]

end A290993

/-! ## A290993.P4070757531723867054

`A057681(n+1)+A227430(n)-A057681(n)`
-/

namespace A290993.P4070757531723867054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057681 (n + 1) + (A227430 n - A057681 n)

end

end A290993.P4070757531723867054

namespace A290993

/-- `A057681(n+1)+A227430(n)-A057681(n)` -/
def P4070757531723867054.Spec : Prop :=
  ∀ n, P4070757531723867054.a n = A290993 n

end A290993

/-! ## A290993.P8569352031590459263

`Δ[A306847(n)]`
-/

namespace A290993.P8569352031590459263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290993.P8569352031590459263

namespace A290993

/-- `Δ[A306847(n)]` -/
def P8569352031590459263.Spec : Prop :=
  ∀ n, P8569352031590459263.a n = A290993 n

end A290993

/-! ## A290993.P18253299570788952838

`A024495(n)-A227430(n)`
-/

namespace A290993.P18253299570788952838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024495 n - A227430 n

end

end A290993.P18253299570788952838

namespace A290993

/-- `A024495(n)-A227430(n)` -/
def P18253299570788952838.Spec : Prop :=
  ∀ n, P18253299570788952838.a n = A290993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18253299570788952838.correct : P18253299570788952838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290993, Nat.add_sub_cancel, A290993.P18253299570788952838.a, A290993.P13518551992393626238.a, A024495, A024495.P585404265063944700.a, A227430, A227430.P17273937547975428656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290993

/-! ## A290993.P1806094756840200147

`A131023(n+1)-A119336(n)`
-/

namespace A290993.P1806094756840200147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131023 (n + 1) - A119336 n

end

end A290993.P1806094756840200147

namespace A290993

/-- `A131023(n+1)-A119336(n)` -/
def P1806094756840200147.Spec : Prop :=
  ∀ n, P1806094756840200147.a n = A290993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1806094756840200147.correct : P1806094756840200147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290993, Nat.add_sub_cancel, A290993.P1806094756840200147.a, A290993.P13518551992393626238.a, A119336, A119336.P17317176141174688887.a, A131023, A131023.P11069583282047947206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290993

/-! ## A290993.P6566088904392316847

`A306847(n+1)-A306847(n)`
-/

namespace A290993.P6566088904392316847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306847 (n + 1) - A306847 n

end

end A290993.P6566088904392316847

namespace A290993

/-- `A306847(n+1)-A306847(n)` -/
def P6566088904392316847.Spec : Prop :=
  ∀ n, P6566088904392316847.a n = A290993 n

end A290993

/-! ## A290993.P9110034966144007474

`Δ[A129339(n+1)]-A119336(n)`
-/

namespace A290993.P9110034966144007474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129339 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A119336 n

end

end A290993.P9110034966144007474

namespace A290993

/-- `Δ[A129339(n+1)]-A119336(n)` -/
def P9110034966144007474.Spec : Prop :=
  ∀ n, P9110034966144007474.a n = A290993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9110034966144007474.correct : P9110034966144007474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290993, Nat.add_sub_cancel, A290993.P9110034966144007474.f1, A290993.P9110034966144007474.a, A290993.P13518551992393626238.a, A119336, A119336.P17317176141174688887.a, A129339, A129339.P11906987138046098328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 6, -4, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290993

/-! ## A290993.P13835480210474418144

`A024493(n+1)-(A227430(n)+A024493(n))`
-/

namespace A290993.P13835480210474418144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 (n + 1) - (A227430 n + A024493 n)

end

end A290993.P13835480210474418144

namespace A290993

/-- `A024493(n+1)-(A227430(n)+A024493(n))` -/
def P13835480210474418144.Spec : Prop :=
  ∀ n, P13835480210474418144.a n = A290993 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13835480210474418144.correct : P13835480210474418144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290993, Nat.add_sub_cancel, A290993.P13835480210474418144.a, A290993.P13518551992393626238.a, A024493, A024493.P11628047555256374901.a, A227430, A227430.P17273937547975428656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, -3, 3, -1] [1, -6, 15, -20, 15, -6] [1] [1, -6, 15, -20, 15, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A290993

/-!
# A290994: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S^7.

The programs for A290994, the canonical program `A290994.P15528206589518788618` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290994 has offset 0).

The definition of A290994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290994.P15528206589518788618

`ogf(x^6/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-2x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290994

/-- `ogf(x^6/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-2x^7))` -/
def P15528206589518788618.Spec : Prop :=
  ∀ n, P15528206589518788618.a n = A290994 n

theorem P15528206589518788618.correct : P15528206589518788618.Spec := by
  intro n
  simp only [A290994]

end A290994

/-! ## A290994.P5963015372964323126

`Δ[A306852(n)]`
-/

namespace A290994.P5963015372964323126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290994.P5963015372964323126

namespace A290994

/-- `Δ[A306852(n)]` -/
def P5963015372964323126.Spec : Prop :=
  ∀ n, P5963015372964323126.a n = A290994 n

end A290994

/-! ## A290994.P94907365235791220

`A306852(n+1)-A306852(n)`
-/

namespace A290994.P94907365235791220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306852 (n + 1) - A306852 n

end

end A290994.P94907365235791220

namespace A290994

/-- `A306852(n+1)-A306852(n)` -/
def P94907365235791220.Spec : Prop :=
  ∀ n, P94907365235791220.a n = A290994 n

end A290994

/-! ## A290994.P14338186451660851298

`Δ[∑{#}[floor(n/7), C(n, 7*#)]]`
-/

namespace A290994.P14338186451660851298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, Nat.choose n (7 * k)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A290994.P14338186451660851298

namespace A290994

/-- `Δ[∑{#}[floor(n/7), C(n, 7*#)]]` -/
def P14338186451660851298.Spec : Prop :=
  ∀ n, P14338186451660851298.a n = A290994 n

end A290994

/-! ## A290994.P11977062894951345376

`Δ[∑{d}[A000079(n+1), C(n, 7*#)]]`
-/

namespace A290994.P11977062894951345376
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, Nat.choose n (7 * d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A290994.P11977062894951345376

namespace A290994

/-- `Δ[∑{d}[A000079(n+1), C(n, 7*#)]]` -/
def P11977062894951345376.Spec : Prop :=
  ∀ n, P11977062894951345376.a n = A290994 n

end A290994

/-!
# A290995: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S^8.

The programs for A290995, the canonical program `A290995.P16172992968024646523` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290995 has offset 0).

The definition of A290995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290995.P16172992968024646523

`ogf(x^7/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290995

/-- `ogf(x^7/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7))` -/
def P16172992968024646523.Spec : Prop :=
  ∀ n, P16172992968024646523.a n = A290995 n

theorem P16172992968024646523.correct : P16172992968024646523.Spec := by
  intro n
  simp only [A290995]

end A290995

/-! ## A290995.P11307856887322754383

`Δ[A306859(n)]`
-/

namespace A290995.P11307856887322754383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290995.P11307856887322754383

namespace A290995

/-- `Δ[A306859(n)]` -/
def P11307856887322754383.Spec : Prop :=
  ∀ n, P11307856887322754383.a n = A290995 n

end A290995

/-! ## A290995.P11415019161297025892

`A306859(n+1)-A306859(n)`
-/

namespace A290995.P11415019161297025892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306859 (n + 1) - A306859 n

end

end A290995.P11415019161297025892

namespace A290995

/-- `A306859(n+1)-A306859(n)` -/
def P11415019161297025892.Spec : Prop :=
  ∀ n, P11415019161297025892.a n = A290995 n

end A290995

/-! ## A290995.P9942080749683559377

`Δ[A306846(A000217(n+7)+n)]`
-/

namespace A290995.P9942080749683559377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306846 (A000217 (n + 7) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290995.P9942080749683559377

namespace A290995

/-- `Δ[A306846(A000217(n+7)+n)]` -/
def P9942080749683559377.Spec : Prop :=
  ∀ n, P9942080749683559377.a n = A290995 n

end A290995

/-! ## A290995.P11829844767030773257

`A140201(C(n, 7))`
-/

namespace A290995.P11829844767030773257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140201 (Nat.choose n 7)

end

end A290995.P11829844767030773257

namespace A290995

/-- `A140201(C(n, 7))` -/
def P11829844767030773257.Spec : Prop :=
  ∀ n, P11829844767030773257.a n = A290995 n

end A290995

/-!
# A290996: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^4.

The programs for A290996, the canonical program `A290996.P4253154922583032520` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290996 has offset 0).

The definition of A290996 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290996.P7907456675947730545

`ogf((1-3x+3x^2)/(1-5x+9x^2-7x^3+x^4))`
-/

namespace A290996.P7907456675947730545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3] [1, -5, 9, -7, 1] n

end

end A290996.P7907456675947730545

namespace A290996

/-- `ogf((1-3x+3x^2)/(1-5x+9x^2-7x^3+x^4))` -/
def P7907456675947730545.Spec : Prop :=
  ∀ n, P7907456675947730545.a n = A290996 n

/-- Found by the tactic `generating_function`. -/
theorem P7907456675947730545.correct : P7907456675947730545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290996, Nat.add_sub_cancel, A290996.P7907456675947730545.a, A290996.P4253154922583032520.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290996

/-! ## A290996.P4253154922583032520

`5*a(n-1)-9*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290996

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-a(n-4)` -/
def P4253154922583032520.Spec : Prop :=
  ∀ n, P4253154922583032520.a n = A290996 n

theorem P4253154922583032520.correct : P4253154922583032520.Spec := by
  intro n
  simp only [A290996]

end A290996

/-! ## A290996.P10876821348479766767

`∑{#}[n+1, C(n+1, #)*A079974(#)]`
-/

namespace A290996.P10876821348479766767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A079974 k

end

end A290996.P10876821348479766767

namespace A290996

/-- `∑{#}[n+1, C(n+1, #)*A079974(#)]` -/
def P10876821348479766767.Spec : Prop :=
  ∀ n, P10876821348479766767.a n = A290996 n

end A290996

/-! ## A290996.P3179610466977303379

`∑[A238655(n+1)+A099741(A383324(n+1))]`
-/

namespace A290996.P3179610466977303379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238655 (n + 1) + A099741 (A383324 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290996.P3179610466977303379

namespace A290996

/-- `∑[A238655(n+1)+A099741(A383324(n+1))]` -/
def P3179610466977303379.Spec : Prop :=
  ∀ n, P3179610466977303379.a n = A290996 n

end A290996

/-!
# A290997: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S^3 - S^6.

The programs for A290997, the canonical program `A290997.P1345601337863139000` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290997 has offset 0).

The definition of A290997 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290997.P1345601337863139000

`ogf((x^2-3x^3+3x^4)/(1-6x+15x^2-21x^3+18x^4-9x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290997

/-- `ogf((x^2-3x^3+3x^4)/(1-6x+15x^2-21x^3+18x^4-9x^5+x^6))` -/
def P1345601337863139000.Spec : Prop :=
  ∀ n, P1345601337863139000.a n = A290997 n

theorem P1345601337863139000.correct : P1345601337863139000.Spec := by
  intro n
  simp only [A290997]

end A290997

/-! ## A290997.P18409792947227429750

`Δ[A028310(Δ[A352879(n)])]`
-/

namespace A290997.P18409792947227429750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352879 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290997.P18409792947227429750

namespace A290997

/-- `Δ[A028310(Δ[A352879(n)])]` -/
def P18409792947227429750.Spec : Prop :=
  ∀ n, P18409792947227429750.a n = A290997 n

end A290997

/-! ## A290997.P10400417372997299811

`A052103(n)+A014049(A000110(n))`
-/

namespace A290997.P10400417372997299811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052103 n + A014049 (A000110 n).toNat

end

end A290997.P10400417372997299811

namespace A290997

/-- `A052103(n)+A014049(A000110(n))` -/
def P10400417372997299811.Spec : Prop :=
  ∀ n, P10400417372997299811.a n = A290997 n

end A290997

/-! ## A290997.P13151228825054234536

`A071626(A107591(n))+A000389(n)`
-/

namespace A290997.P13151228825054234536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071626 (A107591 n).toNat + A000389 n

end

end A290997.P13151228825054234536

namespace A290997

/-- `A071626(A107591(n))+A000389(n)` -/
def P13151228825054234536.Spec : Prop :=
  ∀ n, P13151228825054234536.a n = A290997 n

end A290997

/-! ## A290997.P1522614235662887363

`A156624(A322802(n)+A177510(n))`
-/

namespace A290997.P1522614235662887363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156624 (A322802 n + A177510 n).toNat

end

end A290997.P1522614235662887363

namespace A290997

/-- `A156624(A322802(n)+A177510(n))` -/
def P1522614235662887363.Spec : Prop :=
  ∀ n, P1522614235662887363.a n = A290997 n

end A290997

/-!
# A290998: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S^3 - S^4.

The programs for A290998, the canonical program `A290998.P9975287325808219646` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290998 has offset 0).

The definition of A290998 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290998.P13381954420949928077

`ogf(x^2/(1-4x+6x^2-5x^3+x^4))`
-/

namespace A290998.P13381954420949928077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -4, 6, -5, 1] n

end

end A290998.P13381954420949928077

namespace A290998

/-- `ogf(x^2/(1-4x+6x^2-5x^3+x^4))` -/
def P13381954420949928077.Spec : Prop :=
  ∀ n, P13381954420949928077.a n = A290998 n

/-- Found by the tactic `generating_function`. -/
theorem P13381954420949928077.correct : P13381954420949928077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290998, Nat.add_sub_cancel, A290998.P13381954420949928077.a, A290998.P9975287325808219646.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290998

/-! ## A290998.P9975287325808219646

`4*a(n-1)-6*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290998

/-- `4*a(n-1)-6*a(n-2)+5*a(n-3)-a(n-4)` -/
def P9975287325808219646.Spec : Prop :=
  ∀ n, P9975287325808219646.a n = A290998 n

theorem P9975287325808219646.correct : P9975287325808219646.Spec := by
  intro n
  simp only [A290998]

end A290998

/-! ## A290998.P12087877643017955061

`Δ[A099099(n)]`
-/

namespace A290998.P12087877643017955061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P12087877643017955061

namespace A290998

/-- `Δ[A099099(n)]` -/
def P12087877643017955061.Spec : Prop :=
  ∀ n, P12087877643017955061.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12087877643017955061.correct : P12087877643017955061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P12087877643017955061.f1, A290998.P12087877643017955061.a, A290998.P9975287325808219646.a] [A099099, A099099.P5331076617350821600.a, A017817, A017817.P4242853834404923870.a]

end A290998

/-! ## A290998.P18057050414844358286

`A122514(2*n)`
-/

namespace A290998.P18057050414844358286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122514 (2 * n)

end

end A290998.P18057050414844358286

namespace A290998

/-- `A122514(2*n)` -/
def P18057050414844358286.Spec : Prop :=
  ∀ n, P18057050414844358286.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18057050414844358286.correct : P18057050414844358286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P18057050414844358286.a, A290998.P9975287325808219646.a] [A122514, A122514.P9485789262691883182.a]

end A290998

/-! ## A290998.P16839149131220030866

`Δ[A017817(4*n)]`
-/

namespace A290998.P16839149131220030866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P16839149131220030866

namespace A290998

/-- `Δ[A017817(4*n)]` -/
def P16839149131220030866.Spec : Prop :=
  ∀ n, P16839149131220030866.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16839149131220030866.correct : P16839149131220030866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P16839149131220030866.f1, A290998.P16839149131220030866.a, A290998.P9975287325808219646.a] [A017817, A017817.P4242853834404923870.a]

end A290998

/-! ## A290998.P10141293882851267501

`A017817(4*n+1)`
-/

namespace A290998.P10141293882851267501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (4 * n + 1)

end

end A290998.P10141293882851267501

namespace A290998

/-- `A017817(4*n+1)` -/
def P10141293882851267501.Spec : Prop :=
  ∀ n, P10141293882851267501.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10141293882851267501.correct : P10141293882851267501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P10141293882851267501.a, A290998.P9975287325808219646.a] [A017817, A017817.P4242853834404923870.a]

end A290998

/-! ## A290998.P15460115270010948729

`A127838(4*n+6)`
-/

namespace A290998.P15460115270010948729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (4 * n + 6)

end

end A290998.P15460115270010948729

namespace A290998

/-- `A127838(4*n+6)` -/
def P15460115270010948729.Spec : Prop :=
  ∀ n, P15460115270010948729.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15460115270010948729.correct : P15460115270010948729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P15460115270010948729.a, A290998.P9975287325808219646.a] [A127838, A127838.P14786684091954905119.a]

end A290998

/-! ## A290998.P467659867632943861

`Δ[A175790(4*n+3)]`
-/

namespace A290998.P467659867632943861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175790 (4 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P467659867632943861

namespace A290998

/-- `Δ[A175790(4*n+3)]` -/
def P467659867632943861.Spec : Prop :=
  ∀ n, P467659867632943861.a n = A290998 n

end A290998

/-! ## A290998.P13461522510264671377

`A099099(n+1)-A099099(n)`
-/

namespace A290998.P13461522510264671377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099099 (n + 1) - A099099 n

end

end A290998.P13461522510264671377

namespace A290998

/-- `A099099(n+1)-A099099(n)` -/
def P13461522510264671377.Spec : Prop :=
  ∀ n, P13461522510264671377.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13461522510264671377.correct : P13461522510264671377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P13461522510264671377.a, A290998.P9975287325808219646.a] [A099099, A099099.P5331076617350821600.a, A017817, A017817.P4242853834404923870.a]

end A290998

/-! ## A290998.P11277445420948764032

`Δ[A127838(Δ[A005891(n)]-n)]`
-/

namespace A290998.P11277445420948764032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (f2 (n + 1) - f2 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P11277445420948764032

namespace A290998

/-- `Δ[A127838(Δ[A005891(n)]-n)]` -/
def P11277445420948764032.Spec : Prop :=
  ∀ n, P11277445420948764032.a n = A290998 n

end A290998

/-! ## A290998.P12290670162445889227

`Δ[A127838(Δ[A028895(n)]-n)]`
-/

namespace A290998.P12290670162445889227
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028895 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (f2 (n + 1) - f2 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P12290670162445889227

namespace A290998

/-- `Δ[A127838(Δ[A028895(n)]-n)]` -/
def P12290670162445889227.Spec : Prop :=
  ∀ n, P12290670162445889227.a n = A290998 n

end A290998

/-! ## A290998.P17198813181959917256

`∑[A127838(A008585(n+1)+n)]`
-/

namespace A290998.P17198813181959917256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (A008585 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A290998.P17198813181959917256

namespace A290998

/-- `∑[A127838(A008585(n+1)+n)]` -/
def P17198813181959917256.Spec : Prop :=
  ∀ n, P17198813181959917256.a n = A290998 n

end A290998

/-! ## A290998.P6009350731536761846

`A062200(2*n)-A062200(A004275(n))`
-/

namespace A290998.P6009350731536761846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062200 (2 * n) - A062200 (A004275 n).toNat

end

end A290998.P6009350731536761846

namespace A290998

/-- `A062200(2*n)-A062200(A004275(n))` -/
def P6009350731536761846.Spec : Prop :=
  ∀ n, P6009350731536761846.a n = A290998 n

end A290998

/-! ## A290998.P15017000108539806522

`Δ[Δ[A137166(n)]-A137166(n)]`
-/

namespace A290998.P15017000108539806522
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137166 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A137166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P15017000108539806522

namespace A290998

/-- `Δ[Δ[A137166(n)]-A137166(n)]` -/
def P15017000108539806522.Spec : Prop :=
  ∀ n, P15017000108539806522.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15017000108539806522.correct : P15017000108539806522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P15017000108539806522.f2, A290998.P15017000108539806522.f1, A290998.P15017000108539806522.a, A290998.P9975287325808219646.a] [A137166, A137166.P422244817033812280.a]

end A290998

/-! ## A290998.P6032082786191789192

`Δ[Δ[A027947(2*n+1)]-A027947(2*n+1)]`
-/

namespace A290998.P6032082786191789192
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027947 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A027947 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P6032082786191789192

namespace A290998

/-- `Δ[Δ[A027947(2*n+1)]-A027947(2*n+1)]` -/
def P6032082786191789192.Spec : Prop :=
  ∀ n, P6032082786191789192.a n = A290998 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6032082786191789192.correct : P6032082786191789192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290998] [A290998.P6032082786191789192.f2, A290998.P6032082786191789192.f1, A290998.P6032082786191789192.a, A290998.P9975287325808219646.a] [A027947, A027947.P16737674988158166657.a]

end A290998

/-! ## A290998.P4646046414189712512

`Δ[A027959(2*(n+1))-Δ[A027959(2*n+1)]]`
-/

namespace A290998.P4646046414189712512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027959 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027959 (2 * (n + 1)) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290998.P4646046414189712512

namespace A290998

/-- `Δ[A027959(2*(n+1))-Δ[A027959(2*n+1)]]` -/
def P4646046414189712512.Spec : Prop :=
  ∀ n, P4646046414189712512.a n = A290998 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4646046414189712512.correct : P4646046414189712512.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A290998] [A290998.P4646046414189712512.f2, A290998.P4646046414189712512.f1, A290998.P4646046414189712512.a, A290998.P9975287325808219646.a] [A027959, A027959.P3404195364708109400.a]

end A290998

/-! ## A290998.P1219290237903173215

`∑{#}[n+1, C(n+1, #)*A175790(#)]`
-/

namespace A290998.P1219290237903173215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A175790 k

end

end A290998.P1219290237903173215

namespace A290998

/-- `∑{#}[n+1, C(n+1, #)*A175790(#)]` -/
def P1219290237903173215.Spec : Prop :=
  ∀ n, P1219290237903173215.a n = A290998 n

end A290998

/-!
# A290999: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 6*S^2.

The programs for A290999, the canonical program `A290999.P1271336574542165257` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A290999 has offset 0).

The definition of A290999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A290999.P18429988105318166932

`ogf(6x/(1-2x-5x^2))`
-/

namespace A290999.P18429988105318166932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -2, -5] n

end

end A290999.P18429988105318166932

namespace A290999

/-- `ogf(6x/(1-2x-5x^2))` -/
def P18429988105318166932.Spec : Prop :=
  ∀ n, P18429988105318166932.a n = A290999 n

/-- Found by the tactic `generating_function`. -/
theorem P18429988105318166932.correct : P18429988105318166932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A290999, Nat.add_sub_cancel, A290999.P18429988105318166932.a, A290999.P1271336574542165257.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A290999

/-! ## A290999.P1271336574542165257

`2*a(n-1)+5*a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A290999

/-- `2*a(n-1)+5*a(n-2)` -/
def P1271336574542165257.Spec : Prop :=
  ∀ n, (P1271336574542165257.a n : ℤ) = A290999 n

theorem P1271336574542165257.correct : P1271336574542165257.Spec := by
  intro n
  simp only [A290999]

end A290999

/-! ## A290999.P2393794315792423537

`6*A002532(n)`
-/

namespace A290999.P2393794315792423537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A002532 n

end

end A290999.P2393794315792423537

namespace A290999

/-- `6*A002532(n)` -/
def P2393794315792423537.Spec : Prop :=
  ∀ n, P2393794315792423537.a n = A290999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2393794315792423537.correct : P2393794315792423537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290999] [A290999.P2393794315792423537.a, A290999.P1271336574542165257.a] [A002532, A002532.P11617803746049927736.a]

end A290999

/-! ## A290999.P13604865246014468673

`sqrt(3/2)*((1+sqrt(6))^n-(1-sqrt(6))^n)`
-/

namespace A290999.P13604865246014468673
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((3 : ℚ) / 2 : ℝ) * ((1 + Real.sqrt (6 : ℝ)) ^ n - (1 - Real.sqrt (6 : ℝ)) ^ n)

end

end A290999.P13604865246014468673

namespace A290999

/-- `sqrt(3/2)*((1+sqrt(6))^n-(1-sqrt(6))^n)` -/
def P13604865246014468673.Spec : Prop :=
  ∀ n, P13604865246014468673.a n = (A290999 n : ℝ)

end A290999

/-! ## A290999.P15397304086443660163

`3*a(n-1)-(a(n-1)-5*a(n-2))` with `a(0)=0, a(1)=6`
-/

namespace A290999.P15397304086443660163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 6] fun n a =>
  3 * a (n - 1) - (a (n - 1) - 5 * a (n - 2))

end

end A290999.P15397304086443660163

namespace A290999

/-- `3*a(n-1)-(a(n-1)-5*a(n-2))` -/
def P15397304086443660163.Spec : Prop :=
  ∀ n, P15397304086443660163.a n = A290999 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15397304086443660163.correct : P15397304086443660163.Spec := by
  sequence_tactic Tactics.keepers_merged [A290999] [A290999.P15397304086443660163.a, A290999.P1271336574542165257.a] []

end A290999

/-! ## A290999.P18374500065560460498

`Δ[A002533(n)]`
-/

namespace A290999.P18374500065560460498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002533 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A290999.P18374500065560460498

namespace A290999

/-- `Δ[A002533(n)]` -/
def P18374500065560460498.Spec : Prop :=
  ∀ n, P18374500065560460498.a n = A290999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18374500065560460498.correct : P18374500065560460498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290999] [A290999.P18374500065560460498.f1, A290999.P18374500065560460498.a, A290999.P1271336574542165257.a] [A002533, A002533.P3464346759935259799.a]

end A290999

/-! ## A290999.P11344948861727874027

`4*A083695(n)/2`
-/

namespace A290999.P11344948861727874027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A083695 n : ℚ) / 2

end

end A290999.P11344948861727874027

namespace A290999

/-- `4*A083695(n)/2` -/
def P11344948861727874027.Spec : Prop :=
  ∀ n, P11344948861727874027.a n = (A290999 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11344948861727874027.correct : P11344948861727874027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290999] [A290999.P11344948861727874027.a, A290999.P1271336574542165257.a] [A083695, A083695.P13792313098206864076.a]

end A290999

/-! ## A290999.P2583404960639652437

`A083695(n)+A083695(n)`
-/

namespace A290999.P2583404960639652437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083695 n + A083695 n

end

end A290999.P2583404960639652437

namespace A290999

/-- `A083695(n)+A083695(n)` -/
def P2583404960639652437.Spec : Prop :=
  ∀ n, P2583404960639652437.a n = A290999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2583404960639652437.correct : P2583404960639652437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290999] [A290999.P2583404960639652437.a, A290999.P1271336574542165257.a] [A083695, A083695.P13792313098206864076.a]

end A290999

/-! ## A290999.P1392758047318505495

`lcm(A083694(n), A083695(n))`
-/

namespace A290999.P1392758047318505495
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A083694 n) (A083695 n)

end

end A290999.P1392758047318505495

namespace A290999

/-- `lcm(A083694(n), A083695(n))` -/
def P1392758047318505495.Spec : Prop :=
  ∀ n, (P1392758047318505495.a n : ℤ) = A290999 n

end A290999

/-! ## A290999.P11158165129728406380

`A002533(n+1)-A002533(n)`
-/

namespace A290999.P11158165129728406380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002533 (n + 1) - A002533 n

end

end A290999.P11158165129728406380

namespace A290999

/-- `A002533(n+1)-A002533(n)` -/
def P11158165129728406380.Spec : Prop :=
  ∀ n, P11158165129728406380.a n = A290999 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11158165129728406380.correct : P11158165129728406380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A290999] [A290999.P11158165129728406380.a, A290999.P1271336574542165257.a] [A002533, A002533.P3464346759935259799.a]

end A290999

