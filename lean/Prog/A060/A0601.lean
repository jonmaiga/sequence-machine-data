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
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
# A060100: Fifth column (m=4) of triangle A060098.

The programs for A060100, the canonical program `A060100.P11917962020534609819` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060100 has offset 0).

The definition of A060100 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060100.P7601052546392282857

`ogf(1/(1-5x+6x^2+10x^3-29x^4+9x^5+36x^6-36x^7-9x^8+29x^9-10x^10-6x^11+5x^12-x^13))`
-/

namespace A060100.P7601052546392282857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 6, 10, -29, 9, 36, -36, -9, 29, -10, -6, 5, -1] n

end

end A060100.P7601052546392282857

namespace A060100

/-- `ogf(1/(1-5x+6x^2+10x^3-29x^4+9x^5+36x^6-36x^7-9x^8+29x^9-10x^10-6x^11+5x^12-x^13))` -/
def P7601052546392282857.Spec : Prop :=
  ∀ n, P7601052546392282857.a n = A060100 n

end A060100

/-! ## A060100.P11917962020534609819

`(5*a(n-1)+(n+11)*a(n-2))/n` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060100

/-- `(5*a(n-1)+(n+11)*a(n-2))/n` -/
def P11917962020534609819.Spec : Prop :=
  ∀ n, P11917962020534609819.a n = (A060100 n : ℚ)

end A060100

/-! ## A060100.P10237025241374738063

`∑[A038164(n)]`
-/

namespace A060100.P10237025241374738063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P10237025241374738063

namespace A060100

/-- `∑[A038164(n)]` -/
def P10237025241374738063.Spec : Prop :=
  ∀ n, P10237025241374738063.a n = A060100 n

end A060100

/-! ## A060100.P13333873159014556615

`∑[∑[A299336(n)]]`
-/

namespace A060100.P13333873159014556615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299336 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P13333873159014556615

namespace A060100

/-- `∑[∑[A299336(n)]]` -/
def P13333873159014556615.Spec : Prop :=
  ∀ n, P13333873159014556615.a n = A060100 n

end A060100

/-! ## A060100.P18383436448397916788

`∑[∑[∑[A177747(n)]]]`
-/

namespace A060100.P18383436448397916788
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177747 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P18383436448397916788

namespace A060100

/-- `∑[∑[∑[A177747(n)]]]` -/
def P18383436448397916788.Spec : Prop :=
  ∀ n, P18383436448397916788.a n = A060100 n

end A060100

/-! ## A060100.P6533366793697783477

`∑[∑[∑[∑[A189976(n+8)]]]]`
-/

namespace A060100.P6533366793697783477
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189976 (n + 8)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P6533366793697783477

namespace A060100

/-- `∑[∑[∑[∑[A189976(n+8)]]]]` -/
def P6533366793697783477.Spec : Prop :=
  ∀ n, P6533366793697783477.a n = A060100 n

end A060100

/-! ## A060100.P15789970349181440058

`∑[∑[A060099(n)-a(n-1)]]` with `a(0)=1`
-/

namespace A060100.P15789970349181440058
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A060099 n - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P15789970349181440058

namespace A060100

/-- `∑[∑[A060099(n)-a(n-1)]]` -/
def P15789970349181440058.Spec : Prop :=
  ∀ n, P15789970349181440058.a n = A060100 n

end A060100

/-! ## A060100.P9729782399839879783

`∑[∑[A038163(n)+a(n-2)]]` with `a(0)=1, a(1)=3`
-/

namespace A060100.P9729782399839879783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  A038163 n + f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P9729782399839879783

namespace A060100

/-- `∑[∑[A038163(n)+a(n-2)]]` -/
def P9729782399839879783.Spec : Prop :=
  ∀ n, P9729782399839879783.a n = A060100 n

end A060100

/-! ## A060100.P10450963336794447568

`∪[A060104(n), A060558(n)]`
-/

namespace A060100.P10450963336794447568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060104 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060558 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060100.P10450963336794447568

namespace A060100

/-- `∪[A060104(n), A060558(n)]` -/
def P10450963336794447568.Spec : Prop :=
  ∀ n, (P10450963336794447568.a n : ℤ) = A060100 n

end A060100

/-! ## A060100.P11599505294319472004

`∑[∑[A188316(A166136(n+2)-3)]]`
-/

namespace A060100.P11599505294319472004
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188316 (A166136 (n + 2) - 3).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060100.P11599505294319472004

namespace A060100

/-- `∑[∑[A188316(A166136(n+2)-3)]]` -/
def P11599505294319472004.Spec : Prop :=
  ∀ n, P11599505294319472004.a n = A060100 n

end A060100

/-!
# A060101: Sixth column (m=5) of triangle A060098.

The programs for A060101, the canonical program `A060101.P124652317627359129` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060101 has offset 0).

The definition of A060101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060101.P124652317627359129

`ogf(1/(1-6x+10x^2+10x^3-50x^4+34x^5+66x^6-110x^7+110x^9-66x^10-34x^11+50x^12-10x^13-10x^14+6x^15-x^16))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060101

/-- `ogf(1/(1-6x+10x^2+10x^3-50x^4+34x^5+66x^6-110x^7+110x^9-66x^10-34x^11+50x^12-10x^13-10x^14+6x^15-x^16))` -/
def P124652317627359129.Spec : Prop :=
  ∀ n, P124652317627359129.a n = A060101 n

theorem P124652317627359129.correct : P124652317627359129.Spec := by
  intro n
  simp only [A060101]

end A060101

/-! ## A060101.P6144054388817537936

`∑[A038165(n)]`
-/

namespace A060101.P6144054388817537936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038165 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060101.P6144054388817537936

namespace A060101

/-- `∑[A038165(n)]` -/
def P6144054388817537936.Spec : Prop :=
  ∀ n, P6144054388817537936.a n = A060101 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6144054388817537936.correct : P6144054388817537936.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060101, Nat.add_sub_cancel, A060101.P6144054388817537936.f1, A060101.P6144054388817537936.a, A060101.P124652317627359129.a, A038165, A038165.P4636053658401242888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 16 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 16) [1] [1, -6, 10, 10, -50, 34, 66, -110, 0, 110, -66, -34, 50, -10, -10, 6, -1] [1] [1, -6, 10, 10, -50, 34, 66, -110, 0, 110, -66, -34, 50, -10, -10, 6, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 16 - 1 = m + 15 by omega, show m + 16 - 2 = m + 14 by omega, show m + 16 - 3 = m + 13 by omega, show m + 16 - 4 = m + 12 by omega, show m + 16 - 5 = m + 11 by omega, show m + 16 - 6 = m + 10 by omega, show m + 16 - 7 = m + 9 by omega, show m + 16 - 8 = m + 8 by omega, show m + 16 - 9 = m + 7 by omega, show m + 16 - 10 = m + 6 by omega, show m + 16 - 11 = m + 5 by omega, show m + 16 - 12 = m + 4 by omega, show m + 16 - 13 = m + 3 by omega, show m + 16 - 14 = m + 2 by omega, show m + 16 - 15 = m + 1 by omega, show m + 16 - 16 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 16) [1] [1, -5, 5, 15, -35, -1, 65, -45, -45, 65, -1, -35, 15, 5, -5, 1] [1] [1, -5, 5, 15, -35, -1, 65, -45, -45, 65, -1, -35, 15, 5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 16 - 1 = m + 15 by omega, show m + 16 - 2 = m + 14 by omega, show m + 16 - 3 = m + 13 by omega, show m + 16 - 4 = m + 12 by omega, show m + 16 - 5 = m + 11 by omega, show m + 16 - 6 = m + 10 by omega, show m + 16 - 7 = m + 9 by omega, show m + 16 - 8 = m + 8 by omega, show m + 16 - 9 = m + 7 by omega, show m + 16 - 10 = m + 6 by omega, show m + 16 - 11 = m + 5 by omega, show m + 16 - 12 = m + 4 by omega, show m + 16 - 13 = m + 3 by omega, show m + 16 - 14 = m + 2 by omega, show m + 16 - 15 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060101

/-! ## A060101.P11711234287835574962

`∑[∑[∑[∑[A299337(n)]]]]`
-/

namespace A060101.P11711234287835574962
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299337 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060101.P11711234287835574962

namespace A060101

/-- `∑[∑[∑[∑[A299337(n)]]]]` -/
def P11711234287835574962.Spec : Prop :=
  ∀ n, P11711234287835574962.a n = A060101 n

end A060101

/-! ## A060101.P3914652191513518025

`∑[∑[A060100(n)-a(n-1)]]` with `a(0)=1`
-/

namespace A060101.P3914652191513518025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A060100 n - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060101.P3914652191513518025

namespace A060101

/-- `∑[∑[A060100(n)-a(n-1)]]` -/
def P3914652191513518025.Spec : Prop :=
  ∀ n, P3914652191513518025.a n = A060101 n

end A060101

/-! ## A060101.P13945853637968649880

`∑[∪[A059601(n), A059602(n)]]`
-/

namespace A060101.P13945853637968649880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059601 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059602 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060101.P13945853637968649880

namespace A060101

/-- `∑[∪[A059601(n), A059602(n)]]` -/
def P13945853637968649880.Spec : Prop :=
  ∀ n, (P13945853637968649880.a n : ℤ) = A060101 n

end A060101

/-! ## A060101.P11219557524966337951

`A038165(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A060101.P11219557524966337951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038165 n + a (A023443 n).toNat

end

end A060101.P11219557524966337951

namespace A060101

/-- `A038165(n)+a(A023443(n))` -/
def P11219557524966337951.Spec : Prop :=
  ∀ n, P11219557524966337951.a n = A060101 n

end A060101

/-! ## A060101.P1262938649566286781

`∑[2*A054498(n)]-A054498(n)`
-/

namespace A060101.P1262938649566286781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054498 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A054498 n

end

end A060101.P1262938649566286781

namespace A060101

/-- `∑[2*A054498(n)]-A054498(n)` -/
def P1262938649566286781.Spec : Prop :=
  ∀ n, P1262938649566286781.a n = A060101 n

end A060101

/-! ## A060101.P15378303741543851352

`A060098(A167499(n+4))`
-/

namespace A060101.P15378303741543851352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060098 (A167499 (n + 4)).toNat

end

end A060101.P15378303741543851352

namespace A060101

/-- `A060098(A167499(n+4))` -/
def P15378303741543851352.Spec : Prop :=
  ∀ n, P15378303741543851352.a n = A060101 n

end A060101

/-!
# A060102: Bisection of triangle A060098: even-indexed members of column sequences of A060098 (not counting leading zeros).

The programs for A060102, the canonical program `A060102.P12259269621876313844` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060102 has offset 0).

The definition of A060102 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060102.P12259269621876313844

`A060098(C(2*row(n)-col(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060102

/-- `A060098(C(2*row(n)-col(n)+1, 2)+col(n))` -/
def P12259269621876313844.Spec : Prop :=
  ∀ n, P12259269621876313844.a n = A060102 n

theorem P12259269621876313844.correct : P12259269621876313844.Spec := by
  intro n
  simp only [A060102]

end A060102

/-! ## A060102.P12855420483485418090

`A276696(eq[0, A221396(n+1)])`
-/

namespace A060102.P12855420483485418090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276696 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A060102.P12855420483485418090

namespace A060102

/-- `A276696(eq[0, A221396(n+1)])` -/
def P12855420483485418090.Spec : Prop :=
  ∀ n, P12855420483485418090.a n = A060102 n

end A060102

/-!
# A060103: Fourth column (m=3) of triangle A060102.

The programs for A060103, the canonical program `A060103.P267985002561066742` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060103 has offset 0).

The definition of A060103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060103.P6939029732969926924

`ogf((1+6x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A060103.P6939029732969926924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A060103.P6939029732969926924

namespace A060103

/-- `ogf((1+6x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P6939029732969926924.Spec : Prop :=
  ∀ n, P6939029732969926924.a n = A060103 n

end A060103

/-! ## A060103.P267985002561066742

`(4*n²+20*n+15)*C(n+4, 4)/15`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060103

/-- `(4*n²+20*n+15)*C(n+4, 4)/15` -/
def P267985002561066742.Spec : Prop :=
  ∀ n, P267985002561066742.a n = (A060103 n : ℚ)

end A060103

/-! ## A060103.P8756008658983047170

`∑[∑[∑[∑[Δ[n²]²]]]]`
-/

namespace A060103.P8756008658983047170
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f5 (n + 1) : ℤ) - (f5 n : ℤ)) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060103.P8756008658983047170

namespace A060103

/-- `∑[∑[∑[∑[Δ[n²]²]]]]` -/
def P8756008658983047170.Spec : Prop :=
  ∀ n, P8756008658983047170.a n = A060103 n

end A060103

/-! ## A060103.P3358398110326842315

`abs(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` with `a(0)=1, a(1)=8`
-/

namespace A060103.P3358398110326842315
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f5 =>
  f5 (n - 1) + 8

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060103.P3358398110326842315

namespace A060103

/-- `abs(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` -/
def P3358398110326842315.Spec : Prop :=
  ∀ n, (P3358398110326842315.a n : ℤ) = A060103 n

end A060103

/-! ## A060103.P152686565907418370

`floor(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` with `a(0)=1, a(1)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A060103.P152686565907418370
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f5 =>
  f5 (n - 1) + 8

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060103.P152686565907418370

namespace A060103

/-- `floor(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` -/
def P152686565907418370.Spec : Prop :=
  ∀ n, (P152686565907418370.a n : ℤ) = A060103 n

end A060103

/-! ## A060103.P8873957375169532794

`ceil(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` with `a(0)=1, a(1)=8`

`ceil` is left out, it is the identity on integers.
-/

namespace A060103.P8873957375169532794
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f5 =>
  f5 (n - 1) + 8

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060103.P8873957375169532794

namespace A060103

/-- `ceil(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` -/
def P8873957375169532794.Spec : Prop :=
  ∀ n, (P8873957375169532794.a n : ℤ) = A060103 n

end A060103

/-! ## A060103.P4749357534849207287

`round(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` with `a(0)=1, a(1)=8`

`round` is left out, it is the identity on integers.
-/

namespace A060103.P4749357534849207287
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f5 =>
  f5 (n - 1) + 8

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060103.P4749357534849207287

namespace A060103

/-- `round(∑[∑[∑[∑[∑[a(n-1)+8]]]]])` -/
def P4749357534849207287.Spec : Prop :=
  ∀ n, (P4749357534849207287.a n : ℤ) = A060103 n

end A060103

/-! ## A060103.P2973448295964995295

`∑[∑[∑[(2*n+1)²]]]+a(n-1)` with `a(0)=1`
-/

namespace A060103.P2973448295964995295
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A060103.P2973448295964995295

namespace A060103

/-- `∑[∑[∑[(2*n+1)²]]]+a(n-1)` -/
def P2973448295964995295.Spec : Prop :=
  ∀ n, (P2973448295964995295.a n : ℤ) = A060103 n

end A060103

/-! ## A060103.P16503404077304935940

`A166842(n+1)-A001296(n)`
-/

namespace A060103.P16503404077304935940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166842 (n + 1) - A001296 n

end

end A060103.P16503404077304935940

namespace A060103

/-- `A166842(n+1)-A001296(n)` -/
def P16503404077304935940.Spec : Prop :=
  ∀ n, P16503404077304935940.a n = A060103 n

end A060103

/-! ## A060103.P16321395867800747417

`A050404(n)-A277935(n+1)/2`
-/

namespace A060103.P16321395867800747417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050404 n : ℚ) - (A277935 (n + 1) : ℚ) / 2

end

end A060103.P16321395867800747417

namespace A060103

/-- `A050404(n)-A277935(n+1)/2` -/
def P16321395867800747417.Spec : Prop :=
  ∀ n, P16321395867800747417.a n = (A060103 n : ℚ)

end A060103

/-! ## A060103.P13185134579922817427

`A060099(2*n)`
-/

namespace A060103.P13185134579922817427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060099 (2 * n)

end

end A060103.P13185134579922817427

namespace A060103

/-- `A060099(2*n)` -/
def P13185134579922817427.Spec : Prop :=
  ∀ n, P13185134579922817427.a n = A060103 n

end A060103

/-! ## A060103.P11297942708692642608

`record[A060099(C(n, a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A060103.P11297942708692642608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A060099 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060103.P11297942708692642608

namespace A060103

/-- `record[A060099(C(n, a(n-1)))]` -/
def P11297942708692642608.Spec : Prop :=
  ∀ n, P11297942708692642608.a n = A060103 n

end A060103

/-! ## A060103.P12072974057448417577

`A299335(2*n+1)-(A299336(2*n+1)+A299336(2*n))`
-/

namespace A060103.P12072974057448417577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299335 (2 * n + 1) - (A299336 (2 * n + 1) + A299336 (2 * n))

end

end A060103.P12072974057448417577

namespace A060103

/-- `A299335(2*n+1)-(A299336(2*n+1)+A299336(2*n))` -/
def P12072974057448417577.Spec : Prop :=
  ∀ n, P12072974057448417577.a n = A060103 n

end A060103

/-! ## A060103.P2650079653484702146

`A060102(A167614(n+2))`
-/

namespace A060103.P2650079653484702146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060102 (A167614 (n + 2)).toNat

end

end A060103.P2650079653484702146

namespace A060103

/-- `A060102(A167614(n+2))` -/
def P2650079653484702146.Spec : Prop :=
  ∀ n, P2650079653484702146.a n = A060103 n

end A060103

/-!
# A060104: Fifth column (m=4) of triangle A060102.

The programs for A060104, the canonical program `A060104.P15170376219930487880` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060104 has offset 0).

The definition of A060104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060104.P3764479037378048415

`ogf((1+10x+5x^2)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A060104.P3764479037378048415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 5] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A060104.P3764479037378048415

namespace A060104

/-- `ogf((1+10x+5x^2)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P3764479037378048415.Spec : Prop :=
  ∀ n, P3764479037378048415.a n = A060104 n

end A060104

/-! ## A060104.P15170376219930487880

`(2*n²+10*n+7)*C(n+6, 6)/7`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060104

/-- `(2*n²+10*n+7)*C(n+6, 6)/7` -/
def P15170376219930487880.Spec : Prop :=
  ∀ n, P15170376219930487880.a n = (A060104 n : ℚ)

end A060104

/-! ## A060104.P5541866993309238839

`∑[∑[∑[∑[(2*n+1)*∑[(n+1)²]]]]]`
-/

namespace A060104.P5541866993309238839
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f5 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060104.P5541866993309238839

namespace A060104

/-- `∑[∑[∑[∑[(2*n+1)*∑[(n+1)²]]]]]` -/
def P5541866993309238839.Spec : Prop :=
  ∀ n, (P5541866993309238839.a n : ℤ) = A060104 n

end A060104

/-! ## A060104.P16211717818871288087

`A050494(n)+n*A050486(n)`
-/

namespace A060104.P16211717818871288087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050494 n + (n : ℤ) * A050486 n

end

end A060104.P16211717818871288087

namespace A060104

/-- `A050494(n)+n*A050486(n)` -/
def P16211717818871288087.Spec : Prop :=
  ∀ n, P16211717818871288087.a n = A060104 n

end A060104

/-! ## A060104.P14509178269682050931

`A060100(2*n)`
-/

namespace A060104.P14509178269682050931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (2 * n)

end

end A060104.P14509178269682050931

namespace A060104

/-- `A060100(2*n)` -/
def P14509178269682050931.Spec : Prop :=
  ∀ n, P14509178269682050931.a n = A060104 n

end A060104

/-! ## A060104.P10389618800412005267

`record[A060100(C(n, a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A060104.P10389618800412005267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A060100 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P10389618800412005267

namespace A060104

/-- `record[A060100(C(n, a(n-1)))]` -/
def P10389618800412005267.Spec : Prop :=
  ∀ n, P10389618800412005267.a n = A060104 n

end A060104

/-! ## A060104.P2807868198110533448

`record[A060100(A014681(n))]`
-/

namespace A060104.P2807868198110533448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P2807868198110533448

namespace A060104

/-- `record[A060100(A014681(n))]` -/
def P2807868198110533448.Spec : Prop :=
  ∀ n, P2807868198110533448.a n = A060104 n

end A060104

/-! ## A060104.P14878541682817992222

`record[A060100(A230423(n))]`
-/

namespace A060104.P14878541682817992222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (A230423 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P14878541682817992222

namespace A060104

/-- `record[A060100(A230423(n))]` -/
def P14878541682817992222.Spec : Prop :=
  ∀ n, P14878541682817992222.a n = A060104 n

end A060104

/-! ## A060104.P1329751891319913875

`record[A060100(A237420(n))]`
-/

namespace A060104.P1329751891319913875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (A237420 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P1329751891319913875

namespace A060104

/-- `record[A060100(A237420(n))]` -/
def P1329751891319913875.Spec : Prop :=
  ∀ n, P1329751891319913875.a n = A060104 n

end A060104

/-! ## A060104.P387309259611057616

`record[A060100(n)/A033999(n)]`
-/

namespace A060104.P387309259611057616
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060100 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P387309259611057616

namespace A060104

/-- `record[A060100(n)/A033999(n)]` -/
def P387309259611057616.Spec : Prop :=
  ∀ n, P387309259611057616.a n = (A060104 n : ℚ)

end A060104

/-! ## A060104.P14430322198654291385

`record[A060100(A018838(n))]`
-/

namespace A060104.P14430322198654291385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (A018838 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P14430322198654291385

namespace A060104

/-- `record[A060100(A018838(n))]` -/
def P14430322198654291385.Spec : Prop :=
  ∀ n, P14430322198654291385.a n = A060104 n

end A060104

/-! ## A060104.P10747986574885558040

`record[A060100(A131380(n))]`
-/

namespace A060104.P10747986574885558040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060100 (A131380 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060104.P10747986574885558040

namespace A060104

/-- `record[A060100(A131380(n))]` -/
def P10747986574885558040.Spec : Prop :=
  ∀ n, P10747986574885558040.a n = A060104 n

end A060104

/-! ## A060104.P15900918326344693104

`A060100(A004277(n))%A005810(n+1)`
-/

namespace A060104.P15900918326344693104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060100 (A004277 n).toNat) (A005810 (n + 1))

end

end A060104.P15900918326344693104

namespace A060104

/-- `A060100(A004277(n))%A005810(n+1)` -/
def P15900918326344693104.Spec : Prop :=
  ∀ n, P15900918326344693104.a n = A060104 n

end A060104

/-!
# A060105: Sixth column (m=5) of triangle A060102.

The programs for A060105, the canonical program `A060105.P4641028382809322536` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060105 has offset 0).

The definition of A060105 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060105.P4641028382809322536

`ogf((1+15x+15x^2+x^3)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060105

/-- `ogf((1+15x+15x^2+x^3)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P4641028382809322536.Spec : Prop :=
  ∀ n, P4641028382809322536.a n = A060105 n

theorem P4641028382809322536.correct : P4641028382809322536.Spec := by
  intro n
  simp only [A060105]

end A060105

/-! ## A060105.P4951254481858871071

`∑[A059602(n)+A059601(n)]-A059602(n)`
-/

namespace A060105.P4951254481858871071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059602 n + A059601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A059602 n

end

end A060105.P4951254481858871071

namespace A060105

/-- `∑[A059602(n)+A059601(n)]-A059602(n)` -/
def P4951254481858871071.Spec : Prop :=
  ∀ n, P4951254481858871071.a n = A060105 n

end A060105

/-! ## A060105.P12221790142503566750

`A060101(2*n)`
-/

namespace A060105.P12221790142503566750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060101 (2 * n)

end

end A060105.P12221790142503566750

namespace A060105

/-- `A060101(2*n)` -/
def P12221790142503566750.Spec : Prop :=
  ∀ n, P12221790142503566750.a n = A060105 n

end A060105

/-! ## A060105.P7661077385483335740

`record[A060101(and(n, 1+n))]`
-/

namespace A060105.P7661077385483335740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060101 (Nat.land n (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060105.P7661077385483335740

namespace A060105

/-- `record[A060101(and(n, 1+n))]` -/
def P7661077385483335740.Spec : Prop :=
  ∀ n, P7661077385483335740.a n = A060105 n

end A060105

/-! ## A060105.P2565361540442382022

`record[A060101(C(n, a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A060105.P2565361540442382022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A060101 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060105.P2565361540442382022

namespace A060105

/-- `record[A060101(C(n, a(n-1)))]` -/
def P2565361540442382022.Spec : Prop :=
  ∀ n, P2565361540442382022.a n = A060105 n

end A060105

/-! ## A060105.P697545435628986934

`record[A060101(A014681(n))]`
-/

namespace A060105.P697545435628986934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060101 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060105.P697545435628986934

namespace A060105

/-- `record[A060101(A014681(n))]` -/
def P697545435628986934.Spec : Prop :=
  ∀ n, P697545435628986934.a n = A060105 n

end A060105

/-! ## A060105.P5217770499021273286

`record[A060101(1-A001511(n+1)+n)]`
-/

namespace A060105.P5217770499021273286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060101 (1 - A001511 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060105.P5217770499021273286

namespace A060105

/-- `record[A060101(1-A001511(n+1)+n)]` -/
def P5217770499021273286.Spec : Prop :=
  ∀ n, P5217770499021273286.a n = A060105 n

end A060105

/-! ## A060105.P7556333473035383630

`record[A060101(n)/A000469(A001511(n+1))]`
-/

namespace A060105.P7556333473035383630
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060101 n : ℚ) / (A000469 (A001511 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060105.P7556333473035383630

namespace A060105

/-- `record[A060101(n)/A000469(A001511(n+1))]` -/
def P7556333473035383630.Spec : Prop :=
  ∀ n, P7556333473035383630.a n = (A060105 n : ℚ)

end A060105

/-!
# A060106: Numbers that are congruent to {1, 4, 6, 9, 11} mod 12. The ebony keys on a piano, starting with A0 = the 0th key.

The programs for A060106, the canonical program `A060106.P17042916321980568887` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060106 has offset 1).

The definition of A060106 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A060106.anchor (n : ℕ) (hn : 1 ≤ n) : A060106 n = (Nat.nth (fun k => k % 12 ∈ ({1, 4, 6, 9, 11} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A060.A060106`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060106.P17042916321980568887

`a(n-5)+12` with `a(0)=1, a(1)=4, a(2)=6, a(3)=9, a(4)=11`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060106

/-- `a(n-5)+12` -/
def P17042916321980568887.Spec : Prop :=
  ∀ n, (P17042916321980568887.a n : ℤ) = A060106 (n + 1)

theorem P17042916321980568887.correct : P17042916321980568887.Spec := by
  intro n
  simp only [A060106, Nat.add_sub_cancel]

end A060106

/-! ## A060106.P9857362152731074384

`ogf((1+3x+2x^2+3x^3+2x^4+x^5)/(1-x-x^5+x^6))`
-/

namespace A060106.P9857362152731074384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2, 3, 2, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A060106.P9857362152731074384

namespace A060106

/-- `ogf((1+3x+2x^2+3x^3+2x^4+x^5)/(1-x-x^5+x^6))` -/
def P9857362152731074384.Spec : Prop :=
  ∀ n, P9857362152731074384.a n = A060106 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9857362152731074384.correct : P9857362152731074384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060106, Nat.add_sub_cancel, A060106.P9857362152731074384.a, A060106.P17042916321980568887.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060106

/-! ## A060106.P5072622861042563979

`A081032(n+1)-1`
-/

namespace A060106.P5072622861042563979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081032 (n + 1) - 1

end

end A060106.P5072622861042563979

namespace A060106

/-- `A081032(n+1)-1` -/
def P5072622861042563979.Spec : Prop :=
  ∀ n, P5072622861042563979.a n = A060106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5072622861042563979.correct : P5072622861042563979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060106] [A060106.P5072622861042563979.a, A060106.P17042916321980568887.a] [A081032, A081032.P13537599931500266398.a]

end A060106

/-! ## A060106.P1232805130825856575

`ceil(12*n/5)+1`
-/

namespace A060106.P1232805130825856575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈12 * ((n : ℚ) / 5)⌉ + 1

end

end A060106.P1232805130825856575

namespace A060106

/-- `ceil(12*n/5)+1` -/
def P1232805130825856575.Spec : Prop :=
  ∀ n, P1232805130825856575.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P6923543043156942328

`record[floor(3*xor(3, n)/5)]`
-/

namespace A060106.P6923543043156942328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.xor 3 n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060106.P6923543043156942328

namespace A060106

/-- `record[floor(3*xor(3, n)/5)]` -/
def P6923543043156942328.Spec : Prop :=
  ∀ n, P6923543043156942328.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P10652942048178743608

`comp[floor(or(2, 12*n)/7)]`
-/

namespace A060106.P10652942048178743608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 2 (12 * n) : ℚ) / 7⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060106.P10652942048178743608

namespace A060106

/-- `comp[floor(or(2, 12*n)/7)]` -/
def P10652942048178743608.Spec : Prop :=
  ∀ n, (P10652942048178743608.a n : ℤ) = A060106 (n + 1)

end A060106

/-! ## A060106.P10183043427398536614

`fp[(n/4+n-1)/3]`
-/

namespace A060106.P10183043427398536614
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 4 + ((n : ℤ) - 1 : ℚ)) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A060106.P10183043427398536614

namespace A060106

/-- `fp[(n/4+n-1)/3]` -/
def P10183043427398536614.Spec : Prop :=
  ∀ n, (P10183043427398536614.a n : ℤ) = A060106 (n + 1)

end A060106

/-! ## A060106.P6902499968392494043

`comp[((n%12)²%5)%2+n]`
-/

namespace A060106.P6902499968392494043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 12) ^ 2 % 5 % 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060106.P6902499968392494043

namespace A060106

/-- `comp[((n%12)²%5)%2+n]` -/
def P6902499968392494043.Spec : Prop :=
  ∀ n, (P6902499968392494043.a n : ℤ) = A060106 (n + 1)

end A060106

/-! ## A060106.P14176961683375281454

`∑[floor(a(n-5))]` with `a(0)=1, a(1)=3, a(2)=2, a(3)=3, a(4)=2, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A060106.P14176961683375281454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2, 3, 2, 2] fun n f1 =>
  f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060106.P14176961683375281454

namespace A060106

/-- `∑[floor(a(n-5))]` -/
def P14176961683375281454.Spec : Prop :=
  ∀ n, (P14176961683375281454.a n : ℤ) = A060106 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14176961683375281454.correct : P14176961683375281454.Spec := by
  sequence_tactic Tactics.keepers_merged [A060106] [A060106.P14176961683375281454.f1, A060106.P14176961683375281454.a, A060106.P17042916321980568887.a] []

end A060106

/-! ## A060106.P8814438555954274457

`∑[a(n-5)%4]` with `a(0)=1, a(1)=3, a(2)=2, a(3)=3, a(4)=2, a(5)=2`
-/

namespace A060106.P8814438555954274457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2, 3, 2, 2] fun n f1 =>
  f1 (n - 5) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060106.P8814438555954274457

namespace A060106

/-- `∑[a(n-5)%4]` -/
def P8814438555954274457.Spec : Prop :=
  ∀ n, (P8814438555954274457.a n : ℤ) = A060106 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8814438555954274457.correct : P8814438555954274457.Spec := by
  sequence_tactic Tactics.keepers_merged [A060106] [A060106.P8814438555954274457.f1, A060106.P8814438555954274457.a, A060106.P17042916321980568887.a] []

end A060106

/-! ## A060106.P17193704223029063461

`record[2-((-1)^n-n-floor(n/5))]`
-/

namespace A060106.P17193704223029063461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((-1) ^ n - (n : ℤ) - ⌊(n : ℚ) / 5⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060106.P17193704223029063461

namespace A060106

/-- `record[2-((-1)^n-n-floor(n/5))]` -/
def P17193704223029063461.Spec : Prop :=
  ∀ n, P17193704223029063461.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P12191121718860545386

`abs(∑[((5*floor(n/5))%2+n)%2+2]-1)`
-/

namespace A060106.P12191121718860545386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (5 * ⌊(n : ℚ) / 5⌋) 2 + (n : ℤ)) 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 1|

end

end A060106.P12191121718860545386

namespace A060106

/-- `abs(∑[((5*floor(n/5))%2+n)%2+2]-1)` -/
def P12191121718860545386.Spec : Prop :=
  ∀ n, P12191121718860545386.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P18407156353869731802

`round(A017605(n)/5)`
-/

namespace A060106.P18407156353869731802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A017605 n : ℚ) / 5)

end

end A060106.P18407156353869731802

namespace A060106

/-- `round(A017605(n)/5)` -/
def P18407156353869731802.Spec : Prop :=
  ∀ n, P18407156353869731802.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P5149852079483305871

`abs(floor(3*n/5)-A016777(n))`
-/

namespace A060106.P5149852079483305871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊3 * ((n : ℚ) / 5)⌋ - A016777 n|

end

end A060106.P5149852079483305871

namespace A060106

/-- `abs(floor(3*n/5)-A016777(n))` -/
def P5149852079483305871.Spec : Prop :=
  ∀ n, P5149852079483305871.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P2879860563954743141

`Δ[A398196(n)]`
-/

namespace A060106.P2879860563954743141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060106.P2879860563954743141

namespace A060106

/-- `Δ[A398196(n)]` -/
def P2879860563954743141.Spec : Prop :=
  ∀ n, P2879860563954743141.a n = A060106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2879860563954743141.correct : P2879860563954743141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060106] [A060106.P2879860563954743141.f1, A060106.P2879860563954743141.a, A060106.P17042916321980568887.a] [A398196, A398196.P18069537770610953232.a]

end A060106

/-! ## A060106.P6705622894217362661

`Δ[A011858(n+1)+n²]`
-/

namespace A060106.P6705622894217362661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060106.P6705622894217362661

namespace A060106

/-- `Δ[A011858(n+1)+n²]` -/
def P6705622894217362661.Spec : Prop :=
  ∀ n, P6705622894217362661.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P10660089646004804878

`comp[A060107(n+1)]`
-/

namespace A060106.P10660089646004804878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060106.P10660089646004804878

namespace A060106

/-- `comp[A060107(n+1)]` -/
def P10660089646004804878.Spec : Prop :=
  ∀ n, (P10660089646004804878.a n : ℤ) = A060106 (n + 1)

end A060106

/-! ## A060106.P13397231469664297362

`A047252(2*(n+1))`
-/

namespace A060106.P13397231469664297362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047252 (2 * (n + 1))

end

end A060106.P13397231469664297362

namespace A060106

/-- `A047252(2*(n+1))` -/
def P13397231469664297362.Spec : Prop :=
  ∀ n, P13397231469664297362.a n = A060106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13397231469664297362.correct : P13397231469664297362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060106] [A060106.P13397231469664297362.a, A060106.P17042916321980568887.a] [A047252, A047252.P1494296195459283499.a]

end A060106

/-! ## A060106.P17234352452762820337

`Δ[∑[A047263(2*n+1)]-n]`
-/

namespace A060106.P17234352452762820337
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047263 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060106.P17234352452762820337

namespace A060106

/-- `Δ[∑[A047263(2*n+1)]-n]` -/
def P17234352452762820337.Spec : Prop :=
  ∀ n, P17234352452762820337.a n = A060106 (n + 1)

end A060106

/-! ## A060106.P17899175302154924041

`lt[1, Δ[n*A040231(n)]]`
-/

namespace A060106.P17899175302154924041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A040231 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060106.P17899175302154924041

namespace A060106

/-- `lt[1, Δ[n*A040231(n)]]` -/
def P17899175302154924041.Spec : Prop :=
  ∀ n, (P17899175302154924041.a n : ℤ) = A060106 (n + 1)

end A060106

/-!
# A060107: Numbers that are congruent to {0, 2, 3, 5, 7, 8, 10} mod 12. The ivory keys on a piano, start with A0 = the 0th key.

The programs for A060107, the canonical program `A060107.P5874100404945732616` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060107 has offset 1).

The definition of A060107 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A060107.anchor (n : ℕ) (hn : 1 ≤ n) : A060107 n = (Nat.nth (fun k => k % 12 ∈ ({0, 2, 3, 5, 7, 8, 10} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A060.A060107`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060107.P5874100404945732616

`a(n-7)+12` with `a(0)=0, a(1)=2, a(2)=3, a(3)=5, a(4)=7, a(5)=8, a(6)=10`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060107

/-- `a(n-7)+12` -/
def P5874100404945732616.Spec : Prop :=
  ∀ n, (P5874100404945732616.a n : ℤ) = A060107 (n + 1)

theorem P5874100404945732616.correct : P5874100404945732616.Spec := by
  intro n
  simp only [A060107, Nat.add_sub_cancel]

end A060107

/-! ## A060107.P12337877902498438892

`ogf((2x+x^2+2x^3+2x^4+x^5+2x^6+2x^7)/(1-x-x^7+x^8))`
-/

namespace A060107.P12337877902498438892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 2, 2, 1, 2, 2] [1, -1, 0, 0, 0, 0, 0, -1, 1] n

end

end A060107.P12337877902498438892

namespace A060107

/-- `ogf((2x+x^2+2x^3+2x^4+x^5+2x^6+2x^7)/(1-x-x^7+x^8))` -/
def P12337877902498438892.Spec : Prop :=
  ∀ n, P12337877902498438892.a n = A060107 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12337877902498438892.correct : P12337877902498438892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060107, Nat.add_sub_cancel, A060107.P12337877902498438892.a, A060107.P5874100404945732616.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060107

/-! ## A060107.P3037916462801123172

`A081031(n+1)-1`
-/

namespace A060107.P3037916462801123172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081031 (n + 1) - 1

end

end A060107.P3037916462801123172

namespace A060107

/-- `A081031(n+1)-1` -/
def P3037916462801123172.Spec : Prop :=
  ∀ n, P3037916462801123172.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P18382184161530219058

`floor((12*n+2)/7)`
-/

namespace A060107.P18382184161530219058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(12 * n + 2 : ℚ) / 7⌋

end

end A060107.P18382184161530219058

namespace A060107

/-- `floor((12*n+2)/7)` -/
def P18382184161530219058.Spec : Prop :=
  ∀ n, P18382184161530219058.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P5623980344551754038

`floor(record[xor(3, n)]*6/14)-1`
-/

namespace A060107.P5623980344551754038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * 6 : ℚ) / 14⌋ - 1

end

end A060107.P5623980344551754038

namespace A060107

/-- `floor(record[xor(3, n)]*6/14)-1` -/
def P5623980344551754038.Spec : Prop :=
  ∀ n, P5623980344551754038.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P13041034892446450118

`comp[n^(((n%12)²%5)%2)]`
-/

namespace A060107.P13041034892446450118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ ((n % 12) ^ 2 % 5 % 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060107.P13041034892446450118

namespace A060107

/-- `comp[n^(((n%12)²%5)%2)]` -/
def P13041034892446450118.Spec : Prop :=
  ∀ n, (P13041034892446450118.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P13608388592148808946

`floor(2*n-a(n-1)/6)` with `a(0)=0`
-/

namespace A060107.P13608388592148808946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(2 * n : ℚ) - (a (n - 1) : ℚ) / 6⌋

end

end A060107.P13608388592148808946

namespace A060107

/-- `floor(2*n-a(n-1)/6)` -/
def P13608388592148808946.Spec : Prop :=
  ∀ n, P13608388592148808946.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P1291183257837208543

`2*n-ceil(a(n-1)/6)` with `a(0)=0`
-/

namespace A060107.P1291183257837208543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 * n : ℤ) - ⌈(a (n - 1) : ℚ) / 6⌉

end

end A060107.P1291183257837208543

namespace A060107

/-- `2*n-ceil(a(n-1)/6)` -/
def P1291183257837208543.Spec : Prop :=
  ∀ n, P1291183257837208543.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P13583143438000884409

`fp[(n-1)/4+(n+2)/3]`
-/

namespace A060107.P13583143438000884409
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) / 4 + (n + 2 : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A060107.P13583143438000884409

namespace A060107

/-- `fp[(n-1)/4+(n+2)/3]` -/
def P13583143438000884409.Spec : Prop :=
  ∀ n, (P13583143438000884409.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P1546798641043307112

`floor(n-a(n-1)/6)+n` with `a(0)=0`
-/

namespace A060107.P1546798641043307112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) - (a (n - 1) : ℚ) / 6⌋ + (n : ℤ)

end

end A060107.P1546798641043307112

namespace A060107

/-- `floor(n-a(n-1)/6)+n` -/
def P1546798641043307112.Spec : Prop :=
  ∀ n, P1546798641043307112.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P10183832630191348296

`fp[2*n/5+n+1]+n`
-/

namespace A060107.P10183832630191348296
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / 5 + (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + n

end

end A060107.P10183832630191348296

namespace A060107

/-- `fp[2*n/5+n+1]+n` -/
def P10183832630191348296.Spec : Prop :=
  ∀ n, (P10183832630191348296.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P8826615229345603809

`comp[A060106(n+1)]`
-/

namespace A060107.P8826615229345603809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060107.P8826615229345603809

namespace A060107

/-- `comp[A060106(n+1)]` -/
def P8826615229345603809.Spec : Prop :=
  ∀ n, (P8826615229345603809.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P3369568681938724684

`comp[A081032(n+1)-1]`
-/

namespace A060107.P3369568681938724684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081032 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060107.P3369568681938724684

namespace A060107

/-- `comp[A081032(n+1)-1]` -/
def P3369568681938724684.Spec : Prop :=
  ∀ n, (P3369568681938724684.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P8351907731469108220

`comp[A047299(n+2)+n]`
-/

namespace A060107.P8351907731469108220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047299 (n + 2) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060107.P8351907731469108220

namespace A060107

/-- `comp[A047299(n+2)+n]` -/
def P8351907731469108220.Spec : Prop :=
  ∀ n, (P8351907731469108220.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P6663393971251214870

`A238469(n)+A190719(n+1)`
-/

namespace A060107.P6663393971251214870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238469 n + A190719 (n + 1)

end

end A060107.P6663393971251214870

namespace A060107

/-- `A238469(n)+A190719(n+1)` -/
def P6663393971251214870.Spec : Prop :=
  ∀ n, P6663393971251214870.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P12137325079574920569

`and(A083028(n+1), A083033(n+1))`
-/

namespace A060107.P12137325079574920569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083028 (n + 1)) (A083033 (n + 1))

end

end A060107.P12137325079574920569

namespace A060107

/-- `and(A083028(n+1), A083033(n+1))` -/
def P12137325079574920569.Spec : Prop :=
  ∀ n, P12137325079574920569.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P725436410996523404

`min(A083028(n+1), A083120(n+1))`
-/

namespace A060107.P725436410996523404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A083028 (n + 1)) (A083120 (n + 1))

end

end A060107.P725436410996523404

namespace A060107

/-- `min(A083028(n+1), A083120(n+1))` -/
def P725436410996523404.Spec : Prop :=
  ∀ n, P725436410996523404.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P5236679517145942820

`∪[A082977(n+1)+2, A083031(n+1)]`
-/

namespace A060107.P5236679517145942820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082977 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083031 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060107.P5236679517145942820

namespace A060107

/-- `∪[A082977(n+1)+2, A083031(n+1)]` -/
def P5236679517145942820.Spec : Prop :=
  ∀ n, (P5236679517145942820.a n : ℤ) = A060107 (n + 1)

end A060107

/-! ## A060107.P12501343865996591755

`A083028(n+1)+A083120(n+1)-A083026(n+1)`
-/

namespace A060107.P12501343865996591755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083028 (n + 1) + (A083120 (n + 1) - A083026 (n + 1))

end

end A060107.P12501343865996591755

namespace A060107

/-- `A083028(n+1)+A083120(n+1)-A083026(n+1)` -/
def P12501343865996591755.Spec : Prop :=
  ∀ n, P12501343865996591755.a n = A060107 (n + 1)

end A060107

/-! ## A060107.P4747549482785120861

`A083120(n+2)-2`
-/

namespace A060107.P4747549482785120861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083120 (n + 2) - 2

end

end A060107.P4747549482785120861

namespace A060107

/-- `A083120(n+2)-2` -/
def P4747549482785120861.Spec : Prop :=
  ∀ n, P4747549482785120861.a n = A060107 (n + 1)

end A060107

/-!
# A060108: Sequence of sums based on primes = 7 mod 8.

The programs for A060108, the canonical program `A060108.P5431568237961309099` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060108 has offset 1).

The definition of A060108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060108.P5431568237961309099

`(A007522(n+1)²-1)/24`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060108

/-- `(A007522(n+1)²-1)/24` -/
def P5431568237961309099.Spec : Prop :=
  ∀ n, P5431568237961309099.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P14226167859585919614

`2/3*A282039(n+1)`
-/

namespace A060108.P14226167859585919614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A282039 (n + 1) : ℚ)

end

end A060108.P14226167859585919614

namespace A060108

/-- `2/3*A282039(n+1)` -/
def P14226167859585919614.Spec : Prop :=
  ∀ n, P14226167859585919614.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P7944830947648541474

`C(A186302(n+1)+1, 2)/3`
-/

namespace A060108.P7944830947648541474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A186302 (n + 1) + 1).toNat 2 : ℚ) / 3

end

end A060108.P7944830947648541474

namespace A060108

/-- `C(A186302(n+1)+1, 2)/3` -/
def P7944830947648541474.Spec : Prop :=
  ∀ n, P7944830947648541474.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P9054233038804332329

`C(4*(A139487(n+1)+1), 2)/3`
-/

namespace A060108.P9054233038804332329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * (A139487 (n + 1) + 1)).toNat 2 : ℚ) / 3

end

end A060108.P9054233038804332329

namespace A060108

/-- `C(4*(A139487(n+1)+1), 2)/3` -/
def P9054233038804332329.Spec : Prop :=
  ∀ n, P9054233038804332329.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P11109052391940518131

`A000217(A186302(n+1))/3`
-/

namespace A060108.P11109052391940518131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (A186302 (n + 1)).toNat : ℚ) / 3

end

end A060108.P11109052391940518131

namespace A060108

/-- `A000217(A186302(n+1))/3` -/
def P11109052391940518131.Spec : Prop :=
  ∀ n, P11109052391940518131.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P8876169862399663501

`A000217(floor(A007522(n+1)/2))/3`
-/

namespace A060108.P8876169862399663501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 ⌊(A007522 (n + 1) : ℚ) / 2⌋.toNat : ℚ) / 3

end

end A060108.P8876169862399663501

namespace A060108

/-- `A000217(floor(A007522(n+1)/2))/3` -/
def P8876169862399663501.Spec : Prop :=
  ∀ n, P8876169862399663501.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P4154024415023974802

`A087539(A186303(n+1))`
-/

namespace A060108.P4154024415023974802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087539 (A186303 (n + 1)).toNat

end

end A060108.P4154024415023974802

namespace A060108

/-- `A087539(A186303(n+1))` -/
def P4154024415023974802.Spec : Prop :=
  ∀ n, P4154024415023974802.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P17388982839257394186

`A001840(A186302(n+1)-1)`
-/

namespace A060108.P17388982839257394186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (A186302 (n + 1) - 1).toNat

end

end A060108.P17388982839257394186

namespace A060108

/-- `A001840(A186302(n+1)-1)` -/
def P17388982839257394186.Spec : Prop :=
  ∀ n, P17388982839257394186.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P16275334807108176498

`A008742(p?[A004771(n)])`
-/

namespace A060108.P16275334807108176498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008742 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A060108.P16275334807108176498

namespace A060108

/-- `A008742(p?[A004771(n)])` -/
def P16275334807108176498.Spec : Prop :=
  ∀ n, P16275334807108176498.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P10505713669630130461

`A008731(A186304(n+1))`
-/

namespace A060108.P10505713669630130461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 (A186304 (n + 1)).toNat

end

end A060108.P10505713669630130461

namespace A060108

/-- `A008731(A186304(n+1))` -/
def P10505713669630130461.Spec : Prop :=
  ∀ n, P10505713669630130461.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P222576707148186308

`A114209(A045382(n+2))`
-/

namespace A060108.P222576707148186308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114209 (A045382 (n + 2)).toNat

end

end A060108.P222576707148186308

namespace A060108

/-- `A114209(A045382(n+2))` -/
def P222576707148186308.Spec : Prop :=
  ∀ n, P222576707148186308.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P16096463978541887247

`A002620(p?[A004771(n)])/6`
-/

namespace A060108.P16096463978541887247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002620 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 6

end

end A060108.P16096463978541887247

namespace A060108

/-- `A002620(p?[A004771(n)])/6` -/
def P16096463978541887247.Spec : Prop :=
  ∀ n, P16096463978541887247.a n = (A060108 (n + 1) : ℚ)

end A060108

/-! ## A060108.P6921478613072985437

`A115000(2*A186302(n+1)+1)`
-/

namespace A060108.P6921478613072985437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115000 (2 * A186302 (n + 1) + 1).toNat

end

end A060108.P6921478613072985437

namespace A060108

/-- `A115000(2*A186302(n+1)+1)` -/
def P6921478613072985437.Spec : Prop :=
  ∀ n, P6921478613072985437.a n = A060108 (n + 1)

end A060108

/-! ## A060108.P5864603636973172881

`A002620(record[A014963(or(7, 2*n))])/6`
-/

namespace A060108.P5864603636973172881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (Nat.lor 7 (2 * n))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002620 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 6

end

end A060108.P5864603636973172881

namespace A060108

/-- `A002620(record[A014963(or(7, 2*n))])/6` -/
def P5864603636973172881.Spec : Prop :=
  ∀ n, P5864603636973172881.a n = (A060108 (n + 1) : ℚ)

end A060108

/-!
# A060109: Numbers in Morse code, with 1 for a dot, 2 for a dash and 0 between digits/letters.

The programs for A060109, there is no canonical definition to state claims against.
-/

/-! ## A060109.P5751912713793314447

`A007089(A060110(n))`
-/

namespace A060109.P5751912713793314447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A060110 n).toNat

end

end A060109.P5751912713793314447

/-!
# A060111: Dimensions of graded algebra associated with meanders.

The programs for A060111, there is no canonical definition to state claims against.
-/

/-! ## A060111.P3427511160298765852

`A077824(A001096(n))`
-/

namespace A060111.P3427511160298765852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077824 (A001096 n).toNat

end

end A060111.P3427511160298765852

/-!
# A060112: Sums of nonconsecutive factorial numbers.

The programs for A060112, there is no canonical definition to state claims against.
-/

/-! ## A060112.P12434547825341167739

`A059590(eq[0, and(n, 2*n)])`
-/

namespace A060112.P12434547825341167739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A060112.P12434547825341167739

/-! ## A060112.P1885736460953571531

`∩[A059590(n), A060133(n)]`
-/

namespace A060112.P1885736460953571531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060133 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060112.P1885736460953571531

/-! ## A060112.P14236977444252394776

`∩[A014489(n), A059590(n)]`
-/

namespace A060112.P14236977444252394776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014489 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060112.P14236977444252394776

/-! ## A060112.P5860596533305449051

`∩[A059590(n), A261220(n)]`
-/

namespace A060112.P5860596533305449051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060112.P5860596533305449051

/-! ## A060112.P6778874969605180259

`∩[A059590(n), A276005(n)]`
-/

namespace A060112.P6778874969605180259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276005 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060112.P6778874969605180259

/-!
# A060113: Least common multiple of all orbit lengths of the permutation A038776.

The programs for A060113, there is no canonical definition to state claims against.
-/

/-! ## A060113.P8258390018322744618

`∏[A060115(abs(1-n))]`
-/

namespace A060113.P8258390018322744618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060115 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060113.P8258390018322744618

/-! ## A060113.P4603614052777336218

`a(n-1)*A060115(n-1)` with `a(0)=1`
-/

namespace A060113.P4603614052777336218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A060115 (n - 1)

end

end A060113.P4603614052777336218

/-! ## A060113.P17098035633797217862

`∏[A060115(n)]/A060115(n)`
-/

namespace A060113.P17098035633797217862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060115 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A060115 n : ℚ)

end

end A060113.P17098035633797217862

/-!
# A060114: Least common multiple of all cycle sizes in range [A014137(n-1)..A014138(n-1)] of permutation A057505/A057506.

The programs for A060114, there is no canonical definition to state claims against.
-/

/-! ## A060114.P14936351549616943018

`lcm(A089403(n), A089871(n))`
-/

namespace A060114.P14936351549616943018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A089403 n) (A089871 n)

end

end A060114.P14936351549616943018

/-! ## A060114.P4277476778862827860

`lcm(A089875(n), A089879(n))`
-/

namespace A060114.P4277476778862827860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A089875 n) (A089879 n)

end

end A060114.P4277476778862827860

/-! ## A060114.P16615764812545092058

`gcd(2, A000013(n))*A089403(n)`
-/

namespace A060114.P16615764812545092058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000013 n) : ℤ) * A089403 n

end

end A060114.P16615764812545092058

/-! ## A060114.P2039137259011049949

`gcd(3, A052101(n))*A089871(n)`
-/

namespace A060114.P2039137259011049949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 3 (A052101 n) : ℤ) * A089871 n

end

end A060114.P2039137259011049949

/-! ## A060114.P18299622910314101209

`gcd(5, A089403(n))*A089879(n)`
-/

namespace A060114.P18299622910314101209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 5 (A089403 n) : ℤ) * A089879 n

end

end A060114.P18299622910314101209

/-!
# A060115: First quotients of A060113.

The programs for A060115, there is no canonical definition to state claims against.
-/

/-! ## A060115.P3227772194481806712

`ratio[A060113(n)]`
-/

namespace A060115.P3227772194481806712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060113 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A060115.P3227772194481806712

/-! ## A060115.P12744633535233453409

`A060113(n+1)/A060113(n)`
-/

namespace A060115.P12744633535233453409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060113 (n + 1) : ℚ) / (A060113 n : ℚ)

end

end A060115.P12744633535233453409

/-!
# A060116: First quotients of A060114.

The programs for A060116, there is no canonical definition to state claims against.
-/

/-! ## A060116.P10892484075458036799

`ratio[A060114(n)]`
-/

namespace A060116.P10892484075458036799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060114 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A060116.P10892484075458036799

/-! ## A060116.P956862855543197888

`A060114(n+1)/A060114(n)`
-/

namespace A060116.P956862855543197888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060114 (n + 1) : ℚ) / (A060114 n : ℚ)

end

end A060116.P956862855543197888

/-!
# A060117: A list of all finite permutations in "PermUnrank3R" ordering. (Inverses of the permutations of A060118.)

The programs for A060117, there is no canonical definition to state claims against.
-/

/-! ## A060117.P9056302729861620571

`A090193(A090197(n+3)+1)+1`
-/

namespace A060117.P9056302729861620571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090193 (A090197 (n + 3) + 1).toNat + 1

end

end A060117.P9056302729861620571

/-! ## A060117.P6450828646413356970

`A318473(A351405(n+1))+A000122(n)`
-/

namespace A060117.P6450828646413356970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318473 (A351405 (n + 1)).toNat + A000122 n

end

end A060117.P6450828646413356970

/-! ## A060117.P3308551138799407285

`A318984(n)+A318473(A351405(n+1))`
-/

namespace A060117.P3308551138799407285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318984 n + A318473 (A351405 (n + 1)).toNat

end

end A060117.P3308551138799407285

/-! ## A060117.P16102936053548795900

`A007413(abs(A000040(n+1)-A286782(n)))`
-/

namespace A060117.P16102936053548795900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007413 |A000040 (n + 1) - A286782 n|.toNat

end

end A060117.P16102936053548795900

/-! ## A060117.P10092451008296426024

`A090822(A221446(n+1)*A350432(n+1))`
-/

namespace A060117.P10092451008296426024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (A221446 (n + 1) * A350432 (n + 1)).toNat

end

end A060117.P10092451008296426024

/-!
# A060118: A list of all finite permutations in "PermUnrank3L" ordering. (Inverses of the permutations of A060117.)

The programs for A060118, there is no canonical definition to state claims against.
-/

/-! ## A060118.P14024845562949830325

`A079907(n+1)%(A079882(3*n)+3)`
-/

namespace A060118.P14024845562949830325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079907 (n + 1)) (A079882 (3 * n) + 3)

end

end A060118.P14024845562949830325

/-! ## A060118.P5879113788313947325

`A260452(∑[A004093(A067948(n+1))])`
-/

namespace A060118.P5879113788313947325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004093 (A067948 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260452 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A060118.P5879113788313947325

/-! ## A060118.P7578643919756962173

`A358379(A292508(3*n+4)+1)`
-/

namespace A060118.P7578643919756962173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358379 (A292508 (3 * n + 4) + 1).toNat

end

end A060118.P7578643919756962173

/-! ## A060118.P9624563124814178585

`A005811(A001196(A158745(n)))`
-/

namespace A060118.P9624563124814178585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A001196 (A158745 n).toNat).toNat

end

end A060118.P9624563124814178585

/-! ## A060118.P1735033157123676450

`A257023(A032824(n+2))`
-/

namespace A060118.P1735033157123676450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257023 (A032824 (n + 2)).toNat

end

end A060118.P1735033157123676450

/-!
# A060119: Positions of permutations of A060117 in reversed colexicographic ordering A055089.

The programs for A060119, there is no canonical definition to state claims against.
-/

/-! ## A060119.P2929866310446736352

`A056019(A060120(n))`
-/

namespace A060119.P2929866310446736352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 (A060120 n).toNat

end

end A060119.P2929866310446736352

/-! ## A060119.P17038886865285684476

`fo[A060126(n)]`
-/

namespace A060119.P17038886865285684476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A060119.P17038886865285684476

/-! ## A060119.P2880504104285446958

`A060120(A060125(n))`
-/

namespace A060119.P2880504104285446958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060120 (A060125 n).toNat

end

end A060119.P2880504104285446958

/-! ## A060119.P12239858401585544637

`A322001(A064039(n+1))`
-/

namespace A060119.P12239858401585544637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322001 (A064039 (n + 1)).toNat

end

end A060119.P12239858401585544637

/-!
# A060120: Positions of permutations of A060118 in the canonical permutation list A055089.

The programs for A060120, there is no canonical definition to state claims against.
-/

/-! ## A060120.P8054551219891012710

`A056019(A060119(n))`
-/

namespace A060120.P8054551219891012710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 (A060119 n).toNat

end

end A060120.P8054551219891012710

/-! ## A060120.P9351677772864409504

`fo[A060127(n)]`
-/

namespace A060120.P9351677772864409504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060127 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A060120.P9351677772864409504

/-! ## A060120.P13652731773734276000

`A060119(A060125(n))`
-/

namespace A060120.P13652731773734276000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060119 (A060125 n).toNat

end

end A060120.P13652731773734276000

/-!
# A060123: Second solution mod p of x^3 = 2 for primes p such that more than one solution exists.

The programs for A060123, there is no canonical definition to state claims against.
-/

/-! ## A060123.P18341648098068711207

`A217320(n+1)+A139417(A127996(n+1))`
-/

namespace A060123.P18341648098068711207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217320 (n + 1) + A139417 (A127996 (n + 1)).toNat

end

end A060123.P18341648098068711207

/-!
# A060125: Self-inverse infinite permutation which shows the position of the inverse of each finite permutation in A060117 (or A060118) in the same sequence; or equally, the cross-indexing between A060117 and A060118.

The programs for A060125, there is no canonical definition to state claims against.
-/

/-! ## A060125.P9727424850170736893

`A060127(A060119(n))`
-/

namespace A060125.P9727424850170736893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060127 (A060119 n).toNat

end

end A060125.P9727424850170736893

/-! ## A060125.P10917014739552335901

`A060126(A060120(n))`
-/

namespace A060125.P10917014739552335901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060126 (A060120 n).toNat

end

end A060125.P10917014739552335901

/-! ## A060125.P17837513873750126801

`A225901(A275957(n))`
-/

namespace A060125.P17837513873750126801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A275957 n).toNat

end

end A060125.P17837513873750126801

/-! ## A060125.P8248071819129455648

`A275958(A225901(n))`
-/

namespace A060125.P8248071819129455648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275958 (A225901 n).toNat

end

end A060125.P8248071819129455648

/-! ## A060125.P296669227952934166

`A276008(A153880(n))-A275957(n)`
-/

namespace A060125.P296669227952934166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A153880 n).toNat - A275957 n

end

end A060125.P296669227952934166

/-! ## A060125.P17043704079915116240

`A276008(A255411(n))-A275957(n)`
-/

namespace A060125.P17043704079915116240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A255411 n).toNat - A275957 n

end

end A060125.P17043704079915116240

/-!
# A060126: Positions of permutations of A055089 in the permutation sequence A060117.

The programs for A060126, there is no canonical definition to state claims against.
-/

/-! ## A060126.P8377477901133069697

`fo[A060119(n)]`
-/

namespace A060126.P8377477901133069697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060119 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A060126.P8377477901133069697

/-! ## A060126.P7771480726375710294

`A060127(A056019(n))`
-/

namespace A060126.P7771480726375710294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060127 (A056019 n).toNat

end

end A060126.P7771480726375710294

/-! ## A060126.P11797034256274829775

`A060125(A060127(n))`
-/

namespace A060126.P11797034256274829775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A060127 n).toNat

end

end A060126.P11797034256274829775

/-! ## A060126.P17005730203747503512

`xor(A060119(n), A137579(A103609(n)))`
-/

namespace A060126.P17005730203747503512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A060119 n) (A137579 (A103609 n).toNat)

end

end A060126.P17005730203747503512

/-! ## A060126.P13815187194518264964

`A060119(n)+∑[A210714(A185316(n))]`
-/

namespace A060126.P13815187194518264964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210714 (A185316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060119 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060126.P13815187194518264964

/-!
# A060127: Positions of permutations of A055089 in the permutation sequence A060118. Inverse permutation to A060120.

The programs for A060127, there is no canonical definition to state claims against.
-/

/-! ## A060127.P15247927946088140378

`A060125(A060126(n))`
-/

namespace A060127.P15247927946088140378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A060126 n).toNat

end

end A060127.P15247927946088140378

/-! ## A060127.P382822896298868094

`fo[A060120(n)]`
-/

namespace A060127.P382822896298868094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A060127.P382822896298868094

/-! ## A060127.P17737383260379370114

`A060126(A056019(n))`
-/

namespace A060127.P17737383260379370114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060126 (A056019 n).toNat

end

end A060127.P17737383260379370114

/-! ## A060127.P16063163570426244334

`A275958(A225901(A060126(A225901(A225901(n)))))`
-/

namespace A060127.P16063163570426244334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275958 (A225901 (A060126 (A225901 (A225901 n).toNat).toNat).toNat).toNat

end

end A060127.P16063163570426244334

/-!
# A060128: a(n) is the number of disjoint cycles (excluding 1-cycles, i.e., fixed elements) in the n-th permutation of A060117 and A060118.

The programs for A060128, the canonical program `A060128.P8126266743795021499` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060128 has offset 0).

The definition of A060128 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060129, A060130, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060128.P8126266743795021499

`A060129(n)-A060130(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A060128

/-- `A060129(n)-A060130(n)` -/
def P8126266743795021499.Spec : Prop :=
  ∀ n, P8126266743795021499.a n = A060128 n

theorem P8126266743795021499.correct : P8126266743795021499.Spec := by
  intro n
  simp only [A060128]

end A060128

/-! ## A060128.P3434099948306726264

`A060502(n)-A276004(n)`
-/

namespace A060128.P3434099948306726264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A276004 n

end

end A060128.P3434099948306726264

namespace A060128

/-- `A060502(n)-A276004(n)` -/
def P3434099948306726264.Spec : Prop :=
  ∀ n, P3434099948306726264.a n = A060128 n

/-- Found by the tactic `unfold_references`. -/
theorem P3434099948306726264.correct : P3434099948306726264.Spec := by
  intro n
  simp only [A060128, Nat.add_sub_cancel, A060128.P3434099948306726264.a, A060128.P8126266743795021499.a, A060129, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A060502, A060502.P1112733647808556019.a, A276004, A276004.P9871111909170337496.a, A000120, A000120.P2816527436160941581.a, A084558, A084558.P8374569854218058976.a, A257687, A257687.P7012285749589745258.a, A275851, A275851.P14930903077410984904.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A231720, A231720.P17111948023975065534.a, A275734, A275734.P4231877627435016018.a, A275849, A275849.P4895897018110962975.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A055396, A055396.P17826085050628259744.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275735, A275735.P13123651452498445677.a, A275850, A275850.P3951182528396381145.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060128

/-! ## A060128.P9618314035303138288

`A055090(A060120(n))`
-/

namespace A060128.P9618314035303138288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055090 (A060120 n).toNat

end

end A060128.P9618314035303138288

namespace A060128

/-- `A055090(A060120(n))` -/
def P9618314035303138288.Spec : Prop :=
  ∀ n, P9618314035303138288.a n = A060128 n

end A060128

/-! ## A060128.P18179259331969100442

`A056170(A275725(n))`
-/

namespace A060128.P18179259331969100442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A275725 n).toNat

end

end A060128.P18179259331969100442

namespace A060128

/-- `A056170(A275725(n))` -/
def P18179259331969100442.Spec : Prop :=
  ∀ n, P18179259331969100442.a n = A060128 n

end A060128

/-! ## A060128.P13404464766515901855

`A000120(A276010(n))-A276004(n)`
-/

namespace A060128.P13404464766515901855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A276010 n).toNat - A276004 n

end

end A060128.P13404464766515901855

namespace A060128

/-- `A000120(A276010(n))-A276004(n)` -/
def P13404464766515901855.Spec : Prop :=
  ∀ n, P13404464766515901855.a n = A060128 n

/-- Found by the tactic `unfold_references`. -/
theorem P13404464766515901855.correct : P13404464766515901855.Spec := by
  intro n
  simp only [A060128, Nat.add_sub_cancel, A060128.P13404464766515901855.a, A060128.P8126266743795021499.a, A000120, A000120.P2816527436160941581.a, A060129, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A276004, A276004.P9871111909170337496.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A060502, A060502.P1112733647808556019.a, A084558, A084558.P8374569854218058976.a, A087207, A087207.P11502774318173954539.a, A257687, A257687.P7012285749589745258.a, A275734, A275734.P4231877627435016018.a, A275851, A275851.P14930903077410984904.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A225901, A225901.P12643003353699511436.a, A231720, A231720.P17111948023975065534.a, A275735, A275735.P13123651452498445677.a, A275849, A275849.P4895897018110962975.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A049084, A049084.P10934933317972537770.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A181819, A181819.P15090535388863431201.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275850, A275850.P3951182528396381145.a, A276076, A276076.P9396357468648609114.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060128

/-! ## A060128.P5984510900193959393

`A060500(n)+A060502(n)-A060130(n)`
-/

namespace A060128.P5984510900193959393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n + (A060502 n - A060130 n)

end

end A060128.P5984510900193959393

namespace A060128

/-- `A060500(n)+A060502(n)-A060130(n)` -/
def P5984510900193959393.Spec : Prop :=
  ∀ n, P5984510900193959393.a n = A060128 n

end A060128

/-! ## A060128.P14389473615116472231

`A060502(A060125(n))+A060502(n)-A060130(n)`
-/

namespace A060128.P14389473615116472231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A060125 n).toNat + (A060502 n - A060130 n)

end

end A060128.P14389473615116472231

namespace A060128

/-- `A060502(A060125(n))+A060502(n)-A060130(n)` -/
def P14389473615116472231.Spec : Prop :=
  ∀ n, P14389473615116472231.a n = A060128 n

end A060128

/-! ## A060128.P8555666104648004937

`A055090(A060119(n))`
-/

namespace A060128.P8555666104648004937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055090 (A060119 n).toNat

end

end A060128.P8555666104648004937

namespace A060128

/-- `A055090(A060119(n))` -/
def P8555666104648004937.Spec : Prop :=
  ∀ n, P8555666104648004937.a n = A060128 n

end A060128

/-! ## A060128.P9532228125542676937

`A060129(n)-A001222(A275734(n))`
-/

namespace A060128.P9532228125542676937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 n - A001222 (A275734 n).toNat

end

end A060128.P9532228125542676937

namespace A060128

/-- `A060129(n)-A001222(A275734(n))` -/
def P9532228125542676937.Spec : Prop :=
  ∀ n, P9532228125542676937.a n = A060128 n

end A060128

/-!
# A060129: Number of moved (non-fixed) elements in the permutation with rank number n in lists A060117 (or in A060118), i.e., the sum of the lengths of all cycles larger than one in that permutation.

The programs for A060129, the canonical program `A060129.P1451503764109404867` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060129 has offset 0).

The definition of A060129 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A084558, A275851, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060129.P726614255244416157

`A055093(A060120(n))`
-/

namespace A060129.P726614255244416157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055093 (A060120 n).toNat

end

end A060129.P726614255244416157

namespace A060129

/-- `A055093(A060120(n))` -/
def P726614255244416157.Spec : Prop :=
  ∀ n, P726614255244416157.a n = A060129 n

end A060129

/-! ## A060129.P13339305858365549957

`A060128(n)+A060130(n)`
-/

namespace A060129.P13339305858365549957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n + A060130 n

end

end A060129.P13339305858365549957

namespace A060129

/-- `A060128(n)+A060130(n)` -/
def P13339305858365549957.Spec : Prop :=
  ∀ n, P13339305858365549957.a n = A060129 n

/-- Found by the tactic `unfold_references`. -/
theorem P13339305858365549957.correct : P13339305858365549957.Spec := by
  intro n
  simp only [A060129, Nat.add_sub_cancel, A060129.P13339305858365549957.a, A060129.P1451503764109404867.a, A060128, A060128.P8126266743795021499.a, A060130, A060130.P13983426075283678403.a, A084558, A084558.P8374569854218058976.a, A275851, A275851.P14930903077410984904.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A231720, A231720.P17111948023975065534.a, A257687, A257687.P7012285749589745258.a, A275849, A275849.P4895897018110962975.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275850, A275850.P3951182528396381145.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, A007489, A007489.P15792115020538832421.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275806, A275806.P17626317216348421921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060129

/-! ## A060129.P1451503764109404867

`1+A084558(n)-A275851(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A060129

/-- `1+A084558(n)-A275851(n)` -/
def P1451503764109404867.Spec : Prop :=
  ∀ n, P1451503764109404867.a n = A060129 n

theorem P1451503764109404867.correct : P1451503764109404867.Spec := by
  intro n
  simp only [A060129]

end A060129

/-! ## A060129.P1205022364837969706

`A275812(A275725(n))`
-/

namespace A060129.P1205022364837969706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275812 (A275725 n).toNat

end

end A060129.P1205022364837969706

namespace A060129

/-- `A275812(A275725(n))` -/
def P1205022364837969706.Spec : Prop :=
  ∀ n, P1205022364837969706.a n = A060129 n

end A060129

/-! ## A060129.P3490354074438016312

`A055093(A060119(n))`
-/

namespace A060129.P3490354074438016312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055093 (A060119 n).toNat

end

end A060129.P3490354074438016312

namespace A060129

/-- `A055093(A060119(n))` -/
def P3490354074438016312.Spec : Prop :=
  ∀ n, P3490354074438016312.a n = A060129 n

end A060129

/-! ## A060129.P8193983274868310109

`A060502(n)+A060500(n)`
-/

namespace A060129.P8193983274868310109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n + A060500 n

end

end A060129.P8193983274868310109

namespace A060129

/-- `A060502(n)+A060500(n)` -/
def P8193983274868310109.Spec : Prop :=
  ∀ n, P8193983274868310109.a n = A060129 n

end A060129

/-! ## A060129.P8428973153625060146

`A090529(n+1)-A275851(n)`
-/

namespace A060129.P8428973153625060146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090529 (n + 1) - A275851 n

end

end A060129.P8428973153625060146

namespace A060129

/-- `A090529(n+1)-A275851(n)` -/
def P8428973153625060146.Spec : Prop :=
  ∀ n, P8428973153625060146.a n = A060129 n

/-- Found by the tactic `unfold_references`. -/
theorem P8428973153625060146.correct : P8428973153625060146.Spec := by
  intro n
  simp only [A060129, Nat.add_sub_cancel, A060129.P8428973153625060146.a, A060129.P1451503764109404867.a, A084558, A084558.P8374569854218058976.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A275851, A275851.P14930903077410984904.a, A231720, A231720.P17111948023975065534.a, A275849, A275849.P4895897018110962975.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275850, A275850.P3951182528396381145.a, A007489, A007489.P15792115020538832421.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275806, A275806.P17626317216348421921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060129

/-! ## A060129.P8656329071733636977

`A060500(A060125(n))+A060500(n)`
-/

namespace A060129.P8656329071733636977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A060125 n).toNat + A060500 n

end

end A060129.P8656329071733636977

namespace A060129

/-- `A060500(A060125(n))+A060500(n)` -/
def P8656329071733636977.Spec : Prop :=
  ∀ n, P8656329071733636977.a n = A060129 n

end A060129

/-! ## A060129.P3440796854867782159

`A060502(A060125(n))+A060502(n)`
-/

namespace A060129.P3440796854867782159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A060125 n).toNat + A060502 n

end

end A060129.P3440796854867782159

namespace A060129

/-- `A060502(A060125(n))+A060502(n)` -/
def P3440796854867782159.Spec : Prop :=
  ∀ n, P3440796854867782159.a n = A060129 n

end A060129

/-! ## A060129.P2945247091946071815

`A060128(n)+A276004(n)+A060500(n)`
-/

namespace A060129.P2945247091946071815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n + (A276004 n + A060500 n)

end

end A060129.P2945247091946071815

namespace A060129

/-- `A060128(n)+A276004(n)+A060500(n)` -/
def P2945247091946071815.Spec : Prop :=
  ∀ n, P2945247091946071815.a n = A060129 n

end A060129

/-! ## A060129.P2360978391209204397

`A060130(n)+A060502(n)-A276004(n)`
-/

namespace A060129.P2360978391209204397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n + (A060502 n - A276004 n)

end

end A060129.P2360978391209204397

namespace A060129

/-- `A060130(n)+A060502(n)-A276004(n)` -/
def P2360978391209204397.Spec : Prop :=
  ∀ n, P2360978391209204397.a n = A060129 n

/-- Found by the tactic `unfold_references`. -/
theorem P2360978391209204397.correct : P2360978391209204397.Spec := by
  intro n
  simp only [A060129, Nat.add_sub_cancel, A060129.P2360978391209204397.a, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A060502, A060502.P1112733647808556019.a, A084558, A084558.P8374569854218058976.a, A275851, A275851.P14930903077410984904.a, A276004, A276004.P9871111909170337496.a, A000120, A000120.P2816527436160941581.a, A060128, A060128.P8126266743795021499.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A231720, A231720.P17111948023975065534.a, A257687, A257687.P7012285749589745258.a, A275849, A275849.P4895897018110962975.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A073575, A073575.P7103665367580094078.a, A087207, A087207.P11502774318173954539.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275734, A275734.P4231877627435016018.a, A275850, A275850.P3951182528396381145.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, A007489, A007489.P15792115020538832421.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275735, A275735.P13123651452498445677.a, A275806, A275806.P17626317216348421921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060129

/-! ## A060129.P11634139119129073870

`A060501(n)+A060502(n)-A275851(n)`
-/

namespace A060129.P11634139119129073870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060501 n + (A060502 n - A275851 n)

end

end A060129.P11634139119129073870

namespace A060129

/-- `A060501(n)+A060502(n)-A275851(n)` -/
def P11634139119129073870.Spec : Prop :=
  ∀ n, P11634139119129073870.a n = A060129 n

end A060129

/-! ## A060129.P15937366077926986126

`A060500(n)+A084558(n)-A275849(n)`
-/

namespace A060129.P15937366077926986126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n + (A084558 n - A275849 n)

end

end A060129.P15937366077926986126

namespace A060129

/-- `A060500(n)+A084558(n)-A275849(n)` -/
def P15937366077926986126.Spec : Prop :=
  ∀ n, P15937366077926986126.a n = A060129 n

/-- Found by the tactic `unfold_references`. -/
theorem P15937366077926986126.correct : P15937366077926986126.Spec := by
  intro n
  simp only [A060129, Nat.add_sub_cancel, A060129.P15937366077926986126.a, A060129.P1451503764109404867.a, A060500, A060500.P17057532231123464179.a, A084558, A084558.P8374569854218058976.a, A275849, A275849.P4895897018110962975.a, A275851, A275851.P14930903077410984904.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A225901, A225901.P12643003353699511436.a, A231720, A231720.P17111948023975065534.a, A275850, A275850.P3951182528396381145.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275806, A275806.P17626317216348421921.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007489, A007489.P15792115020538832421.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A275735, A275735.P13123651452498445677.a, A275736, A275736.P7348986673966991856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060129

/-! ## A060129.P16981484326569842170

`A060500(n)+A275853(n)-A275851(n)`
-/

namespace A060129.P16981484326569842170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n + (A275853 n - A275851 n)

end

end A060129.P16981484326569842170

namespace A060129

/-- `A060500(n)+A275853(n)-A275851(n)` -/
def P16981484326569842170.Spec : Prop :=
  ∀ n, P16981484326569842170.a n = A060129 n

end A060129

/-! ## A060129.P17438915706066571822

`A220657(n+1)-(A275851(n)+A220657(n))`
-/

namespace A060129.P17438915706066571822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220657 (n + 1) - (A275851 n + A220657 n)

end

end A060129.P17438915706066571822

namespace A060129

/-- `A220657(n+1)-(A275851(n)+A220657(n))` -/
def P17438915706066571822.Spec : Prop :=
  ∀ n, P17438915706066571822.a n = A060129 n

end A060129

/-! ## A060129.P1435876819849988546

`A060128(n)+A046660(A275725(n))`
-/

namespace A060129.P1435876819849988546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n + A046660 (A275725 n).toNat

end

end A060129.P1435876819849988546

namespace A060129

/-- `A060128(n)+A046660(A275725(n))` -/
def P1435876819849988546.Spec : Prop :=
  ∀ n, P1435876819849988546.a n = A060129 n

end A060129

/-! ## A060129.P7757455282144394865

`A060130(n)+A056170(A275725(n))`
-/

namespace A060129.P7757455282144394865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n + A056170 (A275725 n).toNat

end

end A060129.P7757455282144394865

namespace A060129

/-- `A060130(n)+A056170(A275725(n))` -/
def P7757455282144394865.Spec : Prop :=
  ∀ n, P7757455282144394865.a n = A060129 n

end A060129

/-!
# A060130: Number of nonzero digits in factorial base representation (A007623) of n; minimum number of transpositions needed to compose each permutation in the lists A060117 & A060118.

The programs for A060130, the canonical program `A060130.P13983426075283678403` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060130 has offset 0).

The definition of A060130 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A257687, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060130.P13983426075283678403

`1+a(A257687(n))` with `a(0)=0`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060130

/-- `1+a(A257687(n))` -/
def P13983426075283678403.Spec : Prop :=
  ∀ n, (P13983426075283678403.a n : ℤ) = A060130 n

theorem P13983426075283678403.correct : P13983426075283678403.Spec := by
  intro n
  simp only [A060130]

end A060130

/-! ## A060130.P15313573400153626075

`A055091(A060119(n))`
-/

namespace A060130.P15313573400153626075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055091 (A060119 n).toNat

end

end A060130.P15313573400153626075

namespace A060130

/-- `A055091(A060119(n))` -/
def P15313573400153626075.Spec : Prop :=
  ∀ n, P15313573400153626075.a n = A060130 n

end A060130

/-! ## A060130.P2822611444618260962

`A000120(A275727(n))`
-/

namespace A060130.P2822611444618260962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A275727 n).toNat

end

end A060130.P2822611444618260962

namespace A060130

/-- `A000120(A275727(n))` -/
def P2822611444618260962.Spec : Prop :=
  ∀ n, P2822611444618260962.a n = A060130 n

end A060130

/-! ## A060130.P13385895565226276795

`A001222(A275735(n))`
-/

namespace A060130.P13385895565226276795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A275735 n).toNat

end

end A060130.P13385895565226276795

namespace A060130

/-- `A001222(A275735(n))` -/
def P13385895565226276795.Spec : Prop :=
  ∀ n, P13385895565226276795.a n = A060130 n

end A060130

/-! ## A060130.P3413016566016979406

`A275946(n)+A275962(n)`
-/

namespace A060130.P3413016566016979406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275946 n + A275962 n

end

end A060130.P3413016566016979406

namespace A060130

/-- `A275946(n)+A275962(n)` -/
def P3413016566016979406.Spec : Prop :=
  ∀ n, P3413016566016979406.a n = A060130 n

end A060130

/-! ## A060130.P9471352982278680376

`A275948(n)+A275964(n)`
-/

namespace A060130.P9471352982278680376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275948 n + A275964 n

end

end A060130.P9471352982278680376

namespace A060130

/-- `A275948(n)+A275964(n)` -/
def P9471352982278680376.Spec : Prop :=
  ∀ n, P9471352982278680376.a n = A060130 n

end A060130

/-! ## A060130.P8658949641117078166

`A060129(n)-A060128(n)`
-/

namespace A060130.P8658949641117078166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 n - A060128 n

end

end A060130.P8658949641117078166

namespace A060130

/-- `A060129(n)-A060128(n)` -/
def P8658949641117078166.Spec : Prop :=
  ∀ n, P8658949641117078166.a n = A060130 n

/-- Found by the tactic `unfold_references`. -/
theorem P8658949641117078166.correct : P8658949641117078166.Spec := by
  intro n
  simp only [A060130, Nat.add_sub_cancel, A060130.P8658949641117078166.a, A060130.P13983426075283678403.a, A060128, A060128.P8126266743795021499.a, A060129, A060129.P1451503764109404867.a, A257687, A257687.P7012285749589745258.a, A084558, A084558.P8374569854218058976.a, A275851, A275851.P14930903077410984904.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A231720, A231720.P17111948023975065534.a, A275849, A275849.P4895897018110962975.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275850, A275850.P3951182528396381145.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060130

/-! ## A060130.P18090212302320702546

`A257511(n)+a(A257684(n))` with `a(0)=0`
-/

namespace A060130.P18090212302320702546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A257511 n + a (A257684 n).toNat

end

end A060130.P18090212302320702546

namespace A060130

/-- `A257511(n)+a(A257684(n))` -/
def P18090212302320702546.Spec : Prop :=
  ∀ n, P18090212302320702546.a n = A060130 n

end A060130

/-! ## A060130.P7828484010814350848

`A001221(A275733(n))`
-/

namespace A060130.P7828484010814350848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A275733 n).toNat

end

end A060130.P7828484010814350848

namespace A060130

/-- `A001221(A275733(n))` -/
def P7828484010814350848.Spec : Prop :=
  ∀ n, P7828484010814350848.a n = A060130 n

end A060130

/-! ## A060130.P11329619532804078726

`A001222(A275733(n))`
-/

namespace A060130.P11329619532804078726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A275733 n).toNat

end

end A060130.P11329619532804078726

namespace A060130

/-- `A001222(A275733(n))` -/
def P11329619532804078726.Spec : Prop :=
  ∀ n, P11329619532804078726.a n = A060130 n

end A060130

/-! ## A060130.P8140230863660232963

`A001222(A275734(n))`
-/

namespace A060130.P8140230863660232963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A275734 n).toNat

end

end A060130.P8140230863660232963

namespace A060130

/-- `A001222(A275734(n))` -/
def P8140230863660232963.Spec : Prop :=
  ∀ n, P8140230863660232963.a n = A060130 n

end A060130

/-! ## A060130.P15071554763712302476

`A069010(A277012(n))`
-/

namespace A060130.P15071554763712302476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A277012 n).toNat

end

end A060130.P15071554763712302476

namespace A060130

/-- `A069010(A277012(n))` -/
def P15071554763712302476.Spec : Prop :=
  ∀ n, P15071554763712302476.a n = A060130 n

end A060130

/-! ## A060130.P16812445336610428277

`A046660(A275725(n))`
-/

namespace A060130.P16812445336610428277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A275725 n).toNat

end

end A060130.P16812445336610428277

namespace A060130

/-- `A046660(A275725(n))` -/
def P16812445336610428277.Spec : Prop :=
  ∀ n, P16812445336610428277.a n = A060130 n

end A060130

/-! ## A060130.P8666023114427513942

`∑{e}[A275733(n), #]`
-/

namespace A060130.P8666023114427513942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275733 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060130.P8666023114427513942

namespace A060130

/-- `∑{e}[A275733(n), #]` -/
def P8666023114427513942.Spec : Prop :=
  ∀ n, (P8666023114427513942.a n : ℤ) = A060130 n

end A060130

/-! ## A060130.P14168592514198068114

`∑{e}[A275734(n), #]`
-/

namespace A060130.P14168592514198068114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060130.P14168592514198068114

namespace A060130

/-- `∑{e}[A275734(n), #]` -/
def P14168592514198068114.Spec : Prop :=
  ∀ n, (P14168592514198068114.a n : ℤ) = A060130 n

end A060130

/-! ## A060130.P14334721791844857753

`∑{e}[A275735(n), #]`
-/

namespace A060130.P14334721791844857753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275735 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060130.P14334721791844857753

namespace A060130

/-- `∑{e}[A275735(n), #]` -/
def P14334721791844857753.Spec : Prop :=
  ∀ n, (P14334721791844857753.a n : ℤ) = A060130 n

end A060130

/-! ## A060130.P5219308749167375299

`∑{e}[A278234(n), #]`
-/

namespace A060130.P5219308749167375299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278234 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060130.P5219308749167375299

namespace A060130

/-- `∑{e}[A278234(n), #]` -/
def P5219308749167375299.Spec : Prop :=
  ∀ n, (P5219308749167375299.a n : ℤ) = A060130 n

end A060130

/-! ## A060130.P3183858118823930433

`∑{e}[A278235(n), #]`
-/

namespace A060130.P3183858118823930433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278235 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060130.P3183858118823930433

namespace A060130

/-- `∑{e}[A278235(n), #]` -/
def P3183858118823930433.Spec : Prop :=
  ∀ n, (P3183858118823930433.a n : ℤ) = A060130 n

end A060130

/-! ## A060130.P8126095418886427981

`A276004(n)+A060500(n)`
-/

namespace A060130.P8126095418886427981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 n + A060500 n

end

end A060130.P8126095418886427981

namespace A060130

/-- `A276004(n)+A060500(n)` -/
def P8126095418886427981.Spec : Prop :=
  ∀ n, P8126095418886427981.a n = A060130 n

end A060130

/-!
# A060131: a(n) = A072411(A275725(n)); order of each permutation listed in tables A060117 and A060118, i.e., the least common multiple of the cycle sizes.

The programs for A060131, there is no canonical definition to state claims against.
-/

/-! ## A060131.P591050982821476024

`A055092(A060120(n))`
-/

namespace A060131.P591050982821476024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055092 (A060120 n).toNat

end

end A060131.P591050982821476024

/-! ## A060131.P12582155398081115866

`A072411(A275725(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060131.P12582155398081115866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072411 (A275725 n).toNat

end

end A060131.P12582155398081115866

/-! ## A060131.P3848132048453673724

`A055092(A060119(n))`
-/

namespace A060131.P3848132048453673724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055092 (A060119 n).toNat

end

end A060131.P3848132048453673724

/-! ## A060131.P3518281299616213573

`A290107(lcm(A278225(n), A329601(n+1)))`
-/

namespace A060131.P3518281299616213573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290107 (Int.lcm (A278225 n) (A329601 (n + 1)))

end

end A060131.P3518281299616213573

/-! ## A060131.P3750379068988956115

`A290107(lcm(11, A278225(n)))`
-/

namespace A060131.P3750379068988956115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290107 (Int.lcm 11 (A278225 n))

end

end A060131.P3750379068988956115

/-! ## A060131.P1111749472378247739

`A290107(11*A278225(n))`
-/

namespace A060131.P1111749472378247739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290107 (11 * A278225 n).toNat

end

end A060131.P1111749472378247739

/-! ## A060131.P14735539505748415842

`A157754(A275725(n)+A000007(n))`
-/

namespace A060131.P14735539505748415842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157754 (A275725 n + A000007 n).toNat

end

end A060131.P14735539505748415842

/-!
# A060132: Positions of the permutations which have the same rank in A055089 and A060117, i.e., the fixed points of permutations A060119 and A060126.

The programs for A060132, there is no canonical definition to state claims against.
-/

/-! ## A060132.P2172136082519030218

`∪[A059590(n), A064637(n)]`
-/

namespace A060132.P2172136082519030218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064637 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060132.P2172136082519030218

/-! ## A060132.P9351494768611412718

`eq[n, A060119(n)]`
-/

namespace A060132.P9351494768611412718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060119 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060132.P9351494768611412718

/-! ## A060132.P14263178980689776584

`eq[n, A060126(n)]`
-/

namespace A060132.P14263178980689776584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060132.P14263178980689776584

/-! ## A060132.P518480804937861020

`eq[A056019(n), A060120(n)]`
-/

namespace A060132.P518480804937861020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060132.P518480804937861020

/-! ## A060132.P7111281384051697268

`eq[A060125(n), A060127(n)]`
-/

namespace A060132.P7111281384051697268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060127 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060132.P7111281384051697268

/-! ## A060132.P9733611962243114429

`eq[A007623(n), A064039(n+1)]`
-/

namespace A060132.P9733611962243114429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007623 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064039 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060132.P9733611962243114429

/-! ## A060132.P3961123421958476114

`record[gcd(n*A000120(n), A060126(n))]`
-/

namespace A060132.P3961123421958476114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) * A000120 n) (A060126 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060132.P3961123421958476114

/-! ## A060132.P16852973708327042496

`eq[n, A056019(A060120(n))]`
-/

namespace A060132.P16852973708327042496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 (A060120 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060132.P16852973708327042496

/-! ## A060132.P2096521172219486900

`eq[n, A060125(A060127(n))]`
-/

namespace A060132.P2096521172219486900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A060127 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060132.P2096521172219486900

/-! ## A060132.P4139980979010638605

`record[gcd(n, A060119(A004526(n)))]`
-/

namespace A060132.P4139980979010638605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A060119 (A004526 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060132.P4139980979010638605

/-!
# A060133: Positions of the permutations which have the same rank in A055089 and A060118, i.e., the fixed points of permutations A060120 and A060127.

The programs for A060133, there is no canonical definition to state claims against.
-/

/-! ## A060133.P15085873135100951652

`∩[A014489(n), A060132(n)]`
-/

namespace A060133.P15085873135100951652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014489 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060132 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060133.P15085873135100951652

/-! ## A060133.P10594950816884160620

`∩[A014489(n), A261220(n)]`
-/

namespace A060133.P10594950816884160620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014489 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060133.P10594950816884160620

/-! ## A060133.P16724140098706254749

`∩[A060132(n), A261220(n)]`
-/

namespace A060133.P16724140098706254749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060133.P16724140098706254749

/-! ## A060133.P17756640770525995910

`∩[A060132(n), A276005(n)]`
-/

namespace A060133.P17756640770525995910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276005 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060133.P17756640770525995910

/-! ## A060133.P7476302170649417928

`eq[n, A060120(n)]`
-/

namespace A060133.P7476302170649417928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P7476302170649417928

/-! ## A060133.P12563344635350667391

`eq[n, A060127(n)]`
-/

namespace A060133.P12563344635350667391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060127 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P12563344635350667391

/-! ## A060133.P14023795563672597254

`eq[n, A060119(A056019(n))]`
-/

namespace A060133.P14023795563672597254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060119 (A056019 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P14023795563672597254

/-! ## A060133.P7119082682784450296

`eq[n, A056019(A060126(n))]`
-/

namespace A060133.P7119082682784450296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056019 (A060126 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P7119082682784450296

/-! ## A060133.P15859531169734239719

`eq[n, A060125(A060119(n))]`
-/

namespace A060133.P15859531169734239719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A060119 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P15859531169734239719

/-! ## A060133.P9233542796787057239

`eq[n, A060126(A060125(n))]`
-/

namespace A060133.P9233542796787057239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060126 (A060125 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060133.P9233542796787057239

/-!
# A060134: Positions of permutations produced by the transposition sequence A060135 in A055089.

The programs for A060134, there is no canonical definition to state claims against.
-/

/-! ## A060134.P4167037075147088478

`A057113(∪[A004907(n+1), A143003(n)])`
-/

namespace A060134.P4167037075147088478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004907 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143003 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057113 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A060134.P4167037075147088478

/-!
# A060135: Sequence of adjacent transpositions (a[n] a[n]+1), which, when starting from the identity permutation and applied successively, produce a Hamiltonian circuit through all permutations of S_4, in such a way that S_{n-1} is always traversed before the rest of S_n. Furthermore, each subsequence from the first to the (n!-1)-th term is palindromic.

The programs for A060135, there is no canonical definition to state claims against.
-/

/-! ## A060135.P840248268640859495

`gcd(n+1, row(2^col(n))+1)`
-/

namespace A060135.P840248268640859495
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (SequenceMachineLib.triRow (2 ^ SequenceMachineLib.triCol n) + 1)

end

end A060135.P840248268640859495

/-! ## A060135.P14764193746698076322

`C(C(n, 5)²%3+2, gcd(2, n))`
-/

namespace A060135.P14764193746698076322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose n 5 ^ 2 % 3 + 2) (Nat.gcd 2 n)

end

end A060135.P14764193746698076322

/-! ## A060135.P2926369932367030736

`gcd((floor(5*n/3)+1)*(n+1)/∏{p}[n+1, #], ∏{p}[n+1, #])`
-/

namespace A060135.P2926369932367030736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((⌊5 * ((n : ℚ) / 3)⌋ + 1 : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)))) ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ)

end

end A060135.P2926369932367030736

/-! ## A060135.P8949052105145042002

`gcd(n+1, A140207(n)+1)`
-/

namespace A060135.P8949052105145042002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A140207 n + 1)

end

end A060135.P8949052105145042002

/-! ## A060135.P12245916750619442772

`n%A037126(col(n)+1)+1`
-/

namespace A060135.P12245916750619442772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A037126 (SequenceMachineLib.triCol n + 1)) + 1

end

end A060135.P12245916750619442772

/-!
# A060136: Square array read by antidiagonals with T(n,k)=T(n,k-1)^2+n*T(n,k-1)+1 and T(n,0)=0.

The programs for A060136, there is no canonical definition to state claims against.
-/

/-! ## A060136.P16126186389580688137

`A267215(A136170(n)+A025581(n))`
-/

namespace A060136.P16126186389580688137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267215 (A136170 n + A025581 n).toNat

end

end A060136.P16126186389580688137

/-! ## A060136.P11181460386117730765

`A325368(A125800(n+1))%A047848(n)`
-/

namespace A060136.P11181460386117730765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325368 (A125800 (n + 1)).toNat) (A047848 n)

end

end A060136.P11181460386117730765

/-! ## A060136.P14969885142319710857

`A325368(A125800(n+1))-char[A000096(n)]`
-/

namespace A060136.P14969885142319710857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (A125800 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A060136.P14969885142319710857

/-! ## A060136.P9030908695189796825

`A325368(A125800(n+1))-Δ[A002024(n+1)]`
-/

namespace A060136.P9030908695189796825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (A125800 (n + 1)).toNat - (f1 (n + 1) - f1 n)

end

end A060136.P9030908695189796825

/-! ## A060136.P7519208532389469567

`A001221(A130321(n))*A325368(A125800(n+1))`
-/

namespace A060136.P7519208532389469567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A130321 n).toNat * A325368 (A125800 (n + 1)).toNat

end

end A060136.P7519208532389469567

/-!
# A060137: Square array read by antidiagonals with T(n,k)=T(n,k-1)^2-n*T(n,k-1)+1 and T(n,0)=0.

The programs for A060137, there is no canonical definition to state claims against.
-/

/-! ## A060137.P4523994736726268256

`floor(A060136(n)/A030706(A089759(n)))`
-/

namespace A060137.P4523994736726268256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A060136 n : ℚ) / (A030706 ((A089759 n).toNat + 1) : ℚ)⌋

end

end A060137.P4523994736726268256

/-! ## A060137.P6918068111056091216

`and(A060136(n), A088503(A011782(n)))`
-/

namespace A060137.P6918068111056091216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060136 n) (A088503 (A011782 n).toNat)

end

end A060137.P6918068111056091216

/-! ## A060137.P17410890538801491684

`and(A003277(A099036(n)), A060136(n))`
-/

namespace A060137.P17410890538801491684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003277 (A099036 n).toNat) (A060136 n)

end

end A060137.P17410890538801491684

/-! ## A060137.P724400809708410678

`gcd(A059252(A154231(n)), A060136(n))`
-/

namespace A060137.P724400809708410678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059252 (A154231 n).toNat) (A060136 n)

end

end A060137.P724400809708410678

/-! ## A060137.P8184125715028769851

`A060136(n)^A060136(A005100(n+1))`
-/

namespace A060137.P8184125715028769851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060136 n : ℚ) ^ (A060136 (A005100 (n + 1)).toNat : ℤ)

end

end A060137.P8184125715028769851

/-!
# A060138: Ordered set S defined by these rules: 0 and 2 are in S and if x is a nonzero number in S, then 2x-1 and 4x are in S.

The programs for A060138, the canonical program `A060138.P11251087805116196023` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060138 has offset 0).

The definition of A060138 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4181 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060138.P11251087805116196023

`A006257(A003714(n))+A003714(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060138

/-- `A006257(A003714(n))+A003714(n)` -/
def P11251087805116196023.Spec : Prop :=
  ∀ n, P11251087805116196023.a n = A060138 n

theorem P11251087805116196023.correct : P11251087805116196023.Spec := by
  intro n
  simp only [A060138]

end A060138

/-! ## A060138.P8363355553812645109

`record[A038556(n)-A084099(n+2)]`
-/

namespace A060138.P8363355553812645109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038556 n - A084099 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P8363355553812645109

namespace A060138

/-- `record[A038556(n)-A084099(n+2)]` -/
def P8363355553812645109.Spec : Prop :=
  ∀ n, P8363355553812645109.a n = A060138 n

end A060138

/-! ## A060138.P9148729450109589430

`record[A003188(2*n)-A003817(n)]`
-/

namespace A060138.P9148729450109589430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (2 * n) - A003817 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P9148729450109589430

namespace A060138

/-- `record[A003188(2*n)-A003817(n)]` -/
def P9148729450109589430.Spec : Prop :=
  ∀ n, P9148729450109589430.a n = A060138 n

end A060138

/-! ## A060138.P2403306051654921107

`eq[2, A000040(a(A334749(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A060138.P2403306051654921107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A000040 (f2 (A334749 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060138.P2403306051654921107

namespace A060138

/-- `eq[2, A000040(a(A334749(n)))]` -/
def P2403306051654921107.Spec : Prop :=
  ∀ n, (P2403306051654921107.a n : ℤ) = A060138 n

end A060138

/-! ## A060138.P12159595770145231515

`A057427(n)+eq[1, A334749(n+1)]`
-/

namespace A060138.P12159595770145231515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A060138.P12159595770145231515

namespace A060138

/-- `A057427(n)+eq[1, A334749(n+1)]` -/
def P12159595770145231515.Spec : Prop :=
  ∀ n, P12159595770145231515.a n = A060138 n

end A060138

/-! ## A060138.P16663828314604412141

`record[A231550(n)+A090996(n)]`
-/

namespace A060138.P16663828314604412141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231550 n + A090996 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P16663828314604412141

namespace A060138

/-- `record[A231550(n)+A090996(n)]` -/
def P16663828314604412141.Spec : Prop :=
  ∀ n, P16663828314604412141.a n = A060138 n

end A060138

/-! ## A060138.P9373693336955599980

`record[A265263(n)+A006257(A265263(n))]`
-/

namespace A060138.P9373693336955599980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265263 n + A006257 (A265263 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P9373693336955599980

namespace A060138

/-- `record[A265263(n)+A006257(A265263(n))]` -/
def P9373693336955599980.Spec : Prop :=
  ∀ n, P9373693336955599980.a n = A060138 n

end A060138

/-! ## A060138.P7736497036073885108

`A057427(n)+eq[1, A327616(n+1)]`
-/

namespace A060138.P7736497036073885108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A060138.P7736497036073885108

namespace A060138

/-- `A057427(n)+eq[1, A327616(n+1)]` -/
def P7736497036073885108.Spec : Prop :=
  ∀ n, P7736497036073885108.a n = A060138 n

end A060138

/-! ## A060138.P3189326861307519805

`record[A038554(n+1)+n%2]`
-/

namespace A060138.P3189326861307519805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038554 (n + 1) + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P3189326861307519805

namespace A060138

/-- `record[A038554(n+1)+n%2]` -/
def P3189326861307519805.Spec : Prop :=
  ∀ n, P3189326861307519805.a n = A060138 n

end A060138

/-! ## A060138.P9961466390421185176

`record[A038556(n)-A038554(n)]`
-/

namespace A060138.P9961466390421185176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038556 n - A038554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P9961466390421185176

namespace A060138

/-- `record[A038556(n)-A038554(n)]` -/
def P9961466390421185176.Spec : Prop :=
  ∀ n, P9961466390421185176.a n = A060138 n

end A060138

/-! ## A060138.P3337428890431574063

`record[A048724(n)-A086099(2*n)]`
-/

namespace A060138.P3337428890431574063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048724 n - A086099 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P3337428890431574063

namespace A060138

/-- `record[A048724(n)-A086099(2*n)]` -/
def P3337428890431574063.Spec : Prop :=
  ∀ n, P3337428890431574063.a n = A060138 n

end A060138

/-! ## A060138.P9661749667177001185

`record[A038554(n+1)+A007814(A006519(n+2)+1)]`
-/

namespace A060138.P9661749667177001185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038554 (n + 1) + A007814 (A006519 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P9661749667177001185

namespace A060138

/-- `record[A038554(n+1)+A007814(A006519(n+2)+1)]` -/
def P9661749667177001185.Spec : Prop :=
  ∀ n, P9661749667177001185.a n = A060138 n

end A060138

/-! ## A060138.P9585051173587547124

`record[A115384(2*A231550(n))]`
-/

namespace A060138.P9585051173587547124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 (2 * A231550 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P9585051173587547124

namespace A060138

/-- `record[A115384(2*A231550(n))]` -/
def P9585051173587547124.Spec : Prop :=
  ∀ n, P9585051173587547124.a n = A060138 n

end A060138

/-! ## A060138.P7979848489603541820

`record[A028242(record[A233280(n+1)])]`
-/

namespace A060138.P7979848489603541820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233280 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P7979848489603541820

namespace A060138

/-- `record[A028242(record[A233280(n+1)])]` -/
def P7979848489603541820.Spec : Prop :=
  ∀ n, P7979848489603541820.a n = A060138 n

end A060138

/-! ## A060138.P2105327284223539216

`record[A115384(A231550(2*n))]`
-/

namespace A060138.P2105327284223539216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 (A231550 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P2105327284223539216

namespace A060138

/-- `record[A115384(A231550(2*n))]` -/
def P2105327284223539216.Spec : Prop :=
  ∀ n, P2105327284223539216.a n = A060138 n

end A060138

/-! ## A060138.P12016149379575111747

`A060973(A048297(n))`
-/

namespace A060138.P12016149379575111747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060973 (A048297 n).toNat

end

end A060138.P12016149379575111747

namespace A060138

/-- `A060973(A048297(n))` -/
def P12016149379575111747.Spec : Prop :=
  ∀ n, P12016149379575111747.a n = A060138 n

end A060138

/-! ## A060138.P6175379833680722258

`A352228(A048297(n)+1)`
-/

namespace A060138.P6175379833680722258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352228 (A048297 n + 1).toNat

end

end A060138.P6175379833680722258

namespace A060138

/-- `A352228(A048297(n)+1)` -/
def P6175379833680722258.Spec : Prop :=
  ∀ n, P6175379833680722258.a n = A060138 n

end A060138

/-! ## A060138.P16074898136745104407

`record[A038554(2*n+1)-A038554(n)]`
-/

namespace A060138.P16074898136745104407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038554 (2 * n + 1) - A038554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060138.P16074898136745104407

namespace A060138

/-- `record[A038554(2*n+1)-A038554(n)]` -/
def P16074898136745104407.Spec : Prop :=
  ∀ n, P16074898136745104407.a n = A060138 n

end A060138

/-!
# A060139: Ordered set S defined by these rules: 0 and 1 are in S and if x is a nonzero number in S, then 3x-1 and 9x are in S.

The programs for A060139, there is no canonical definition to state claims against.
-/

/-! ## A060139.P5120647471190426491

`eq[A060374(A008344(n+1)), A338245(n)]`
-/

namespace A060139.P5120647471190426491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060374 (A008344 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060139.P5120647471190426491

/-! ## A060139.P17978694893132291414

`record[A135550(∑[A058630(n)])]`
-/

namespace A060139.P17978694893132291414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058630 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135550 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060139.P17978694893132291414

/-! ## A060139.P439863458211282639

`record[A335466(3*n+1)%A379419(n+1)]`
-/

namespace A060139.P439863458211282639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335466 (3 * n + 1)) (A379419 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060139.P439863458211282639

/-! ## A060139.P14998953677516783629

`eq[A008683(A230698(n)), A254623(n)]`
-/

namespace A060139.P14998953677516783629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A230698 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254623 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060139.P14998953677516783629

/-! ## A060139.P13884172361077924921

`eq[A117621(A090285(n)), A261596(n+1)]`
-/

namespace A060139.P13884172361077924921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117621 (A090285 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261596 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060139.P13884172361077924921

/-!
# A060140: Ordered set S defined by these rules: 0 and 1 are in S and if x is a nonzero number in S, then 3x and 9x+1 are in S.

The programs for A060140, the canonical program `A060140.P10089229504658294474` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060140 has offset 0).

The definition of A060140 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060140.P10089229504658294474

`A005836(A003714(n)+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060140

/-- `A005836(A003714(n)+1)` -/
def P10089229504658294474.Spec : Prop :=
  ∀ n, P10089229504658294474.a n = A060140 n

theorem P10089229504658294474.correct : P10089229504658294474.Spec := by
  intro n
  simp only [A060140]

end A060140

/-! ## A060140.P1738999533944668121

`A005836(eq[n, and(n, 3*n)]+1)`
-/

namespace A060140.P1738999533944668121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A060140.P1738999533944668121

namespace A060140

/-- `A005836(eq[n, and(n, 3*n)]+1)` -/
def P1738999533944668121.Spec : Prop :=
  ∀ n, P1738999533944668121.a n = A060140 n

end A060140

/-! ## A060140.P10727515426152014835

`record[C(and(n, 3*n), n)*A005836(n+1)]`
-/

namespace A060140.P10727515426152014835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Nat.land n (3 * n)) n : ℤ) * A005836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P10727515426152014835

namespace A060140

/-- `record[C(and(n, 3*n), n)*A005836(n+1)]` -/
def P10727515426152014835.Spec : Prop :=
  ∀ n, P10727515426152014835.a n = A060140 n

end A060140

/-! ## A060140.P6128317986726846307

`A003278(A003714(n)+1)-1`
-/

namespace A060140.P6128317986726846307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003278 (A003714 n + 1).toNat - 1

end

end A060140.P6128317986726846307

namespace A060140

/-- `A003278(A003714(n)+1)-1` -/
def P6128317986726846307.Spec : Prop :=
  ∀ n, P6128317986726846307.a n = A060140 n

end A060140

/-! ## A060140.P9519821042767541142

`record[A005836(n+1)/A227349(n)]`
-/

namespace A060140.P9519821042767541142
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005836 (n + 1) : ℚ) / (A227349 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P9519821042767541142

namespace A060140

/-- `record[A005836(n+1)/A227349(n)]` -/
def P9519821042767541142.Spec : Prop :=
  ∀ n, P9519821042767541142.a n = (A060140 n : ℚ)

end A060140

/-! ## A060140.P770095934475817326

`record[A005836(n+1)/A245195(n)]`
-/

namespace A060140.P770095934475817326
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005836 (n + 1) : ℚ) / (A245195 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P770095934475817326

namespace A060140

/-- `record[A005836(n+1)/A245195(n)]` -/
def P770095934475817326.Spec : Prop :=
  ∀ n, P770095934475817326.a n = (A060140 n : ℚ)

end A060140

/-! ## A060140.P6603303865279042205

`record[A005836(n+1)/A284580(n)]`
-/

namespace A060140.P6603303865279042205
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005836 (n + 1) : ℚ) / (A284580 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P6603303865279042205

namespace A060140

/-- `record[A005836(n+1)/A284580(n)]` -/
def P6603303865279042205.Spec : Prop :=
  ∀ n, P6603303865279042205.a n = (A060140 n : ℚ)

end A060140

/-! ## A060140.P6381035320775381166

`record[A005836(n+1)/A344180(n)]`
-/

namespace A060140.P6381035320775381166
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005836 (n + 1) : ℚ) / (A344180 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P6381035320775381166

namespace A060140

/-- `record[A005836(n+1)/A344180(n)]` -/
def P6381035320775381166.Spec : Prop :=
  ∀ n, P6381035320775381166.a n = (A060140 n : ℚ)

end A060140

/-! ## A060140.P12977953652589045968

`record[gcd(A005836(n+1), A348710(n))]`
-/

namespace A060140.P12977953652589045968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005836 (n + 1)) (A348710 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P12977953652589045968

namespace A060140

/-- `record[gcd(A005836(n+1), A348710(n))]` -/
def P12977953652589045968.Spec : Prop :=
  ∀ n, (P12977953652589045968.a n : ℤ) = A060140 n

end A060140

/-! ## A060140.P5256279907647555424

`record[A365278(n)]`
-/

namespace A060140.P5256279907647555424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060140.P5256279907647555424

namespace A060140

/-- `record[A365278(n)]` -/
def P5256279907647555424.Spec : Prop :=
  ∀ n, P5256279907647555424.a n = A060140 n

end A060140

/-! ## A060140.P4630020133091434655

`A365278(A003714(n))`
-/

namespace A060140.P4630020133091434655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365278 (A003714 n).toNat

end

end A060140.P4630020133091434655

namespace A060140

/-- `A365278(A003714(n))` -/
def P4630020133091434655.Spec : Prop :=
  ∀ n, P4630020133091434655.a n = A060140 n

end A060140

/-! ## A060140.P14435868507481452660

`∩[A328727(n+1), A319497(n)]`
-/

namespace A060140.P14435868507481452660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328727 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319497 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060140.P14435868507481452660

namespace A060140

/-- `∩[A328727(n+1), A319497(n)]` -/
def P14435868507481452660.Spec : Prop :=
  ∀ n, (P14435868507481452660.a n : ℤ) = A060140 n

end A060140

/-! ## A060140.P1407570130503046378

`∩[A005836(n+1), A328727(n+1)]`
-/

namespace A060140.P1407570130503046378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328727 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060140.P1407570130503046378

namespace A060140

/-- `∩[A005836(n+1), A328727(n+1)]` -/
def P1407570130503046378.Spec : Prop :=
  ∀ n, (P1407570130503046378.a n : ℤ) = A060140 n

end A060140

/-! ## A060140.P12004353503433177797

`∩[A082575(n+1), A328727(n+1)]`
-/

namespace A060140.P12004353503433177797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082575 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328727 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060140.P12004353503433177797

namespace A060140

/-- `∩[A082575(n+1), A328727(n+1)]` -/
def P12004353503433177797.Spec : Prop :=
  ∀ n, (P12004353503433177797.a n : ℤ) = A060140 n

end A060140

/-! ## A060140.P16754936133540908307

`A379658(A048678(A048678(A048679(n))))`
-/

namespace A060140.P16754936133540908307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379658 (A048678 (A048678 (A048679 n).toNat).toNat).toNat

end

end A060140.P16754936133540908307

namespace A060140

/-- `A379658(A048678(A048678(A048679(n))))` -/
def P16754936133540908307.Spec : Prop :=
  ∀ n, P16754936133540908307.a n = A060140 n

end A060140

/-!
# A060141: Ordered set S defined by these rules: 0 and 1 are in S and if x is a nonzero number in S, then 3x and 9x+2 are in S.

The programs for A060141, the canonical program `A060141.P5689329236640195433` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060141 has offset 0).

The definition of A060141 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060141.P5689329236640195433

`A060140(n)+A060140(A066628(n))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060141

/-- `A060140(n)+A060140(A066628(n))` -/
def P5689329236640195433.Spec : Prop :=
  ∀ n, P5689329236640195433.a n = A060141 n

theorem P5689329236640195433.correct : P5689329236640195433.Spec := by
  intro n
  simp only [A060141]

end A060141

/-! ## A060141.P7448705434681235687

`A008344(A060139(n)+1)`
-/

namespace A060141.P7448705434681235687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008344 (A060139 n + 1).toNat

end

end A060141.P7448705434681235687

namespace A060141

/-- `A008344(A060139(n)+1)` -/
def P7448705434681235687.Spec : Prop :=
  ∀ n, P7448705434681235687.a n = A060141 n

end A060141

/-! ## A060141.P6135494270297275020

`record[gcd(n, A333773(n))]`
-/

namespace A060141.P6135494270297275020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A333773 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060141.P6135494270297275020

namespace A060141

/-- `record[gcd(n, A333773(n))]` -/
def P6135494270297275020.Spec : Prop :=
  ∀ n, (P6135494270297275020.a n : ℤ) = A060141 n

end A060141

/-! ## A060141.P14738640090409615856

`eq[n-2*n, A333773(2*n)]`
-/

namespace A060141.P14738640090409615856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (2 * n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333773 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060141.P14738640090409615856

namespace A060141

/-- `eq[n-2*n, A333773(2*n)]` -/
def P14738640090409615856.Spec : Prop :=
  ∀ n, (P14738640090409615856.a n : ℤ) = A060141 n

end A060141

/-! ## A060141.P596280891098303289

`record[A333773(n)%A008619(A004488(n))]`
-/

namespace A060141.P596280891098303289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333773 n) (A008619 (A004488 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060141.P596280891098303289

namespace A060141

/-- `record[A333773(n)%A008619(A004488(n))]` -/
def P596280891098303289.Spec : Prop :=
  ∀ n, P596280891098303289.a n = A060141 n

end A060141

/-!
# A060142: Ordered set S defined by these rules: 0 is in S and if x is in S then 2x+1 and 4x are in S.

The programs for A060142, there is no canonical definition to state claims against.
-/

/-! ## A060142.P17918333271822201957

`floor(A219608(1+n)/2)`
-/

namespace A060142.P17918333271822201957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A219608 (1 + n) : ℚ) / 2⌋

end

end A060142.P17918333271822201957

/-! ## A060142.P11812847213841194859

`floor(A307096(n+1)/4)`
-/

namespace A060142.P11812847213841194859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A307096 (n + 1) : ℚ) / 4⌋

end

end A060142.P11812847213841194859

/-! ## A060142.P5157693791435465361

`(A219608(n+1)-1)/2`
-/

namespace A060142.P5157693791435465361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219608 (n + 1) - 1 : ℚ) / 2

end

end A060142.P5157693791435465361

/-! ## A060142.P3604848956682339145

`∪[A000225(n), A383668(n+1)]`
-/

namespace A060142.P3604848956682339145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060142.P3604848956682339145

/-! ## A060142.P10860256500814757658

`∪[A192112(n+1), A383668(n+1)]`
-/

namespace A060142.P10860256500814757658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192112 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060142.P10860256500814757658

/-! ## A060142.P5496620823712536865

`∑[A219609(n+1)]-A219609(n+1)`
-/

namespace A060142.P5496620823712536865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A219609 (n + 1)

end

end A060142.P5496620823712536865

/-! ## A060142.P5486068738859409767

`A336231(A026351(n))`
-/

namespace A060142.P5486068738859409767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336231 (A026351 n).toNat

end

end A060142.P5486068738859409767

/-! ## A060142.P1520841512943643643

`record[and(3*n+2, A006257(n))]`
-/

namespace A060142.P1520841512943643643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * n + 2 : ℤ) (A006257 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060142.P1520841512943643643

/-! ## A060142.P15631990980846709738

`lt[A213191(A361020(2*n)), 1]`
-/

namespace A060142.P15631990980846709738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213191 (A361020 (2 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060142.P15631990980846709738

/-! ## A060142.P2098280444347342426

`eq[2, A020639(A124758(n)+1)]`
-/

namespace A060142.P2098280444347342426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A124758 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060142.P2098280444347342426

/-! ## A060142.P6286551584930612039

`comp[A320730(n+1)]`
-/

namespace A060142.P6286551584930612039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320730 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A060142.P6286551584930612039

/-! ## A060142.P14905331884032390295

`eq[0, A343030(n)]`
-/

namespace A060142.P14905331884032390295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343030 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060142.P14905331884032390295

/-! ## A060142.P8571971914743260260

`lt[A316831(n), 2]`
-/

namespace A060142.P8571971914743260260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316831 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060142.P8571971914743260260

/-! ## A060142.P2004581734744560451

`record[n*A086747(n)]`
-/

namespace A060142.P2004581734744560451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A086747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060142.P2004581734744560451

/-! ## A060142.P4423141864481660014

`eq[A000120(n), A004718(n)]`
-/

namespace A060142.P4423141864481660014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P4423141864481660014

/-! ## A060142.P10239721535556872005

`eq[A053985(n), A065620(n)]`
-/

namespace A060142.P10239721535556872005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053985 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065620 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P10239721535556872005

/-! ## A060142.P11320487817693368143

`eq[A057427(n), A086747(n)]`
-/

namespace A060142.P11320487817693368143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086747 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P11320487817693368143

/-! ## A060142.P12986878129240551231

`eq[A086747(n), A101825(n)]`
-/

namespace A060142.P12986878129240551231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086747 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101825 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P12986878129240551231

/-! ## A060142.P5264960284707044159

`eq[A000120(n), A343029(n)]`
-/

namespace A060142.P5264960284707044159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343029 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P5264960284707044159

/-! ## A060142.P9473085130410415002

`eq[A004718(n), A343029(n)]`
-/

namespace A060142.P9473085130410415002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343029 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060142.P9473085130410415002

/-!
# A060143: a(n) = floor(n/tau), where tau = (1 + sqrt(5))/2.

The programs for A060143, the canonical program `A060143.P4349736368293734599` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060143 has offset 0).

The definition of A060143 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060143.P4349736368293734599

`floor(n*ϕ)-n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060143

/-- `floor(n*ϕ)-n` -/
def P4349736368293734599.Spec : Prop :=
  ∀ n, P4349736368293734599.a n = A060143 n

theorem P4349736368293734599.correct : P4349736368293734599.Spec := by
  intro n
  simp only [A060143]

end A060143

/-! ## A060143.P18317565343527125334

`floor(gcd(n, n)/ϕ)`
-/

namespace A060143.P18317565343527125334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.gcd n n : ℝ) / Real.goldenRatio⌋

end

end A060143.P18317565343527125334

namespace A060143

/-- `floor(gcd(n, n)/ϕ)` -/
def P18317565343527125334.Spec : Prop :=
  ∀ n, P18317565343527125334.a n = A060143 n

end A060143

/-! ## A060143.P8371122565009932158

`floor(or(n, n)/ϕ)`
-/

namespace A060143.P8371122565009932158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor n n : ℝ) / Real.goldenRatio⌋

end

end A060143.P8371122565009932158

namespace A060143

/-- `floor(or(n, n)/ϕ)` -/
def P8371122565009932158.Spec : Prop :=
  ∀ n, P8371122565009932158.a n = A060143 n

end A060143

/-! ## A060143.P2500580953785151777

`and(floor(n/ϕ), -1)`
-/

namespace A060143.P2500580953785151777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℝ) / Real.goldenRatio⌋ (-1)

end

end A060143.P2500580953785151777

namespace A060143

/-- `and(floor(n/ϕ), -1)` -/
def P2500580953785151777.Spec : Prop :=
  ∀ n, P2500580953785151777.a n = A060143 n

end A060143

/-! ## A060143.P9775847134721484856

`floor(xor(n, char[1])/ϕ)`
-/

namespace A060143.P9775847134721484856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor n (if ∃ j, f1 j = n then 1 else 0) : ℝ) / Real.goldenRatio⌋

end

end A060143.P9775847134721484856

namespace A060143

/-- `floor(xor(n, char[1])/ϕ)` -/
def P9775847134721484856.Spec : Prop :=
  ∀ n, P9775847134721484856.a n = A060143 n

end A060143

/-! ## A060143.P9144101103184605713

`fp[floor(ϕ*(n+ϕ))]`
-/

namespace A060143.P9144101103184605713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * ((n : ℝ) + Real.goldenRatio)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A060143.P9144101103184605713

namespace A060143

/-- `fp[floor(ϕ*(n+ϕ))]` -/
def P9144101103184605713.Spec : Prop :=
  ∀ n, (P9144101103184605713.a n : ℤ) = A060143 n

end A060143

/-! ## A060143.P3031263522583649320

`xor(1, xor(1, floor(n/ϕ)))`
-/

namespace A060143.P3031263522583649320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.xor 1 ⌊(n : ℝ) / Real.goldenRatio⌋)

end

end A060143.P3031263522583649320

namespace A060143

/-- `xor(1, xor(1, floor(n/ϕ)))` -/
def P3031263522583649320.Spec : Prop :=
  ∀ n, P3031263522583649320.a n = A060143 n

end A060143

/-! ## A060143.P1111569803703290883

`ceil(ϕ*n)%(1+n)`
-/

namespace A060143.P1111569803703290883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.goldenRatio * (n : ℝ)⌉ (1 + n : ℤ)

end

end A060143.P1111569803703290883

namespace A060143

/-- `ceil(ϕ*n)%(1+n)` -/
def P1111569803703290883.Spec : Prop :=
  ∀ n, P1111569803703290883.a n = A060143 n

end A060143

/-! ## A060143.P13549839401529786430

`lcm((-1)^n, floor(n/ϕ))`
-/

namespace A060143.P13549839401529786430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) ⌊(n : ℝ) / Real.goldenRatio⌋

end

end A060143.P13549839401529786430

namespace A060143

/-- `lcm((-1)^n, floor(n/ϕ))` -/
def P13549839401529786430.Spec : Prop :=
  ∀ n, (P13549839401529786430.a n : ℤ) = A060143 n

end A060143

/-! ## A060143.P4666681856680262933

`floor(n/(2*cos(π/5)))`
-/

namespace A060143.P4666681856680262933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / (2 * Real.cos (Real.pi / 5))⌋

end

end A060143.P4666681856680262933

namespace A060143

/-- `floor(n/(2*cos(π/5)))` -/
def P4666681856680262933.Spec : Prop :=
  ∀ n, P4666681856680262933.a n = A060143 n

end A060143

/-! ## A060143.P7044821008949157623

`floor(((2*n)%2+n)/ϕ)`
-/

namespace A060143.P7044821008949157623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n % 2 + n : ℕ) : ℝ) / Real.goldenRatio⌋

end

end A060143.P7044821008949157623

namespace A060143

/-- `floor(((2*n)%2+n)/ϕ)` -/
def P7044821008949157623.Spec : Prop :=
  ∀ n, P7044821008949157623.a n = A060143 n

end A060143

/-! ## A060143.P5643046806064292844

`floor((C(2, n+2)+n)/ϕ)`
-/

namespace A060143.P5643046806064292844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose 2 (n + 2) + n : ℝ) / Real.goldenRatio⌋

end

end A060143.P5643046806064292844

namespace A060143

/-- `floor((C(2, n+2)+n)/ϕ)` -/
def P5643046806064292844.Spec : Prop :=
  ∀ n, P5643046806064292844.a n = A060143 n

end A060143

/-! ## A060143.P10460018004380012492

`-ceil(xor(n-1, -1)/ϕ)`
-/

namespace A060143.P10460018004380012492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈(Int.xor ((n : ℤ) - 1) (-1) : ℝ) / Real.goldenRatio⌉

end

end A060143.P10460018004380012492

namespace A060143

/-- `-ceil(xor(n-1, -1)/ϕ)` -/
def P10460018004380012492.Spec : Prop :=
  ∀ n, P10460018004380012492.a n = A060143 n

end A060143

/-! ## A060143.P9502090736619858449

`ceil((n-1)/(acot(n-2)+ϕ))`
-/

namespace A060143.P9502090736619858449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - 1 : ℝ) / (SequenceMachineLib.acot ((n : ℤ) - 2 : ℝ) + Real.goldenRatio)⌉

end

end A060143.P9502090736619858449

namespace A060143

/-- `ceil((n-1)/(acot(n-2)+ϕ))` -/
def P9502090736619858449.Spec : Prop :=
  ∀ n, P9502090736619858449.a n = A060143 n

end A060143

/-! ## A060143.P16933718490709368018

`n-1-a(ceil((n-1)/ϕ))` with `a(0)=0`
-/

namespace A060143.P16933718490709368018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - 1 - a ⌈((n : ℤ) - 1 : ℝ) / Real.goldenRatio⌉.toNat

end

end A060143.P16933718490709368018

namespace A060143

/-- `n-1-a(ceil((n-1)/ϕ))` -/
def P16933718490709368018.Spec : Prop :=
  ∀ n, P16933718490709368018.a n = A060143 n

end A060143

/-! ## A060143.P10489508397436230360

`n-(a(a(n-1)+1)+1)` with `a(0)=0, a(1)=0`
-/

namespace A060143.P10489508397436230360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  (n : ℤ) - (a (a (n - 1) + 1).toNat + 1)

end

end A060143.P10489508397436230360

namespace A060143

/-- `n-(a(a(n-1)+1)+1)` -/
def P10489508397436230360.Spec : Prop :=
  ∀ n, P10489508397436230360.a n = A060143 n

end A060143

/-! ## A060143.P1271158855898385977

`floor(n*sin(π/5)/sin(2*π/5))`
-/

namespace A060143.P1271158855898385977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sin (Real.pi / 5) / Real.sin (2 * (Real.pi / 5))⌋

end

end A060143.P1271158855898385977

namespace A060143

/-- `floor(n*sin(π/5)/sin(2*π/5))` -/
def P1271158855898385977.Spec : Prop :=
  ∀ n, P1271158855898385977.a n = A060143 n

end A060143

/-! ## A060143.P4044710532544015411

`∑[char[A004956(n+1)]]`
-/

namespace A060143.P4044710532544015411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060143.P4044710532544015411

namespace A060143

/-- `∑[char[A004956(n+1)]]` -/
def P4044710532544015411.Spec : Prop :=
  ∀ n, (P4044710532544015411.a n : ℤ) = A060143 n

end A060143

/-! ## A060143.P11979344394031445437

`∑[char[A026351(n+1)]]`
-/

namespace A060143.P11979344394031445437
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060143.P11979344394031445437

namespace A060143

/-- `∑[char[A026351(n+1)]]` -/
def P11979344394031445437.Spec : Prop :=
  ∀ n, (P11979344394031445437.a n : ℤ) = A060143 n

end A060143

/-! ## A060143.P11980723092695742249

`A005206((n-1)%(n+1))`
-/

namespace A060143.P11980723092695742249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A060143.P11980723092695742249

namespace A060143

/-- `A005206((n-1)%(n+1))` -/
def P11980723092695742249.Spec : Prop :=
  ∀ n, P11980723092695742249.a n = A060143 n

end A060143

/-!
# A060144: a(n) = floor(n/(1+phi)), or equivalently floor(n/phi^2), where phi is the golden ratio (A001622).

The programs for A060144, the canonical program `A060144.P10883378031164971370` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060144 has offset 0).

The definition of A060144 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n/ϕ²)` (program `A060144.P10883378031164971370`, by `A060144.P10883378031164971370.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060144.P10883378031164971370

`floor(n/ϕ²)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060144

/-- `floor(n/ϕ²)` -/
def P10883378031164971370.Spec : Prop :=
  ∀ n, P10883378031164971370.a n = A060144 n

theorem P10883378031164971370.correct : P10883378031164971370.Spec := by
  intro n
  simp only [A060144]

end A060144

/-! ## A060144.P11389506239476500556

`floor(n/(1+ϕ))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060144.P11389506239476500556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / (1 + Real.goldenRatio)⌋

end

end A060144.P11389506239476500556

namespace A060144

/-- `floor(n/(1+ϕ))` -/
def P11389506239476500556.Spec : Prop :=
  ∀ n, P11389506239476500556.a n = A060144 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11389506239476500556.correct : P11389506239476500556.Spec := by
  intro n
  simp only [A060144, Nat.add_sub_cancel, A060144.P11389506239476500556.a, A060144.P10883378031164971370.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A060144

/-! ## A060144.P1313244568995691237

`fp[ϕ*n+n]-1`
-/

namespace A060144.P1313244568995691237
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio * (n : ℝ) + (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) - 1

end

end A060144.P1313244568995691237

namespace A060144

/-- `fp[ϕ*n+n]-1` -/
def P1313244568995691237.Spec : Prop :=
  ∀ n, P1313244568995691237.a n = A060144 n

end A060144

/-! ## A060144.P3652956153934669557

`fp[ϕ*(n+ϕ)+n]`
-/

namespace A060144.P3652956153934669557
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio * ((n : ℝ) + Real.goldenRatio) + (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A060144.P3652956153934669557

namespace A060144

/-- `fp[ϕ*(n+ϕ)+n]` -/
def P3652956153934669557.Spec : Prop :=
  ∀ n, (P3652956153934669557.a n : ℤ) = A060144 n

end A060144

/-! ## A060144.P5640545848313890645

`n%∑[char[ceil(ϕ*n)]]`
-/

namespace A060144.P5640545848313890645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (n : ℝ)⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060144.P5640545848313890645

namespace A060144

/-- `n%∑[char[ceil(ϕ*n)]]` -/
def P5640545848313890645.Spec : Prop :=
  ∀ n, (P5640545848313890645.a n : ℤ) = A060144 n

end A060144

/-! ## A060144.P17964274663990367746

`lcm(2, 2*n)-ceil(ϕ*n)`
-/

namespace A060144.P17964274663990367746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (2 * n) : ℤ) - ⌈Real.goldenRatio * (n : ℝ)⌉

end

end A060144.P17964274663990367746

namespace A060144

/-- `lcm(2, 2*n)-ceil(ϕ*n)` -/
def P17964274663990367746.Spec : Prop :=
  ∀ n, P17964274663990367746.a n = A060144 n

end A060144

/-! ## A060144.P13553325086802786874

`gcd(n, 2*n)-ceil(n/ϕ)`
-/

namespace A060144.P13553325086802786874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (2 * n) : ℤ) - ⌈(n : ℝ) / Real.goldenRatio⌉

end

end A060144.P13553325086802786874

namespace A060144

/-- `gcd(n, 2*n)-ceil(n/ϕ)` -/
def P13553325086802786874.Spec : Prop :=
  ∀ n, P13553325086802786874.a n = A060144 n

end A060144

/-! ## A060144.P14551465204761958891

`xor(1, 2*n+1)-ceil(ϕ*n)`
-/

namespace A060144.P14551465204761958891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (2 * n + 1) : ℤ) - ⌈Real.goldenRatio * (n : ℝ)⌉

end

end A060144.P14551465204761958891

namespace A060144

/-- `xor(1, 2*n+1)-ceil(ϕ*n)` -/
def P14551465204761958891.Spec : Prop :=
  ∀ n, P14551465204761958891.a n = A060144 n

end A060144

/-! ## A060144.P15692095051787062070

`floor((n-1-a(n-1))/ϕ)` with `a(0)=0`
-/

namespace A060144.P15692095051787062070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊((n : ℤ) - 1 - a (n - 1) : ℝ) / Real.goldenRatio⌋

end

end A060144.P15692095051787062070

namespace A060144

/-- `floor((n-1-a(n-1))/ϕ)` -/
def P15692095051787062070.Spec : Prop :=
  ∀ n, P15692095051787062070.a n = A060144 n

end A060144

/-! ## A060144.P7104957388807373269

`-ceil((a(n-1)-(n-1))/ϕ)` with `a(0)=0`
-/

namespace A060144.P7104957388807373269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  -⌈(a (n - 1) - ((n : ℤ) - 1) : ℝ) / Real.goldenRatio⌉

end

end A060144.P7104957388807373269

namespace A060144

/-- `-ceil((a(n-1)-(n-1))/ϕ)` -/
def P7104957388807373269.Spec : Prop :=
  ∀ n, P7104957388807373269.a n = A060144 n

end A060144

/-! ## A060144.P10384531792250077259

`floor((a(a(n-1)+1)+n)/3)` with `a(0)=0, a(1)=0`
-/

namespace A060144.P10384531792250077259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ⌊(a (a (n - 1) + 1).toNat + (n : ℤ) : ℚ) / 3⌋

end

end A060144.P10384531792250077259

namespace A060144

/-- `floor((a(a(n-1)+1)+n)/3)` -/
def P10384531792250077259.Spec : Prop :=
  ∀ n, P10384531792250077259.a n = A060144 n

end A060144

/-! ## A060144.P4203218025576436579

`floor((1-ϕ)*(a(n-1)-(n-1)))` with `a(0)=0`
-/

namespace A060144.P4203218025576436579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(1 - Real.goldenRatio) * (a (n - 1) - ((n : ℤ) - 1) : ℝ)⌋

end

end A060144.P4203218025576436579

namespace A060144

/-- `floor((1-ϕ)*(a(n-1)-(n-1)))` -/
def P4203218025576436579.Spec : Prop :=
  ∀ n, P4203218025576436579.a n = A060144 n

end A060144

/-! ## A060144.P951946114770725950

`and(2*n+1, 2*n)-ceil(ϕ*n)`
-/

namespace A060144.P951946114770725950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land (2 * n + 1) (2 * n) : ℤ) - ⌈Real.goldenRatio * (n : ℝ)⌉

end

end A060144.P951946114770725950

namespace A060144

/-- `and(2*n+1, 2*n)-ceil(ϕ*n)` -/
def P951946114770725950.Spec : Prop :=
  ∀ n, P951946114770725950.a n = A060144 n

end A060144

/-! ## A060144.P3796510667593483539

`∑[char[Δ[A283969(n)]]]`
-/

namespace A060144.P3796510667593483539
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283969 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060144.P3796510667593483539

namespace A060144

/-- `∑[char[Δ[A283969(n)]]]` -/
def P3796510667593483539.Spec : Prop :=
  ∀ n, (P3796510667593483539.a n : ℤ) = A060144 n

end A060144

/-! ## A060144.P8165612304875155001

`2*n-A004956(n)`
-/

namespace A060144.P8165612304875155001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A004956 n

end

end A060144.P8165612304875155001

namespace A060144

/-- `2*n-A004956(n)` -/
def P8165612304875155001.Spec : Prop :=
  ∀ n, P8165612304875155001.a n = A060144 n

end A060144

/-! ## A060144.P13853402473223237929

`3*n-A004957(n)`
-/

namespace A060144.P13853402473223237929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - A004957 n

end

end A060144.P13853402473223237929

namespace A060144

/-- `3*n-A004957(n)` -/
def P13853402473223237929.Spec : Prop :=
  ∀ n, P13853402473223237929.a n = A060144 n

end A060144

/-! ## A060144.P15573735940532477132

`∑[char[A004957(n+1)]]`
-/

namespace A060144.P15573735940532477132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060144.P15573735940532477132

namespace A060144

/-- `∑[char[A004957(n+1)]]` -/
def P15573735940532477132.Spec : Prop :=
  ∀ n, (P15573735940532477132.a n : ℤ) = A060144 n

end A060144

/-! ## A060144.P1083249716406159447

`∑[char[A026352(n+1)]]`
-/

namespace A060144.P1083249716406159447
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060144.P1083249716406159447

namespace A060144

/-- `∑[char[A026352(n+1)]]` -/
def P1083249716406159447.Spec : Prop :=
  ∀ n, (P1083249716406159447.a n : ℤ) = A060144 n

end A060144

/-!
# A060145: a(n) = floor(n/tau) - floor(n/(1 + tau)).

The programs for A060145, the canonical program `A060145.P2356780660523061251` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060145 has offset 0).

The definition of A060145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060145.P3623246936878389422

`(2*ceil(n/ϕ))%(n+1)`
-/

namespace A060145.P3623246936878389422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * ⌈(n : ℝ) / Real.goldenRatio⌉) (n + 1 : ℤ)

end

end A060145.P3623246936878389422

namespace A060145

/-- `(2*ceil(n/ϕ))%(n+1)` -/
def P3623246936878389422.Spec : Prop :=
  ∀ n, P3623246936878389422.a n = A060145 n

end A060145

/-! ## A060145.P10775087021524349108

`floor(n/ϕ)-floor(n/ϕ²)`
-/

namespace A060145.P10775087021524349108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋ - ⌊(n : ℝ) / Real.goldenRatio ^ 2⌋

end

end A060145.P10775087021524349108

namespace A060145

/-- `floor(n/ϕ)-floor(n/ϕ²)` -/
def P10775087021524349108.Spec : Prop :=
  ∀ n, P10775087021524349108.a n = A060145 n

end A060145

/-! ## A060145.P2356780660523061251

`abs(A060144(n)-A060143(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060145

/-- `abs(A060144(n)-A060143(n))` -/
def P2356780660523061251.Spec : Prop :=
  ∀ n, P2356780660523061251.a n = A060145 n

theorem P2356780660523061251.correct : P2356780660523061251.Spec := by
  intro n
  simp only [A060145]

end A060145

/-! ## A060145.P872485279716878195

`∑[A189479(n+1)-A189661(n+1)]`
-/

namespace A060145.P872485279716878195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189479 (n + 1) - A189661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060145.P872485279716878195

namespace A060145

/-- `∑[A189479(n+1)-A189661(n+1)]` -/
def P872485279716878195.Spec : Prop :=
  ∀ n, P872485279716878195.a n = A060145 n

end A060145

/-! ## A060145.P9750668385725927647

`∑[A287523(n+1)-A289034(n+1)]`
-/

namespace A060145.P9750668385725927647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287523 (n + 1) - A289034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060145.P9750668385725927647

namespace A060145

/-- `∑[A287523(n+1)-A289034(n+1)]` -/
def P9750668385725927647.Spec : Prop :=
  ∀ n, P9750668385725927647.a n = A060145 n

end A060145

/-! ## A060145.P164288777102149134

`∑[A287523(n+1)-A287523(A026351(n))]`
-/

namespace A060145.P164288777102149134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287523 (n + 1) - A287523 (A026351 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060145.P164288777102149134

namespace A060145

/-- `∑[A287523(n+1)-A287523(A026351(n))]` -/
def P164288777102149134.Spec : Prop :=
  ∀ n, P164288777102149134.a n = A060145 n

end A060145

/-!
# A060146: Take the first 2n integers and using each integer once and only once as either a numerator or a denominator, construct n fractions whose sum is an integer; a(n) = number of distinct solutions for n.

The programs for A060146, there is no canonical definition to state claims against.
-/

/-! ## A060146.P9182184345579880148

`or(A038722(A180402(n+1)), A180399(n))`
-/

namespace A060146.P9182184345579880148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A038722 (A180402 (n + 1)).toNat) (A180399 n)

end

end A060146.P9182184345579880148

/-! ## A060146.P15389757265934993659

`or(A187181(A047852(n)), A317757(n+1))`
-/

namespace A060146.P15389757265934993659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A187181 (A047852 n).toNat) (A317757 (n + 1))

end

end A060146.P15389757265934993659

/-!
# A060147: Nim-binomial transform of the Nim-squares sequence {0,1,3,2,6,7,5,4,13,12,14,...}.

The programs for A060147, there is no canonical definition to state claims against.
-/

/-! ## A060147.P10697706831448029732

`A006042(char[2^n]*n)`
-/

namespace A060147.P10697706831448029732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006042 ((if ∃ j, f1 j = n then 1 else 0) * n)

end

end A060147.P10697706831448029732

/-! ## A060147.P13426149765836414507

`A006042(n)*A209229(n)`
-/

namespace A060147.P13426149765836414507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006042 n * A209229 n

end

end A060147.P13426149765836414507

/-! ## A060147.P8001147178542692473

`and(A006042(n), A099893(n))`
-/

namespace A060147.P8001147178542692473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006042 n) (A099893 n)

end

end A060147.P8001147178542692473

/-! ## A060147.P6023757316801615713

`A006042(n)*A255738(n+1)`
-/

namespace A060147.P6023757316801615713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006042 n * A255738 (n + 1)

end

end A060147.P6023757316801615713

/-! ## A060147.P11774069333283324086

`char[2^n]*A006017(A023416(n))`
-/

namespace A060147.P11774069333283324086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A006017 (A023416 n).toNat

end

end A060147.P11774069333283324086

/-! ## A060147.P17008776537420860635

`A006017(A023416(n))*A209229(n)`
-/

namespace A060147.P17008776537420860635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006017 (A023416 n).toNat * A209229 n

end

end A060147.P17008776537420860635

/-! ## A060147.P3147901657121306691

`A006017(A023416(n))*A048298(A038573(n))`
-/

namespace A060147.P3147901657121306691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006017 (A023416 n).toNat * A048298 (A038573 n).toNat

end

end A060147.P3147901657121306691

/-! ## A060147.P11304944318998755847

`A335535(A160679(n*char[A001316(n)]))`
-/

namespace A060147.P11304944318998755847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335535 (A160679 (n * (if ∃ j, f1 j = (n : ℤ) then 1 else 0))).toNat

end

end A060147.P11304944318998755847

/-! ## A060147.P9494099826562959758

`A051910(A000096(n*A209229(n)))`
-/

namespace A060147.P9494099826562959758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051910 (A000096 ((n : ℤ) * A209229 n).toNat).toNat

end

end A060147.P9494099826562959758

/-! ## A060147.P5380089950793905941

`A051910(A048298(n)+∑[n])`
-/

namespace A060147.P5380089950793905941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051910 (A048298 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060147.P5380089950793905941

/-!
# A060148: Number of closed forest meander systems with 2n crossings.

The programs for A060148, there is no canonical definition to state claims against.
-/

/-! ## A060148.P15883484404248261009

`A375085(A048871(n+1))`
-/

namespace A060148.P15883484404248261009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375085 (A048871 (n + 1)).toNat

end

end A060148.P15883484404248261009

/-! ## A060148.P11000734789108423962

`A287597(A383437(n+1))`
-/

namespace A060148.P11000734789108423962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287597 (A383437 (n + 1)).toNat

end

end A060148.P11000734789108423962

/-!
# A060149: Number of homogeneous generators of degree n for graded algebra associated with meanders.

The programs for A060149, there is no canonical definition to state claims against.
-/

/-! ## A060149.P1510242187356003776

`A200329(A019544(n+2)+1)`
-/

namespace A060149.P1510242187356003776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200329 (A019544 (n + 2) + 1).toNat

end

end A060149.P1510242187356003776

/-! ## A060149.P1066591337969551526

`A274640(2*n*A127715(n))`
-/

namespace A060149.P1066591337969551526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274640 (2 * ((n : ℤ) * A127715 n)).toNat

end

end A060149.P1066591337969551526

/-!
# A060150: a(0) = 1; for n > 0, binomial(2n-1, n-1)^2.

The programs for A060150, the canonical program `A060150.P5157050367033873665` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060150 has offset 0).

The definition of A060150 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060150.P5157050367033873665

`A088218(n)²`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060150

/-- `A088218(n)²` -/
def P5157050367033873665.Spec : Prop :=
  ∀ n, P5157050367033873665.a n = A060150 n

theorem P5157050367033873665.correct : P5157050367033873665.Spec := by
  intro n
  simp only [A060150]

end A060150

/-! ## A060150.P1081834750888642802

`C(row(2*n²), n)²`
-/

namespace A060150.P1081834750888642802
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow (2 * n ^ 2)) n ^ 2

end

end A060150.P1081834750888642802

namespace A060150

/-- `C(row(2*n²), n)²` -/
def P1081834750888642802.Spec : Prop :=
  ∀ n, (P1081834750888642802.a n : ℤ) = A060150 n

end A060150

/-! ## A060150.P14622227159537269309

`C(abs(1-2*n), n)²`
-/

namespace A060150.P14622227159537269309
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (2 * n : ℤ)|.toNat n ^ 2

end

end A060150.P14622227159537269309

namespace A060150

/-- `C(abs(1-2*n), n)²` -/
def P14622227159537269309.Spec : Prop :=
  ∀ n, (P14622227159537269309.a n : ℤ) = A060150 n

end A060150

/-! ## A060150.P15037599854896196213

`ceil((C(2*n, n)/2)²)`
-/

namespace A060150.P15037599854896196213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose (2 * n) n : ℚ) / 2) ^ 2⌉

end

end A060150.P15037599854896196213

namespace A060150

/-- `ceil((C(2*n, n)/2)²)` -/
def P15037599854896196213.Spec : Prop :=
  ∀ n, P15037599854896196213.a n = A060150 n

end A060150

/-! ## A060150.P3208413454433707865

`round(C(2*n, n)/2)²`
-/

namespace A060150.P3208413454433707865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / 2) ^ 2

end

end A060150.P3208413454433707865

namespace A060150

/-- `round(C(2*n, n)/2)²` -/
def P3208413454433707865.Spec : Prop :=
  ∀ n, P3208413454433707865.a n = A060150 n

end A060150

/-! ## A060150.P11637148085581177181

`ceil(C(n+n, n)/2)²`
-/

namespace A060150.P11637148085581177181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + n) n : ℚ) / 2⌉ ^ 2

end

end A060150.P11637148085581177181

namespace A060150

/-- `ceil(C(n+n, n)/2)²` -/
def P11637148085581177181.Spec : Prop :=
  ∀ n, P11637148085581177181.a n = A060150 n

end A060150

/-! ## A060150.P12641568909284016911

`C(abs(1-2*n), n)^2`
-/

namespace A060150.P12641568909284016911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (2 * n : ℤ)|.toNat n ^ 2

end

end A060150.P12641568909284016911

namespace A060150

/-- `C(abs(1-2*n), n)^2` -/
def P12641568909284016911.Spec : Prop :=
  ∀ n, (P12641568909284016911.a n : ℤ) = A060150 n

end A060150

/-! ## A060150.P2088000161980958876

`(lcm(2, C(2*n, n))/2)²`
-/

namespace A060150.P2088000161980958876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm 2 (Nat.choose (2 * n) n) : ℚ) / 2) ^ 2

end

end A060150.P2088000161980958876

namespace A060150

/-- `(lcm(2, C(2*n, n))/2)²` -/
def P2088000161980958876.Spec : Prop :=
  ∀ n, P2088000161980958876.a n = (A060150 n : ℚ)

end A060150

/-! ## A060150.P3801403490188839664

`floor(-(C(2*n, n)/2))²`
-/

namespace A060150.P3801403490188839664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊-((Nat.choose (2 * n) n : ℚ) / 2)⌋ ^ 2

end

end A060150.P3801403490188839664

namespace A060150

/-- `floor(-(C(2*n, n)/2))²` -/
def P3801403490188839664.Spec : Prop :=
  ∀ n, P3801403490188839664.a n = A060150 n

end A060150

/-! ## A060150.P14115250006509495055

`∑{d}[1-2*n, C(#, n)²]`
-/

namespace A060150.P14115250006509495055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.choose d n ^ 2

end

end A060150.P14115250006509495055

namespace A060150

/-- `∑{d}[1-2*n, C(#, n)²]` -/
def P14115250006509495055.Spec : Prop :=
  ∀ n, (P14115250006509495055.a n : ℤ) = A060150 n

end A060150

/-!
# A060151: Number of base n digits required to write n!.

The programs for A060151, there is no canonical definition to state claims against.
-/

/-! ## A060151.P3990028472189349522

`A074184(char[1]+n+1)`
-/

namespace A060151.P3990028472189349522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074184 ((if ∃ j, f1 j = n then 1 else 0) + (n + 1))

end

end A060151.P3990028472189349522

/-! ## A060151.P14223397712032847431

`A277674(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A060151.P14223397712032847431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A277674 n + a (n - 1)

end

end A060151.P14223397712032847431

/-! ## A060151.P1988788372686228442

`A039960(n+1)%(n+1)+1`
-/

namespace A060151.P1988788372686228442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039960 (n + 1)) (n + 1 : ℤ) + 1

end

end A060151.P1988788372686228442

/-! ## A060151.P13373236422964172099

`A057427(n)+A039960(n+1)`
-/

namespace A060151.P13373236422964172099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A039960 (n + 1)

end

end A060151.P13373236422964172099

/-! ## A060151.P6246471018862812925

`A074184(n+1)+A063524(n)`
-/

namespace A060151.P6246471018862812925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074184 (n + 1) + A063524 n

end

end A060151.P6246471018862812925

/-! ## A060151.P10555055297136222036

`A039960(n+1)-A057428(n)`
-/

namespace A060151.P10555055297136222036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039960 (n + 1) - A057428 n

end

end A060151.P10555055297136222036

/-! ## A060151.P10627508846667251183

`A074184(n+1)-A159075(n)`
-/

namespace A060151.P10627508846667251183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074184 (n + 1) - A159075 n

end

end A060151.P10627508846667251183

/-! ## A060151.P17870683185564041775

`A074184(n+1)*A373565(n)`
-/

namespace A060151.P17870683185564041775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074184 (n + 1) * A373565 n

end

end A060151.P17870683185564041775

/-! ## A060151.P12306386882429316401

`A039960(n+1)+A039960(C(a(n-1), n))` with `a(0)=1`
-/

namespace A060151.P12306386882429316401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A039960 (n + 1) + A039960 (Nat.choose (a (n - 1)).toNat n)

end

end A060151.P12306386882429316401

/-! ## A060151.P894756126595948018

`A209229(A209229(n)+n)+A074184(n+1)`
-/

namespace A060151.P894756126595948018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A209229 n + (n : ℤ)).toNat + A074184 (n + 1)

end

end A060151.P894756126595948018

/-! ## A060151.P16770940437333912810

`A039960(n+1)+A057428(2*n)²`
-/

namespace A060151.P16770940437333912810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039960 (n + 1) + A057428 (2 * n) ^ 2

end

end A060151.P16770940437333912810

/-! ## A060151.P17044998667987174069

`A039960(n+1)+n/A065033(2*n)`
-/

namespace A060151.P17044998667987174069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039960 (n + 1) : ℚ) + (n : ℚ) / (A065033 (2 * n) : ℚ)

end

end A060151.P17044998667987174069

/-! ## A060151.P10074304606449176297

`A065033(2*n+1)+A039960(n+1)-A065033(2*n)`
-/

namespace A060151.P10074304606449176297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n + 1) + (A039960 (n + 1) - A065033 (2 * n))

end

end A060151.P10074304606449176297

/-! ## A060151.P561882652801989558

`A236858(2*n+1)+A039960(n+1)-A236858(2*n)`
-/

namespace A060151.P561882652801989558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236858 (2 * n + 1) + (A039960 (n + 1) - A236858 (2 * n))

end

end A060151.P561882652801989558

/-! ## A060151.P16980699904849639672

`A209229(n²+3)+A074184(n+1)`
-/

namespace A060151.P16980699904849639672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (n ^ 2 + 3) + A074184 (n + 1)

end

end A060151.P16980699904849639672

/-!
# A060154: Table T(n,k) by antidiagonals of n^k mod k [n,k >= 1].

The programs for A060154, there is no canonical definition to state claims against.
-/

/-! ## A060154.P7465413846005027164

`A114448(∑[char[∑[n]]]²-n)`
-/

namespace A060154.P7465413846005027164
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114448 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A060154.P7465413846005027164

/-! ## A060154.P7565330895925750819

`((col(n)+1)^(row(n)-col(n)+1))%(row(n)-col(n)+1)`
-/

namespace A060154.P7565330895925750819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ))) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A060154.P7565330895925750819

/-! ## A060154.P16533593211517867076

`A051129(n+1)%(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A060154.P16533593211517867076
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051129 (n + 1)) ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))

end

end A060154.P16533593211517867076

/-! ## A060154.P2712176311451468446

`A156353(n+1)%(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A060154.P2712176311451468446
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156353 (n + 1)) ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))

end

end A060154.P2712176311451468446

/-! ## A060154.P591982072687864612

`A051129(n+1)%A004736(n+1)`
-/

namespace A060154.P591982072687864612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051129 (n + 1)) (A004736 (n + 1))

end

end A060154.P591982072687864612

/-! ## A060154.P13208500332575453823

`A156353(n+1)%A004736(n+1)`
-/

namespace A060154.P13208500332575453823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156353 (n + 1)) (A004736 (n + 1))

end

end A060154.P13208500332575453823

/-! ## A060154.P7271139973578942467

`A009998(comp[∑[n+1]])%A004736(n+1)`
-/

namespace A060154.P7271139973578942467
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A009998 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) (A004736 (n + 1))

end

end A060154.P7271139973578942467

/-! ## A060154.P4245635523347676915

`(A002260(n+1)^A004736(n+1))%A004736(n+1)`
-/

namespace A060154.P4245635523347676915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A002260 (n + 1) : ℚ) ^ (A004736 (n + 1) : ℤ))) (A004736 (n + 1))

end

end A060154.P4245635523347676915

/-! ## A060154.P11284808589155350084

`A051128(∑[char[∑[n]]]²-n)%(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A060154.P11284808589155350084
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
  Int.tmod (A051128 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)) ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))

end

end A060154.P11284808589155350084

/-! ## A060154.P7478663608359479173

`A051128(A038722(n+1))%A004736(n+1)`
-/

namespace A060154.P7478663608359479173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051128 (A038722 (n + 1)).toNat) (A004736 (n + 1))

end

end A060154.P7478663608359479173

/-! ## A060154.P12004236947308366244

`A338280(n+2)%(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A060154.P12004236947308366244
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A338280 (n + 2)) ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))

end

end A060154.P12004236947308366244

/-! ## A060154.P5459277766649662132

`A338280(n+2)%A004736(n+1)`
-/

namespace A060154.P5459277766649662132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A338280 (n + 2)) (A004736 (n + 1))

end

end A060154.P5459277766649662132

/-! ## A060154.P3208228499184874683

`A094263(∑[2*n]%comp[∑[n]]+comp[∑[n]]-n)`
-/

namespace A060154.P3208228499184874683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094263 ((((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℕ) : ℤ) + ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ))).toNat

end

end A060154.P3208228499184874683

/-! ## A060154.P12712080613504785930

`A051129(n+1)%A000005(A130321(n))`
-/

namespace A060154.P12712080613504785930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051129 (n + 1)) (A000005 (A130321 n).toNat)

end

end A060154.P12712080613504785930

/-! ## A060154.P5767642801138538479

`A156353(n+1)%A000005(A130321(n))`
-/

namespace A060154.P5767642801138538479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156353 (n + 1)) (A000005 (A130321 n).toNat)

end

end A060154.P5767642801138538479

/-! ## A060154.P12652892448705480704

`A338280(n+2)%A000005(A130321(n))`
-/

namespace A060154.P12652892448705480704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A338280 (n + 2)) (A000005 (A130321 n).toNat)

end

end A060154.P12652892448705480704

/-!
# A060155: Table T(n,k) by antidiagonals of floor(n^k/k) [n,k >= 1].

The programs for A060155, the canonical program `A060155.P3988702080630872113` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060155 has offset 1).

The definition of A060155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4579 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060155.P1325609639256755796

`floor((col(n)+1)^(row(n)-col(n)+1)/(row(n)-col(n)+1))`
-/

namespace A060155.P1325609639256755796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ) / ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ)⌋

end

end A060155.P1325609639256755796

namespace A060155

/-- `floor((col(n)+1)^(row(n)-col(n)+1)/(row(n)-col(n)+1))` -/
def P1325609639256755796.Spec : Prop :=
  ∀ n, P1325609639256755796.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P502961533050782433

`floor(A051129(n+1)/(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060155.P502961533050782433
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℚ)⌋

end

end A060155.P502961533050782433

namespace A060155

/-- `floor(A051129(n+1)/(C(comp[∑[n]]-n, 2)-n))` -/
def P502961533050782433.Spec : Prop :=
  ∀ n, P502961533050782433.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P3988702080630872113

`floor(A051129(n+1)/A004736(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060155

/-- `floor(A051129(n+1)/A004736(n+1))` -/
def P3988702080630872113.Spec : Prop :=
  ∀ n, P3988702080630872113.a n = A060155 (n + 1)

theorem P3988702080630872113.correct : P3988702080630872113.Spec := by
  intro n
  simp only [A060155, Nat.add_sub_cancel]

end A060155

/-! ## A060155.P9789505828837270030

`floor(A051129(n+1)/(A025581(n)+1))`
-/

namespace A060155.P9789505828837270030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / (A025581 n + 1 : ℚ)⌋

end

end A060155.P9789505828837270030

namespace A060155

/-- `floor(A051129(n+1)/(A025581(n)+1))` -/
def P9789505828837270030.Spec : Prop :=
  ∀ n, P9789505828837270030.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P3517220061474816199

`floor(A051129(n+1)/sqrt(A055461(n+1)))`
-/

namespace A060155.P3517220061474816199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℝ) / Real.sqrt (A055461 (n + 1) : ℝ)⌋

end

end A060155.P3517220061474816199

namespace A060155

/-- `floor(A051129(n+1)/sqrt(A055461(n+1)))` -/
def P3517220061474816199.Spec : Prop :=
  ∀ n, P3517220061474816199.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P4287113253526402537

`floor(A051129(n+1)/A002260(A278818(n)))`
-/

namespace A060155.P4287113253526402537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / (A002260 (A278818 n).toNat : ℚ)⌋

end

end A060155.P4287113253526402537

namespace A060155

/-- `floor(A051129(n+1)/A002260(A278818(n)))` -/
def P4287113253526402537.Spec : Prop :=
  ∀ n, P4287113253526402537.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P15107657819201752288

`floor(A051129(n+1)/A002260(A038722(n+1)))`
-/

namespace A060155.P15107657819201752288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / (A002260 (A038722 (n + 1)).toNat : ℚ)⌋

end

end A060155.P15107657819201752288

namespace A060155

/-- `floor(A051129(n+1)/A002260(A038722(n+1)))` -/
def P15107657819201752288.Spec : Prop :=
  ∀ n, P15107657819201752288.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P3269877516863227889

`floor(A051128(A038722(n+1))/A004736(n+1))`
-/

namespace A060155.P3269877516863227889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051128 (A038722 (n + 1)).toNat : ℚ) / (A004736 (n + 1) : ℚ)⌋

end

end A060155.P3269877516863227889

namespace A060155

/-- `floor(A051128(A038722(n+1))/A004736(n+1))` -/
def P3269877516863227889.Spec : Prop :=
  ∀ n, P3269877516863227889.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P17764127265600013769

`floor(A134574(n+1)/(row(n)+1-col(n))²)`
-/

namespace A060155.P17764127265600013769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A134574 (n + 1) : ℚ) / (((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 : ℚ)⌋

end

end A060155.P17764127265600013769

namespace A060155

/-- `floor(A134574(n+1)/(row(n)+1-col(n))²)` -/
def P17764127265600013769.Spec : Prop :=
  ∀ n, P17764127265600013769.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P605377281468867296

`floor(A134574(n+1)/A055461(n+1))`
-/

namespace A060155.P605377281468867296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A134574 (n + 1) : ℚ) / (A055461 (n + 1) : ℚ)⌋

end

end A060155.P605377281468867296

namespace A060155

/-- `floor(A134574(n+1)/A055461(n+1))` -/
def P605377281468867296.Spec : Prop :=
  ∀ n, P605377281468867296.a n = A060155 (n + 1)

end A060155

/-! ## A060155.P183102750814993032

`floor(A051129(n+1)/A000005(A130321(n)))`
-/

namespace A060155.P183102750814993032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / (A000005 (A130321 n).toNat : ℚ)⌋

end

end A060155.P183102750814993032

namespace A060155

/-- `floor(A051129(n+1)/A000005(A130321(n)))` -/
def P183102750814993032.Spec : Prop :=
  ∀ n, P183102750814993032.a n = A060155 (n + 1)

end A060155

/-!
# A060156: a(n) = floor(10^n/n).

The programs for A060156, the canonical program `A060156.P2288423130290102805` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060156 has offset 1).

The definition of A060156 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(10^(n+1)/(n+1))` (program `A060156.P2288423130290102805`, by `A060156.P2288423130290102805.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060156.P2288423130290102805

`floor(10^(n+1)/(n+1))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060156

/-- `floor(10^(n+1)/(n+1))` -/
def P2288423130290102805.Spec : Prop :=
  ∀ n, P2288423130290102805.a n = A060156 (n + 1)

theorem P2288423130290102805.correct : P2288423130290102805.Spec := by
  intro n
  simp only [A060156, Nat.add_sub_cancel]

end A060156

/-! ## A060156.P18340297289795396489

`(A011557(n+1)-A056969(n+1))/(n+1)`
-/

namespace A060156.P18340297289795396489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011557 (n + 1) - A056969 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A060156.P18340297289795396489

namespace A060156

/-- `(A011557(n+1)-A056969(n+1))/(n+1)` -/
def P18340297289795396489.Spec : Prop :=
  ∀ n, P18340297289795396489.a n = (A060156 (n + 1) : ℚ)

end A060156

/-! ## A060156.P5066442668568966428

`A066558(n+1)+A000007(A051626(n+1))`
-/

namespace A060156.P5066442668568966428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066558 (n + 1) + A000007 (A051626 (n + 1)).toNat

end

end A060156.P5066442668568966428

namespace A060156

/-- `A066558(n+1)+A000007(A051626(n+1))` -/
def P5066442668568966428.Spec : Prop :=
  ∀ n, P5066442668568966428.a n = A060156 (n + 1)

end A060156

/-! ## A060156.P15603360899996167714

`A066558(n+1)+A000007(A056968(n+1))`
-/

namespace A060156.P15603360899996167714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066558 (n + 1) + A000007 (A056968 (n + 1)).toNat

end

end A060156.P15603360899996167714

namespace A060156

/-- `A066558(n+1)+A000007(A056968(n+1))` -/
def P15603360899996167714.Spec : Prop :=
  ∀ n, P15603360899996167714.a n = A060156 (n + 1)

end A060156

/-! ## A060156.P1464831183641857678

`A066558(n+1)+A000007(A056969(n+1))`
-/

namespace A060156.P1464831183641857678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066558 (n + 1) + A000007 (A056969 (n + 1)).toNat

end

end A060156.P1464831183641857678

namespace A060156

/-- `A066558(n+1)+A000007(A056969(n+1))` -/
def P1464831183641857678.Spec : Prop :=
  ∀ n, P1464831183641857678.a n = A060156 (n + 1)

end A060156

/-! ## A060156.P4783073946875701674

`A066558(n+1)+A000007(A066209(n+1))`
-/

namespace A060156.P4783073946875701674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066558 (n + 1) + A000007 (A066209 (n + 1)).toNat

end

end A060156.P4783073946875701674

namespace A060156

/-- `A066558(n+1)+A000007(A066209(n+1))` -/
def P4783073946875701674.Spec : Prop :=
  ∀ n, P4783073946875701674.a n = A060156 (n + 1)

end A060156

/-!
# A060157: Number of permutations of [n] with 3 sequences.

The programs for A060157, the canonical program `A060157.P2428560289992513496` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060157 has offset 3).

The definition of A060157 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060157.P2428560289992513496

`ogf((10x-12x^2)/(1-7x+17x^2-17x^3+6x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060157

/-- `ogf((10x-12x^2)/(1-7x+17x^2-17x^3+6x^4))` -/
def P2428560289992513496.Spec : Prop :=
  ∀ n, P2428560289992513496.a n = A060157 (n + 3)

theorem P2428560289992513496.correct : P2428560289992513496.Spec := by
  intro n
  simp only [A060157, Nat.add_sub_cancel]

end A060157

/-! ## A060157.P8212795025774412622

`(3^(n+3)+11)/2-2^(n+4)-(n+3)`
-/

namespace A060157.P8212795025774412622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 3) + 11 : ℚ) / 2 - (2 ^ (n + 4) : ℚ) - (n + 3 : ℚ)

end

end A060157.P8212795025774412622

namespace A060157

/-- `(3^(n+3)+11)/2-2^(n+4)-(n+3)` -/
def P8212795025774412622.Spec : Prop :=
  ∀ n, P8212795025774412622.a n = (A060157 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8212795025774412622.correct : P8212795025774412622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P8212795025774412622.a, A060157.P2428560289992513496.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060157

/-! ## A060157.P2616927356093410477

`∑[A368956(2+n)]`
-/

namespace A060157.P2616927356093410477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368956 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P2616927356093410477

namespace A060157

/-- `∑[A368956(2+n)]` -/
def P2616927356093410477.Spec : Prop :=
  ∀ n, P2616927356093410477.a n = A060157 (n + 3)

end A060157

/-! ## A060157.P3152578421519147225

`∑[A003063(n+3)-1]`
-/

namespace A060157.P3152578421519147225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003063 (n + 3) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P3152578421519147225

namespace A060157

/-- `∑[A003063(n+3)-1]` -/
def P3152578421519147225.Spec : Prop :=
  ∀ n, P3152578421519147225.a n = A060157 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P3152578421519147225.correct : P3152578421519147225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P3152578421519147225.f1, A060157.P3152578421519147225.a, A060157.P2428560289992513496.a, A003063, A003063.P3137776878251869551.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060157

/-! ## A060157.P3861712834244046189

`∑[A028243(n+3)-2]`
-/

namespace A060157.P3861712834244046189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028243 (n + 3) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P3861712834244046189

namespace A060157

/-- `∑[A028243(n+3)-2]` -/
def P3861712834244046189.Spec : Prop :=
  ∀ n, P3861712834244046189.a n = A060157 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P3861712834244046189.correct : P3861712834244046189.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P3861712834244046189.f1, A060157.P3861712834244046189.a, A060157.P2428560289992513496.a, A028243, A028243.P7259272612448304247.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060157

/-! ## A060157.P12400968402021003448

`∑[A101052(n+2)-3]`
-/

namespace A060157.P12400968402021003448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101052 (n + 2) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P12400968402021003448

namespace A060157

/-- `∑[A101052(n+2)-3]` -/
def P12400968402021003448.Spec : Prop :=
  ∀ n, P12400968402021003448.a n = A060157 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P12400968402021003448.correct : P12400968402021003448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P12400968402021003448.f1, A060157.P12400968402021003448.a, A060157.P2428560289992513496.a, A101052, A101052.P18135241430881834357.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060157

/-! ## A060157.P4469077243135408393

`2*(A249999(n)-(n+1))`
-/

namespace A060157.P4469077243135408393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A249999 n - (n + 1 : ℤ))

end

end A060157.P4469077243135408393

namespace A060157

/-- `2*(A249999(n)-(n+1))` -/
def P4469077243135408393.Spec : Prop :=
  ∀ n, P4469077243135408393.a n = A060157 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P4469077243135408393.correct : P4469077243135408393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P4469077243135408393.a, A060157.P2428560289992513496.a, A249999, A249999.P5198565778967326953.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060157

/-! ## A060157.P4500345630984038165

`∑[∑[A056182(n+1)]-2]`
-/

namespace A060157.P4500345630984038165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056182 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P4500345630984038165

namespace A060157

/-- `∑[∑[A056182(n+1)]-2]` -/
def P4500345630984038165.Spec : Prop :=
  ∀ n, P4500345630984038165.a n = A060157 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4500345630984038165.correct : P4500345630984038165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060157] [A060157.P4500345630984038165.f2, A060157.P4500345630984038165.f1, A060157.P4500345630984038165.a, A060157.P2428560289992513496.a] [A056182, A056182.P12278696812602532658.a]

end A060157

/-! ## A060157.P11959339218212554462

`∑[∑[A002783(n+1)-1]-2]`
-/

namespace A060157.P11959339218212554462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002783 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P11959339218212554462

namespace A060157

/-- `∑[∑[A002783(n+1)-1]-2]` -/
def P11959339218212554462.Spec : Prop :=
  ∀ n, P11959339218212554462.a n = A060157 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11959339218212554462.correct : P11959339218212554462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060157] [A060157.P11959339218212554462.f2, A060157.P11959339218212554462.f1, A060157.P11959339218212554462.a, A060157.P2428560289992513496.a] [A002783, A002783.P13135652513880479999.a]

end A060157

/-! ## A060157.P17687867372855237019

`∑[2*(∑[A001047(n+1)]-1)]`
-/

namespace A060157.P17687867372855237019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P17687867372855237019

namespace A060157

/-- `∑[2*(∑[A001047(n+1)]-1)]` -/
def P17687867372855237019.Spec : Prop :=
  ∀ n, P17687867372855237019.a n = A060157 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17687867372855237019.correct : P17687867372855237019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060157] [A060157.P17687867372855237019.f2, A060157.P17687867372855237019.f1, A060157.P17687867372855237019.a, A060157.P2428560289992513496.a] [A001047, A001047.P13659031121335709313.a]

end A060157

/-! ## A060157.P8957472043848200677

`∑[A034472(n+1)+a(n-1)+a(n-1)]` with `a(0)=0`
-/

namespace A060157.P8957472043848200677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A034472 (n + 1) + (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P8957472043848200677

namespace A060157

/-- `∑[A034472(n+1)+a(n-1)+a(n-1)]` -/
def P8957472043848200677.Spec : Prop :=
  ∀ n, P8957472043848200677.a n = A060157 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8957472043848200677.correct : P8957472043848200677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060157] [A060157.P8957472043848200677.f1, A060157.P8957472043848200677.a, A060157.P2428560289992513496.a] [A034472, A034472.P6935477064191477456.a]

end A060157

/-! ## A060157.P4316110488287429260

`∑[A255459(n)+A168611(n+1)]`
-/

namespace A060157.P4316110488287429260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255459 n + A168611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P4316110488287429260

namespace A060157

/-- `∑[A255459(n)+A168611(n+1)]` -/
def P4316110488287429260.Spec : Prop :=
  ∀ n, P4316110488287429260.a n = A060157 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P4316110488287429260.correct : P4316110488287429260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060157, Nat.add_sub_cancel, A060157.P4316110488287429260.f1, A060157.P4316110488287429260.a, A060157.P2428560289992513496.a, A168611, A168611.P3246960888346736715.a, A255459, A255459.P9954296886225926394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, -12] [1, -7, 17, -17, 6] [1] [1, -7, 17, -17, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060157

/-! ## A060157.P15198557053426453939

`∑[A001047(n+2)-A020737(n)]`
-/

namespace A060157.P15198557053426453939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 2) - A020737 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060157.P15198557053426453939

namespace A060157

/-- `∑[A001047(n+2)-A020737(n)]` -/
def P15198557053426453939.Spec : Prop :=
  ∀ n, P15198557053426453939.a n = A060157 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15198557053426453939.correct : P15198557053426453939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060157] [A060157.P15198557053426453939.f1, A060157.P15198557053426453939.a, A060157.P2428560289992513496.a] [A001047, A001047.P13659031121335709313.a, A020737, A020737.P8756672290686718691.a]

end A060157

/-!
# A060158: Number of permutations of [n] with 4 sequences.

The programs for A060158, the canonical program `A060158.P6306968329669770694` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060158 has offset 0).

The definition of A060158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060158.P6306968329669770694

`ogf((32x^5-116x^6+96x^7)/(1-13x+67x^2-175x^3+244x^4-172x^5+48x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060158

/-- `ogf((32x^5-116x^6+96x^7)/(1-13x+67x^2-175x^3+244x^4-172x^5+48x^6))` -/
def P6306968329669770694.Spec : Prop :=
  ∀ n, P6306968329669770694.a n = A060158 n

theorem P6306968329669770694.correct : P6306968329669770694.Spec := by
  intro n
  simp only [A060158]

end A060158

/-! ## A060158.P12738186109810147722

`A361521(A394281(n))`
-/

namespace A060158.P12738186109810147722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361521 (A394281 n).toNat

end

end A060158.P12738186109810147722

namespace A060158

/-- `A361521(A394281(n))` -/
def P12738186109810147722.Spec : Prop :=
  ∀ n, P12738186109810147722.a n = A060158 n

end A060158

/-! ## A060158.P12157700500573383724

`A098728(A300823(n!))`
-/

namespace A060158.P12157700500573383724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098728 (A300823 (Nat.factorial n)).toNat

end

end A060158.P12157700500573383724

namespace A060158

/-- `A098728(A300823(n!))` -/
def P12157700500573383724.Spec : Prop :=
  ∀ n, P12157700500573383724.a n = A060158 n

end A060158

/-!
# A060160: a(n) = 2^n - 1 + Fibonacci(n-1)*2^(n+1).

The programs for A060160, the canonical program `A060160.P2720507041632920306` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060160 has offset 1).

The definition of A060160 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)-1+A000045(n)*2^(n+2)` (program `A060160.P2720507041632920306`, by `A060160.P2720507041632920306.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060160.P9636383409099812637

`ogf((1+6x-28x^2+16x^3)/(1-5x+4x^2+8x^3-8x^4))`
-/

namespace A060160.P9636383409099812637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -28, 16] [1, -5, 4, 8, -8] n

end

end A060160.P9636383409099812637

namespace A060160

/-- `ogf((1+6x-28x^2+16x^3)/(1-5x+4x^2+8x^3-8x^4))` -/
def P9636383409099812637.Spec : Prop :=
  ∀ n, P9636383409099812637.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9636383409099812637.correct : P9636383409099812637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P9636383409099812637.a, A060160.P2720507041632920306.a] [A000045, A000045.P11838749114346432762.a]

end A060160

/-! ## A060160.P2260384335396989134

`5*a(n-1)-4*a(n-2)-8*a(n-3)+8*a(n-4)` with `a(0)=1, a(1)=11, a(2)=23, a(3)=79`
-/

namespace A060160.P2260384335396989134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11, 23, 79] fun n a =>
  5 * a (n - 1) - 4 * a (n - 2) - 8 * a (n - 3) + 8 * a (n - 4)

end

end A060160.P2260384335396989134

namespace A060160

/-- `5*a(n-1)-4*a(n-2)-8*a(n-3)+8*a(n-4)` -/
def P2260384335396989134.Spec : Prop :=
  ∀ n, P2260384335396989134.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2260384335396989134.correct : P2260384335396989134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P2260384335396989134.a, A060160.P2720507041632920306.a] [A000045, A000045.P11838749114346432762.a]

end A060160

/-! ## A060160.P2720507041632920306

`2^(n+1)-1+A000045(n)*2^(n+2)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060160

/-- `2^(n+1)-1+A000045(n)*2^(n+2)` -/
def P2720507041632920306.Spec : Prop :=
  ∀ n, P2720507041632920306.a n = A060160 (n + 1)

theorem P2720507041632920306.correct : P2720507041632920306.Spec := by
  intro n
  simp only [A060160, Nat.add_sub_cancel]

end A060160

/-! ## A060160.P17650035529413043840

`A001588(n)*2^(n+1)-1`
-/

namespace A060160.P17650035529413043840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n * (2 ^ (n + 1) : ℤ) - 1

end

end A060160.P17650035529413043840

namespace A060160

/-- `A001588(n)*2^(n+1)-1` -/
def P17650035529413043840.Spec : Prop :=
  ∀ n, P17650035529413043840.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17650035529413043840.correct : P17650035529413043840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P17650035529413043840.a, A060160.P2720507041632920306.a] [A000045, A000045.P11838749114346432762.a, A001588, A001588.P17789746109592414280.a]

end A060160

/-! ## A060160.P6152456963741001862

`A000079(n+1)*A001588(n)-1`
-/

namespace A060160.P6152456963741001862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A001588 n - 1

end

end A060160.P6152456963741001862

namespace A060160

/-- `A000079(n+1)*A001588(n)-1` -/
def P6152456963741001862.Spec : Prop :=
  ∀ n, P6152456963741001862.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6152456963741001862.correct : P6152456963741001862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P6152456963741001862.a, A060160.P2720507041632920306.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A001588, A001588.P17789746109592414280.a]

end A060160

/-! ## A060160.P10768157102274889400

`(A022087(n)+2)*A000079(n)-1`
-/

namespace A060160.P10768157102274889400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022087 n + 2) * A000079 n - 1

end

end A060160.P10768157102274889400

namespace A060160

/-- `(A022087(n)+2)*A000079(n)-1` -/
def P10768157102274889400.Spec : Prop :=
  ∀ n, P10768157102274889400.a n = A060160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10768157102274889400.correct : P10768157102274889400.Spec := by
  intro n
  simp only [A060160, Nat.add_sub_cancel, A060160.P10768157102274889400.a, A060160.P2720507041632920306.a, A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A022087, A022087.P15759272974687768527.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060160

/-! ## A060160.P7762905222390737045

`A000225(n+1)+record[A106624(n)]*A022087(n)`
-/

namespace A060160.P7762905222390737045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106624 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A022087 n

end

end A060160.P7762905222390737045

namespace A060160

/-- `A000225(n+1)+record[A106624(n)]*A022087(n)` -/
def P7762905222390737045.Spec : Prop :=
  ∀ n, P7762905222390737045.a n = A060160 (n + 1)

end A060160

/-! ## A060160.P7494816452133811353

`A126646(n)+(A126646(n+1)+1)*A000045(n)`
-/

namespace A060160.P7494816452133811353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + (A126646 (n + 1) + 1) * A000045 n

end

end A060160.P7494816452133811353

namespace A060160

/-- `A126646(n)+(A126646(n+1)+1)*A000045(n)` -/
def P7494816452133811353.Spec : Prop :=
  ∀ n, P7494816452133811353.a n = A060160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7494816452133811353.correct : P7494816452133811353.Spec := by
  intro n
  simp only [A060160, Nat.add_sub_cancel, A060160.P7494816452133811353.a, A060160.P2720507041632920306.a, A000045, A000045.P11838749114346432762.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060160

/-! ## A060160.P17314431580812540135

`(A000032(n+1)-A000071(n+1))*A000079(n+1)-1`
-/

namespace A060160.P17314431580812540135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A000071 (n + 1)) * A000079 (n + 1) - 1

end

end A060160.P17314431580812540135

namespace A060160

/-- `(A000032(n+1)-A000071(n+1))*A000079(n+1)-1` -/
def P17314431580812540135.Spec : Prop :=
  ∀ n, P17314431580812540135.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17314431580812540135.correct : P17314431580812540135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P17314431580812540135.a, A060160.P2720507041632920306.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000079, A000079.P10855139691139572931.a]

end A060160

/-! ## A060160.P13938105644376698091

`(A000204(n+1)-A000071(n+1))*A000079(n+1)-1`
-/

namespace A060160.P13938105644376698091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000204 (n + 1) - A000071 (n + 1)) * A000079 (n + 1) - 1

end

end A060160.P13938105644376698091

namespace A060160

/-- `(A000204(n+1)-A000071(n+1))*A000079(n+1)-1` -/
def P13938105644376698091.Spec : Prop :=
  ∀ n, P13938105644376698091.a n = A060160 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13938105644376698091.correct : P13938105644376698091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060160] [A060160.P13938105644376698091.a, A060160.P2720507041632920306.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000079, A000079.P10855139691139572931.a, A000204, A000204.P16665566879852712575.a]

end A060160

/-!
# A060161: a(n) = 2^n - 1 + 2*Fibonacci(n-1).

The programs for A060161, the canonical program `A060161.P12463511696069397570` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060161 has offset 1).

The definition of A060161 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)-1+2*A000045(n)` (program `A060161.P12463511696069397570`, by `A060161.P12463511696069397570.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060161.P17480528310756257522

`ogf((1+x-7x^2+4x^3)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A060161.P17480528310756257522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -7, 4] [1, -4, 4, 1, -2] n

end

end A060161.P17480528310756257522

namespace A060161

/-- `ogf((1+x-7x^2+4x^3)/(1-4x+4x^2+x^3-2x^4))` -/
def P17480528310756257522.Spec : Prop :=
  ∀ n, P17480528310756257522.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17480528310756257522.correct : P17480528310756257522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P17480528310756257522.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a]

end A060161

/-! ## A060161.P12463511696069397570

`2^(n+1)-1+2*A000045(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060161

/-- `2^(n+1)-1+2*A000045(n)` -/
def P12463511696069397570.Spec : Prop :=
  ∀ n, P12463511696069397570.a n = A060161 (n + 1)

theorem P12463511696069397570.correct : P12463511696069397570.Spec := by
  intro n
  simp only [A060161, Nat.add_sub_cancel]

end A060161

/-! ## A060161.P18230902311552276948

`4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=5, a(2)=9, a(3)=19`
-/

namespace A060161.P18230902311552276948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 9, 19] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) - a (n - 3) + 2 * a (n - 4)

end

end A060161.P18230902311552276948

namespace A060161

/-- `4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` -/
def P18230902311552276948.Spec : Prop :=
  ∀ n, P18230902311552276948.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18230902311552276948.correct : P18230902311552276948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P18230902311552276948.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a]

end A060161

/-! ## A060161.P7937375929323864731

`2*A117591(n)-1`
-/

namespace A060161.P7937375929323864731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117591 n - 1

end

end A060161.P7937375929323864731

namespace A060161

/-- `2*A117591(n)-1` -/
def P7937375929323864731.Spec : Prop :=
  ∀ n, P7937375929323864731.a n = A060161 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7937375929323864731.correct : P7937375929323864731.Spec := by
  intro n
  simp only [A060161, Nat.add_sub_cancel, A060161.P7937375929323864731.a, A060161.P12463511696069397570.a, A000045, A000045.P11838749114346432762.a, A117591, A117591.P16275801565193355413.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060161

/-! ## A060161.P1653850515259393661

`2*(2^n+A000045(n))-1`
-/

namespace A060161.P1653850515259393661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((2 ^ n : ℤ) + A000045 n) - 1

end

end A060161.P1653850515259393661

namespace A060161

/-- `2*(2^n+A000045(n))-1` -/
def P1653850515259393661.Spec : Prop :=
  ∀ n, P1653850515259393661.a n = A060161 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1653850515259393661.correct : P1653850515259393661.Spec := by
  intro n
  simp only [A060161, Nat.add_sub_cancel, A060161.P1653850515259393661.a, A060161.P12463511696069397570.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060161

/-! ## A060161.P888173443111955922

`A001588(n)+A000918(n+1)`
-/

namespace A060161.P888173443111955922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + A000918 (n + 1)

end

end A060161.P888173443111955922

namespace A060161

/-- `A001588(n)+A000918(n+1)` -/
def P888173443111955922.Spec : Prop :=
  ∀ n, P888173443111955922.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P888173443111955922.correct : P888173443111955922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P888173443111955922.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000918, A000918.P14329454465793069288.a, A001588, A001588.P17789746109592414280.a]

end A060161

/-! ## A060161.P10109398936451114709

`A167821(n+1)+A022319(n)`
-/

namespace A060161.P10109398936451114709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 1) + A022319 n

end

end A060161.P10109398936451114709

namespace A060161

/-- `A167821(n+1)+A022319(n)` -/
def P10109398936451114709.Spec : Prop :=
  ∀ n, P10109398936451114709.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10109398936451114709.correct : P10109398936451114709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P10109398936451114709.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A022319, A022319.P18148402883930728064.a, A167821, A167821.P7964156617973824438.a, A008466, A008466.P13225017953189168160.a]

end A060161

/-! ## A060161.P2587476974870944199

`A101351(n+1)-A152163(n)`
-/

namespace A060161.P2587476974870944199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101351 (n + 1) - A152163 n

end

end A060161.P2587476974870944199

namespace A060161

/-- `A101351(n+1)-A152163(n)` -/
def P2587476974870944199.Spec : Prop :=
  ∀ n, P2587476974870944199.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2587476974870944199.correct : P2587476974870944199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P2587476974870944199.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A101351, A101351.P5049263771825807542.a, A152163, A152163.P15912959983015136417.a]

end A060161

/-! ## A060161.P9459746071046193481

`A001588(n)+2*A000225(n)`
-/

namespace A060161.P9459746071046193481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + 2 * A000225 n

end

end A060161.P9459746071046193481

namespace A060161

/-- `A001588(n)+2*A000225(n)` -/
def P9459746071046193481.Spec : Prop :=
  ∀ n, P9459746071046193481.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9459746071046193481.correct : P9459746071046193481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P9459746071046193481.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a, A001588, A001588.P17789746109592414280.a]

end A060161

/-! ## A060161.P17289596574747915058

`A006355(n+1)+∑[A000079(n)]`
-/

namespace A060161.P17289596574747915058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060161.P17289596574747915058

namespace A060161

/-- `A006355(n+1)+∑[A000079(n)]` -/
def P17289596574747915058.Spec : Prop :=
  ∀ n, P17289596574747915058.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17289596574747915058.correct : P17289596574747915058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P17289596574747915058.f1, A060161.P17289596574747915058.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A006355, A006355.P1385237304681338080.a]

end A060161

/-! ## A060161.P3199994099686386676

`A006355(n+1)+A000225(n+1)`
-/

namespace A060161.P3199994099686386676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) + A000225 (n + 1)

end

end A060161.P3199994099686386676

namespace A060161

/-- `A006355(n+1)+A000225(n+1)` -/
def P3199994099686386676.Spec : Prop :=
  ∀ n, P3199994099686386676.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3199994099686386676.correct : P3199994099686386676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P3199994099686386676.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a, A006355, A006355.P1385237304681338080.a]

end A060161

/-! ## A060161.P8221739690526506938

`A228078(n+1)+A000032(n+1)`
-/

namespace A060161.P8221739690526506938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228078 (n + 1) + A000032 (n + 1)

end

end A060161.P8221739690526506938

namespace A060161

/-- `A228078(n+1)+A000032(n+1)` -/
def P8221739690526506938.Spec : Prop :=
  ∀ n, P8221739690526506938.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8221739690526506938.correct : P8221739690526506938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P8221739690526506938.a, A060161.P12463511696069397570.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A228078, A228078.P6171950031239297971.a]

end A060161

/-! ## A060161.P16949151958229671808

`A088859(n+1)-A001611(n+1)`
-/

namespace A060161.P16949151958229671808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088859 (n + 1) - A001611 (n + 1)

end

end A060161.P16949151958229671808

namespace A060161

/-- `A088859(n+1)-A001611(n+1)` -/
def P16949151958229671808.Spec : Prop :=
  ∀ n, P16949151958229671808.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16949151958229671808.correct : P16949151958229671808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P16949151958229671808.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A088859, A088859.P599114576272960011.a]

end A060161

/-! ## A060161.P14323034977563547387

`A006355(n+1)+∑[∑[A011782(n)]]`
-/

namespace A060161.P14323034977563547387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060161.P14323034977563547387

namespace A060161

/-- `A006355(n+1)+∑[∑[A011782(n)]]` -/
def P14323034977563547387.Spec : Prop :=
  ∀ n, P14323034977563547387.a n = A060161 (n + 1)

end A060161

/-! ## A060161.P12381753036494054596

`2*(A000045(n)+∑[A131577(n)])+1`
-/

namespace A060161.P12381753036494054596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 n + ∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A060161.P12381753036494054596

namespace A060161

/-- `2*(A000045(n)+∑[A131577(n)])+1` -/
def P12381753036494054596.Spec : Prop :=
  ∀ n, P12381753036494054596.a n = A060161 (n + 1)

end A060161

/-! ## A060161.P10678762253809394288

`A000079(n+1)+A006355(n+1)-1`
-/

namespace A060161.P10678762253809394288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (A006355 (n + 1) - 1)

end

end A060161.P10678762253809394288

namespace A060161

/-- `A000079(n+1)+A006355(n+1)-1` -/
def P10678762253809394288.Spec : Prop :=
  ∀ n, P10678762253809394288.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10678762253809394288.correct : P10678762253809394288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P10678762253809394288.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A006355, A006355.P1385237304681338080.a]

end A060161

/-! ## A060161.P3371073581336006416

`A000032(n+1)+A099036(n+1)-1`
-/

namespace A060161.P3371073581336006416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + (A099036 (n + 1) - 1)

end

end A060161.P3371073581336006416

namespace A060161

/-- `A000032(n+1)+A099036(n+1)-1` -/
def P3371073581336006416.Spec : Prop :=
  ∀ n, P3371073581336006416.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3371073581336006416.correct : P3371073581336006416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P3371073581336006416.a, A060161.P12463511696069397570.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A099036, A099036.P3170140726151309437.a]

end A060161

/-! ## A060161.P8385334412649599554

`A000079(n+1)+A118658(n+1)-1`
-/

namespace A060161.P8385334412649599554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (A118658 (n + 1) - 1)

end

end A060161.P8385334412649599554

namespace A060161

/-- `A000079(n+1)+A118658(n+1)-1` -/
def P8385334412649599554.Spec : Prop :=
  ∀ n, P8385334412649599554.a n = A060161 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8385334412649599554.correct : P8385334412649599554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060161] [A060161.P8385334412649599554.a, A060161.P12463511696069397570.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A118658, A118658.P8652943087803871292.a]

end A060161

/-! ## A060161.P17557092411071796484

`2*(A000045(n)+A000079(n)-1)+1`
-/

namespace A060161.P17557092411071796484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 n + (A000079 n - 1)) + 1

end

end A060161.P17557092411071796484

namespace A060161

/-- `2*(A000045(n)+A000079(n)-1)+1` -/
def P17557092411071796484.Spec : Prop :=
  ∀ n, P17557092411071796484.a n = A060161 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17557092411071796484.correct : P17557092411071796484.Spec := by
  intro n
  simp only [A060161, Nat.add_sub_cancel, A060161.P17557092411071796484.a, A060161.P12463511696069397570.a, A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060161

/-! ## A060161.P14154877457509183300

`2*(A000045(n)+∑[A011782(n)]+1)-3`
-/

namespace A060161.P14154877457509183300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 n + ∑ j ∈ Finset.range (n + 1), f1 j + 1) - 3

end

end A060161.P14154877457509183300

namespace A060161

/-- `2*(A000045(n)+∑[A011782(n)]+1)-3` -/
def P14154877457509183300.Spec : Prop :=
  ∀ n, P14154877457509183300.a n = A060161 (n + 1)

end A060161

/-!
# A060162: Triangle T(n,m) with T(n,m)=T(n-1,|m-1|)+T(n-1,m)+T(n-1,m+1)-2T(n-2,m) and T(0,0)=1.

The programs for A060162, there is no canonical definition to state claims against.
-/

/-! ## A060162.P11338895249034937782

`A059780(A061885(n))`
-/

namespace A060162.P11338895249034937782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059780 (A061885 n).toNat

end

end A060162.P11338895249034937782

/-! ## A060162.P9391588602558502690

`A353655(A181612(n))`
-/

namespace A060162.P9391588602558502690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353655 (A181612 n).toNat

end

end A060162.P9391588602558502690

/-!
# A060163: a(n) = (n^3 + 5*n + 18)/6.

The programs for A060163, there is no canonical definition to state claims against.
-/

/-! ## A060163.P12977717974322106403

`((n-2)^3+5*(n-2)+18)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060163.P12977717974322106403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 2) ^ 3 + 5 * ((n : ℤ) - 2) + 18 : ℚ) / 6

end

end A060163.P12977717974322106403

/-! ## A060163.P3942131599854899203

`a(n-1)+A000124(n-3)` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A060163.P3942131599854899203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  a (n - 1) + A000124 (n - 3)

end

end A060163.P3942131599854899203

/-! ## A060163.P8733448648974405825

`∑[a(n-1)-3+n]` with `a(0)=0, a(1)=2`
-/

namespace A060163.P8733448648974405825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) - 3 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060163.P8733448648974405825

/-! ## A060163.P16712914391923882793

`∑[a(n-1)-(3-n)]` with `a(0)=0, a(1)=2`
-/

namespace A060163.P16712914391923882793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) - (3 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060163.P16712914391923882793

/-! ## A060163.P15993185858381986245

`∑[C(n, 2)+1]-(1-n)²`
-/

namespace A060163.P15993185858381986245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (1 - (n : ℤ)) ^ 2

end

end A060163.P15993185858381986245

/-! ## A060163.P8545940423927347357

`abs(n*(n-3)-C(n+1, 3))`
-/

namespace A060163.P8545940423927347357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * ((n : ℤ) - 3) - (Nat.choose (n + 1) 3 : ℤ)|

end

end A060163.P8545940423927347357

/-! ## A060163.P10686575559419227758

`∑[(n²+5)%(∑[n+1]+n)]`
-/

namespace A060163.P10686575559419227758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 5) % (∑ j ∈ Finset.range (n + 1), f2 j + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060163.P10686575559419227758

/-! ## A060163.P14849984656321124410

`a(n-2)+(n-3)²+2` with `a(0)=0, a(1)=2`
-/

namespace A060163.P14849984656321124410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + ((n : ℤ) - 3) ^ 2 + 2

end

end A060163.P14849984656321124410

/-! ## A060163.P6916722677226606224

`2*a(n-1)+n-(a(n-2)+3)` with `a(0)=0, a(1)=2`
-/

namespace A060163.P6916722677226606224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  2 * a (n - 1) + (n : ℤ) - (a (n - 2) + 3)

end

end A060163.P6916722677226606224

/-! ## A060163.P11900647852951696547

`a(n-1)+(a(n-1)+n)%(a(n-2)+3)` with `a(0)=0, a(1)=2`
-/

namespace A060163.P11900647852951696547
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 1) + (a (n - 1) + n) % (a (n - 2) + 3)

end

end A060163.P11900647852951696547

/-! ## A060163.P13502893214712709572

`C(n+2, 3)-1+C(n+2, 2)-n*(2*n-1)`
-/

namespace A060163.P13502893214712709572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℤ) - 1 + (Nat.choose (n + 2) 2 : ℤ) - (n : ℤ) * ((2 * n : ℤ) - 1)

end

end A060163.P13502893214712709572

/-! ## A060163.P16335381827662971588

`A050407(n)+n`
-/

namespace A060163.P16335381827662971588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050407 n + (n : ℤ)

end

end A060163.P16335381827662971588

/-! ## A060163.P14982904258312559342

`A006503(n)-A000566(n)`
-/

namespace A060163.P14982904258312559342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n - A000566 n

end

end A060163.P14982904258312559342

/-! ## A060163.P16201919706298185270

`A005586(n)-A005475(n)`
-/

namespace A060163.P16201919706298185270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005586 n - A005475 n

end

end A060163.P16201919706298185270

/-! ## A060163.P12208686113813037344

`A004006(n)-A067998(n)`
-/

namespace A060163.P12208686113813037344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 n - A067998 n

end

end A060163.P12208686113813037344

/-! ## A060163.P18424853648889750413

`A005286(n)-A116668(n)`
-/

namespace A060163.P18424853648889750413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n - A116668 n

end

end A060163.P18424853648889750413

/-! ## A060163.P4015384255073488924

`A143058(n)-A053755(n)`
-/

namespace A060163.P4015384255073488924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143058 n - A053755 n

end

end A060163.P4015384255073488924

/-! ## A060163.P4007078933088912521

`A027378(n)-A192136(n)`
-/

namespace A060163.P4007078933088912521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027378 n - A192136 n

end

end A060163.P4007078933088912521

/-! ## A060163.P11922450800095773676

`A101860(n)-A131878(n)`
-/

namespace A060163.P11922450800095773676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101860 n - A131878 n

end

end A060163.P11922450800095773676

/-! ## A060163.P4427926664015624763

`A092286(n)-A147875(n)`
-/

namespace A060163.P4427926664015624763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092286 n - A147875 n

end

end A060163.P4427926664015624763

/-!
# A060164: Number of orbits of length n under the map whose periodic points are counted by A000364.

The programs for A060164, there is no canonical definition to state claims against.
-/

/-! ## A060164.P1407449066941028242

`1/(n+1)*∑{d}[n+1, A008683(#)*A000364((n+1)/#)]`
-/

namespace A060164.P1407449066941028242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 d * A000364 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℤ) : ℚ)

end

end A060164.P1407449066941028242

/-!
# A060165: Number of orbits of length n under the map whose periodic points are counted by A000984.

The programs for A060165, the canonical program `A060165.P16686257317467792398` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060165 has offset 1).

The definition of A060165 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060165.P10850364706245075316

`2*A022553(n+1)`
-/

namespace A060165.P10850364706245075316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022553 (n + 1)

end

end A060165.P10850364706245075316

namespace A060165

/-- `2*A022553(n+1)` -/
def P10850364706245075316.Spec : Prop :=
  ∀ n, P10850364706245075316.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P13187157631440475170

`A007727(n+1)/(n+1)`
-/

namespace A060165.P13187157631440475170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007727 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A060165.P13187157631440475170

namespace A060165

/-- `A007727(n+1)/(n+1)` -/
def P13187157631440475170.Spec : Prop :=
  ∀ n, P13187157631440475170.a n = (A060165 (n + 1) : ℚ)

end A060165

/-! ## A060165.P16686257317467792398

`1/(n+1)*∑{d}[n+1, A008683(#)*A000984((n+1)/#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060165

/-- `1/(n+1)*∑{d}[n+1, A008683(#)*A000984((n+1)/#)]` -/
def P16686257317467792398.Spec : Prop :=
  ∀ n, P16686257317467792398.a n = (A060165 (n + 1) : ℚ)

end A060165

/-! ## A060165.P8222790502170920047

`(1+n)*A268619(n+1)`
-/

namespace A060165.P8222790502170920047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A268619 (n + 1)

end

end A060165.P8222790502170920047

namespace A060165

/-- `(1+n)*A268619(n+1)` -/
def P8222790502170920047.Spec : Prop :=
  ∀ n, P8222790502170920047.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P5748991160785002197

`(n+1)/6*A268592(n+1)*(n+1)`
-/

namespace A060165.P5748991160785002197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 6 * (A268592 (n + 1) : ℚ) * (n + 1 : ℚ)

end

end A060165.P5748991160785002197

namespace A060165

/-- `(n+1)/6*A268592(n+1)*(n+1)` -/
def P5748991160785002197.Spec : Prop :=
  ∀ n, P5748991160785002197.a n = (A060165 (n + 1) : ℚ)

end A060165

/-! ## A060165.P13632951246348795972

`A054358(n+1)+A000108(n+1)`
-/

namespace A060165.P13632951246348795972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054358 (n + 1) + A000108 (n + 1)

end

end A060165.P13632951246348795972

namespace A060165

/-- `A054358(n+1)+A000108(n+1)` -/
def P13632951246348795972.Spec : Prop :=
  ∀ n, P13632951246348795972.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P1946293964862655868

`A022553(A000027(n+1))+A022553(n+1)`
-/

namespace A060165.P1946293964862655868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (A000027 (n + 1)).toNat + A022553 (n + 1)

end

end A060165.P1946293964862655868

namespace A060165

/-- `A022553(A000027(n+1))+A022553(n+1)` -/
def P1946293964862655868.Spec : Prop :=
  ∀ n, P1946293964862655868.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P15631130202552110321

`A022553(n+1)+A022553(A028310(n+1))`
-/

namespace A060165.P15631130202552110321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (n + 1) + A022553 (A028310 (n + 1)).toNat

end

end A060165.P15631130202552110321

namespace A060165

/-- `A022553(n+1)+A022553(A028310(n+1))` -/
def P15631130202552110321.Spec : Prop :=
  ∀ n, P15631130202552110321.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P6788061633008773652

`A022553(n+1)+A022553(abs(A274922(n+1)))`
-/

namespace A060165.P6788061633008773652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (n + 1) + A022553 |A274922 (n + 1)|.toNat

end

end A060165.P6788061633008773652

namespace A060165

/-- `A022553(n+1)+A022553(abs(A274922(n+1)))` -/
def P6788061633008773652.Spec : Prop :=
  ∀ n, P6788061633008773652.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P11163925015190643676

`A022553(n+1)+A022553((n+1)%A045662(n))`
-/

namespace A060165.P11163925015190643676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (n + 1) + A022553 (Int.tmod (n + 1 : ℤ) (A045662 n)).toNat

end

end A060165.P11163925015190643676

namespace A060165

/-- `A022553(n+1)+A022553((n+1)%A045662(n))` -/
def P11163925015190643676.Spec : Prop :=
  ∀ n, P11163925015190643676.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P690869560138563684

`A003239(n+1)+A022553(n+1)-A386946(n+1)`
-/

namespace A060165.P690869560138563684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 1) + (A022553 (n + 1) - A386946 (n + 1))

end

end A060165.P690869560138563684

namespace A060165

/-- `A003239(n+1)+A022553(n+1)-A386946(n+1)` -/
def P690869560138563684.Spec : Prop :=
  ∀ n, P690869560138563684.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P6157313716912655353

`2/(n+1)*A045630(n+1)`
-/

namespace A060165.P6157313716912655353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A045630 (n + 1) : ℚ)

end

end A060165.P6157313716912655353

namespace A060165

/-- `2/(n+1)*A045630(n+1)` -/
def P6157313716912655353.Spec : Prop :=
  ∀ n, P6157313716912655353.a n = (A060165 (n + 1) : ℚ)

end A060165

/-! ## A060165.P6234702164346072656

`A022553(n+1)+A022553(n+1)%A007582(n+1)`
-/

namespace A060165.P6234702164346072656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (n + 1) + Int.tmod (A022553 (n + 1)) (A007582 (n + 1))

end

end A060165.P6234702164346072656

namespace A060165

/-- `A022553(n+1)+A022553(n+1)%A007582(n+1)` -/
def P6234702164346072656.Spec : Prop :=
  ∀ n, P6234702164346072656.a n = A060165 (n + 1)

end A060165

/-! ## A060165.P5118082321362279433

`2*A289978(∑[n+1]+1)`
-/

namespace A060165.P5118082321362279433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A289978 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060165.P5118082321362279433

namespace A060165

/-- `2*A289978(∑[n+1]+1)` -/
def P5118082321362279433.Spec : Prop :=
  ∀ n, P5118082321362279433.a n = A060165 (n + 1)

end A060165

/-!
# A060166: Number of orbits of length n under the map whose periodic points are counted by A001641.

The programs for A060166, there is no canonical definition to state claims against.
-/

/-! ## A060166.P10882293939744735998

`A003003(round(n^(n/5)))`
-/

namespace A060166.P10882293939744735998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003003 (SequenceMachineLib.roundAway ((n : ℝ) ^ ((n : ℚ) / 5 : ℝ))).toNat

end

end A060166.P10882293939744735998

/-! ## A060166.P6741200209953925253

`ceil(A359994(n+1)/sqrt(7))`
-/

namespace A060166.P6741200209953925253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A359994 (n + 1) : ℝ) / Real.sqrt (7 : ℝ)⌉

end

end A060166.P6741200209953925253

/-! ## A060166.P14595411754541888154

`A092982(A080528(n))`
-/

namespace A060166.P14595411754541888154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092982 (A080528 n).toNat

end

end A060166.P14595411754541888154

/-! ## A060166.P12983141818218265748

`A083375(A148034(n))`
-/

namespace A060166.P12983141818218265748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (A148034 n).toNat

end

end A060166.P12983141818218265748

/-! ## A060166.P12645923334700466080

`A259899(A122852(n))`
-/

namespace A060166.P12645923334700466080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A122852 n).toNat

end

end A060166.P12645923334700466080

/-!
# A060167: Number of orbits of length n under the map whose periodic points are counted by A001642.

The programs for A060167, there is no canonical definition to state claims against.
-/

/-! ## A060167.P2284935796640662145

`A006670(A148001(n))`
-/

namespace A060167.P2284935796640662145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006670 (A148001 n).toNat

end

end A060167.P2284935796640662145

/-! ## A060167.P16676128603982496698

`A061358(n)+A000196(A104430(n))`
-/

namespace A060167.P16676128603982496698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 n + A000196 (A104430 n).toNat

end

end A060167.P16676128603982496698

/-! ## A060167.P5199846108035051119

`A216604(n)+A001221(A360747(n))`
-/

namespace A060167.P5199846108035051119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216604 n + A001221 (A360747 n).toNat

end

end A060167.P5199846108035051119

/-! ## A060167.P2147621189804303592

`A321729(n)+A290342(A124419(n))`
-/

namespace A060167.P2147621189804303592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321729 n + A290342 (A124419 n).toNat

end

end A060167.P2147621189804303592

/-! ## A060167.P7185877612829920471

`A370457(A319642(n))+A290454(n)`
-/

namespace A060167.P7185877612829920471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370457 (A319642 n).toNat + A290454 n

end

end A060167.P7185877612829920471

/-!
# A060168: Number of orbits of length n under the map whose periodic points are counted by A001643.

The programs for A060168, there is no canonical definition to state claims against.
-/

/-! ## A060168.P8091452244785114152

`A125951(n+1)+A015157(A083951(n))`
-/

namespace A060168.P8091452244785114152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125951 (n + 1) + A015157 (A083951 n).toNat

end

end A060168.P8091452244785114152

/-! ## A060168.P2939944710152264621

`A247223(A183174(n+1))+A125951(n+1)`
-/

namespace A060168.P2939944710152264621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247223 (A183174 (n + 1)).toNat + A125951 (n + 1)

end

end A060168.P2939944710152264621

/-! ## A060168.P15740104414712891659

`A247223(A125951(n+4))+A125951(n+1)`
-/

namespace A060168.P15740104414712891659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247223 (A125951 (n + 4)).toNat + A125951 (n + 1)

end

end A060168.P15740104414712891659

/-! ## A060168.P5590119087211218296

`A335467(A324969(n+1))+A119620(n)`
-/

namespace A060168.P5590119087211218296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335467 (A324969 (n + 1)).toNat + A119620 n

end

end A060168.P5590119087211218296

/-! ## A060168.P894579058056629390

`A243283(A357638(3*n+4)+A319641(n))`
-/

namespace A060168.P894579058056629390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A357638 (3 * n + 4) + A319641 n).toNat

end

end A060168.P894579058056629390

/-!
# A060169: Number of orbits of length n under the automorphism of the 3-torus whose periodic points are counted by A001945.

The programs for A060169, there is no canonical definition to state claims against.
-/

/-! ## A060169.P14362483831766804008

`Δ[A134914(Δ[A164151(n)])]`
-/

namespace A060169.P14362483831766804008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164151 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134914 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060169.P14362483831766804008

/-! ## A060169.P5986981481837352943

`Δ[A048766(2*A049858(n))]`
-/

namespace A060169.P5986981481837352943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (2 * A049858 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060169.P5986981481837352943

/-! ## A060169.P11286054781026842189

`Δ[A048766(A005843(A049858(n)))]`
-/

namespace A060169.P11286054781026842189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A005843 (A049858 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060169.P11286054781026842189

/-! ## A060169.P16861713127268162362

`A000120(and(A000628(n), A294501(n)))`
-/

namespace A060169.P16861713127268162362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (A000628 n) (A294501 n)).toNat

end

end A060169.P16861713127268162362

/-! ## A060169.P15050024713206748363

`A029282(eq[A029214(n), A029216(n)])`
-/

namespace A060169.P15050024713206748363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029216 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029282 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A060169.P15050024713206748363

/-!
# A060170: Number of orbits of length n under the map whose periodic points are counted by A005809.

The programs for A060170, the canonical program `A060170.P10988959510469217123` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060170 has offset 1).

The definition of A060170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060170.P10988959510469217123

`1/(n+1)*∑{d}[n+1, A008683((n+1)/#)*A005809(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060170

/-- `1/(n+1)*∑{d}[n+1, A008683((n+1)/#)*A005809(#)]` -/
def P10988959510469217123.Spec : Prop :=
  ∀ n, P10988959510469217123.a n = (A060170 (n + 1) : ℚ)

end A060170

/-! ## A060170.P3924303951848821337

`3*A346577(1+n)`
-/

namespace A060170.P3924303951848821337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A346577 (1 + n)

end

end A060170.P3924303951848821337

namespace A060170

/-- `3*A346577(1+n)` -/
def P3924303951848821337.Spec : Prop :=
  ∀ n, P3924303951848821337.a n = A060170 (n + 1)

end A060170

/-! ## A060170.P14700672311302858293

`(1+n)*A268617(n+1)`
-/

namespace A060170.P14700672311302858293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A268617 (n + 1)

end

end A060170.P14700672311302858293

namespace A060170

/-- `(1+n)*A268617(n+1)` -/
def P14700672311302858293.Spec : Prop :=
  ∀ n, P14700672311302858293.a n = A060170 (n + 1)

end A060170

/-! ## A060170.P2050980081900787442

`(n+1)²/2*A268618(n+1)`
-/

namespace A060170.P2050980081900787442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / 2 * (A268618 (n + 1) : ℚ)

end

end A060170.P2050980081900787442

namespace A060170

/-- `(n+1)²/2*A268618(n+1)` -/
def P2050980081900787442.Spec : Prop :=
  ∀ n, P2050980081900787442.a n = (A060170 (n + 1) : ℚ)

end A060170

/-! ## A060170.P1375785657605406163

`(n+1)/2*A268618(n+1)*A000027(n+1)`
-/

namespace A060170.P1375785657605406163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A268618 (n + 1) : ℚ) * (A000027 (n + 1) : ℚ)

end

end A060170.P1375785657605406163

namespace A060170

/-- `(n+1)/2*A268618(n+1)*A000027(n+1)` -/
def P1375785657605406163.Spec : Prop :=
  ∀ n, P1375785657605406163.a n = (A060170 (n + 1) : ℚ)

end A060170

/-! ## A060170.P2615835381461588025

`A045630(n+1)*A268618(n+1)/A268619(n+1)`
-/

namespace A060170.P2615835381461588025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045630 (n + 1) * A268618 (n + 1) : ℚ) / (A268619 (n + 1) : ℚ)

end

end A060170.P2615835381461588025

namespace A060170

/-- `A045630(n+1)*A268618(n+1)/A268619(n+1)` -/
def P2615835381461588025.Spec : Prop :=
  ∀ n, P2615835381461588025.a n = (A060170 (n + 1) : ℚ)

end A060170

/-!
# A060171: Number of orbits of length n under a map whose periodic points seem to be counted by A006953.

The programs for A060171, there is no canonical definition to state claims against.
-/

/-! ## A060171.P13012063952278204696

`1/(n+1)*∑{d}[n+1, A008683(#)*A006953((n+1)/#)]`
-/

namespace A060171.P13012063952278204696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 d * A006953 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℤ) : ℚ)

end

end A060171.P13012063952278204696

/-! ## A060171.P7854611408757385161

`A060334(1+n)/2`
-/

namespace A060171.P7854611408757385161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060334 (1 + n) : ℚ) / 2

end

end A060171.P7854611408757385161

/-! ## A060171.P17961438187133820086

`A014682(A060334(n+1))`
-/

namespace A060171.P17961438187133820086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A060334 (n + 1)).toNat

end

end A060171.P17961438187133820086

/-! ## A060171.P12687255156374697286

`A175126(lcm(2, A060334(n+1)))`
-/

namespace A060171.P12687255156374697286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (Int.lcm 2 (A060334 (n + 1)))

end

end A060171.P12687255156374697286

/-! ## A060171.P13303834631985495510

`A273943(A060334(n+1)+2)-1`
-/

namespace A060171.P13303834631985495510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A060334 (n + 1) + 2).toNat - 1

end

end A060171.P13303834631985495510

/-!
# A060172: Number of orbits of length n under a map whose periodic points are counted by A027306.

The programs for A060172, there is no canonical definition to state claims against.
-/

/-! ## A060172.P9277888424592986429

`A122282(round(sqrt(A000669(n+1))))`
-/

namespace A060172.P9277888424592986429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122282 (SequenceMachineLib.roundAway (Real.sqrt (A000669 (n + 1) : ℝ))).toNat

end

end A060172.P9277888424592986429

/-! ## A060172.P9853037530382068010

`A122350(round(sqrt(A000669(n+1))))`
-/

namespace A060172.P9853037530382068010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122350 (SequenceMachineLib.roundAway (Real.sqrt (A000669 (n + 1) : ℝ))).toNat

end

end A060172.P9853037530382068010

/-! ## A060172.P17447775843105010800

`A356944(or(A066313(n+1), A295653(n)))`
-/

namespace A060172.P17447775843105010800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (Int.lor (A066313 (n + 1)) (A295653 n)).toNat

end

end A060172.P17447775843105010800

/-! ## A060172.P1755803607411511448

`A330442(n+1)+A269246(A054360(n+1))`
-/

namespace A060172.P1755803607411511448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330442 (n + 1) + A269246 (A054360 (n + 1)).toNat

end

end A060172.P1755803607411511448

/-!
# A060173: Number of orbits of length n under a map whose periodic points are counted by A056045.

The programs for A060173, there is no canonical definition to state claims against.
-/

/-! ## A060173.P17963262948496810378

`∑{d}[n+1, A051168(A000096(n+1)-#)]`
-/

namespace A060173.P17963262948496810378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A051168 (A000096 (n + 1) - (d : ℤ)).toNat

end

end A060173.P17963262948496810378

/-!
# A060174: Dimensions of graded algebra associated with forest meanders (subalgebra version).

The programs for A060174, there is no canonical definition to state claims against.
-/

/-! ## A060174.P13443325247874507361

`A320200(A051578(n)-1)`
-/

namespace A060174.P13443325247874507361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320200 (A051578 n - 1).toNat

end

end A060174.P13443325247874507361

/-!
# A060175: Square array A(n,k) = exponent of the largest power of k-th prime which divides n, read by falling antidiagonals.

The programs for A060175, the canonical program `A060175.P15093121601169239908` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060175 has offset 1).

The definition of A060175 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060175.P15093121601169239908

`val(col(n)+1, A000040(row(n)-col(n)+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060175

/-- `val(col(n)+1, A000040(row(n)-col(n)+1))` -/
def P15093121601169239908.Spec : Prop :=
  ∀ n, (P15093121601169239908.a n : ℤ) = A060175 (n + 1)

theorem P15093121601169239908.correct : P15093121601169239908.Spec := by
  intro n
  simp only [A060175, Nat.add_sub_cancel]

end A060175

/-! ## A060175.P144615613728177145

`∑{e}[A060176(1+n), #]`
-/

namespace A060175.P144615613728177145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060176 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A060175.P144615613728177145

namespace A060175

/-- `∑{e}[A060176(1+n), #]` -/
def P144615613728177145.Spec : Prop :=
  ∀ n, (P144615613728177145.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P5463160668512992914

`val(1-C(∑[char[∑[n]]], 2)+n, A104887(n+1))`
-/

namespace A060175.P5463160668512992914
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat (A104887 (n + 1)).toNat

end

end A060175.P5463160668512992914

namespace A060175

/-- `val(1-C(∑[char[∑[n]]], 2)+n, A104887(n+1))` -/
def P5463160668512992914.Spec : Prop :=
  ∀ n, (P5463160668512992914.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P8657429117816302647

`val(1-C(∑[char[∑[n]]], 2)+n, A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P8657429117816302647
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
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P8657429117816302647

namespace A060175

/-- `val(1-C(∑[char[∑[n]]], 2)+n, A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P8657429117816302647.Spec : Prop :=
  ∀ n, (P8657429117816302647.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P16914812464623058159

`A001222(A060176(n+1))`
-/

namespace A060175.P16914812464623058159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A060176 (n + 1)).toNat

end

end A060175.P16914812464623058159

namespace A060175

/-- `A001222(A060176(n+1))` -/
def P16914812464623058159.Spec : Prop :=
  ∀ n, P16914812464623058159.a n = A060175 (n + 1)

end A060175

/-! ## A060175.P14759136981446814496

`val(A002262(n)+1, A104887(n+1))`
-/

namespace A060175.P14759136981446814496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002262 n + 1).toNat (A104887 (n + 1)).toNat

end

end A060175.P14759136981446814496

namespace A060175

/-- `val(A002262(n)+1, A104887(n+1))` -/
def P14759136981446814496.Spec : Prop :=
  ∀ n, (P14759136981446814496.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P8492926222897566109

`val(1-C(∑[char[∑[n]]], 2)+n, A000040(A193592(n)))`
-/

namespace A060175.P8492926222897566109
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat (A000040 (A193592 n).toNat).toNat

end

end A060175.P8492926222897566109

namespace A060175

/-- `val(1-C(∑[char[∑[n]]], 2)+n, A000040(A193592(n)))` -/
def P8492926222897566109.Spec : Prop :=
  ∀ n, (P8492926222897566109.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P17862471833740242853

`val(1-C(∑[char[∑[n]]], 2)+n, A000040(A193739(n)))`
-/

namespace A060175.P17862471833740242853
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat (A000040 (A193739 n).toNat).toNat

end

end A060175.P17862471833740242853

namespace A060175

/-- `val(1-C(∑[char[∑[n]]], 2)+n, A000040(A193739(n)))` -/
def P17862471833740242853.Spec : Prop :=
  ∀ n, (P17862471833740242853.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P2160485608106120311

`val(A002260(n+1), A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P2160485608106120311
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002260 (n + 1)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P2160485608106120311

namespace A060175

/-- `val(A002260(n+1), A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P2160485608106120311.Spec : Prop :=
  ∀ n, (P2160485608106120311.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P6918113310223371995

`val(A002262(n)+1, A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P6918113310223371995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002262 n + 1).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P6918113310223371995

namespace A060175

/-- `val(A002262(n)+1, A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P6918113310223371995.Spec : Prop :=
  ∀ n, (P6918113310223371995.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P3532796757338767748

`val(A059897(n+1), A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P3532796757338767748
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A059897 (n + 1)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P3532796757338767748

namespace A060175

/-- `val(A059897(n+1), A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P3532796757338767748.Spec : Prop :=
  ∀ n, (P3532796757338767748.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P6206635021411381346

`val(A131818(n+1), A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P6206635021411381346
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A131818 (n + 1)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P6206635021411381346

namespace A060175

/-- `val(A131818(n+1), A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P6206635021411381346.Spec : Prop :=
  ∀ n, (P6206635021411381346.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P16467320143364658420

`val(1-C(∑[char[∑[n]]], 2)+n, A000040(A004736(n+1)))`
-/

namespace A060175.P16467320143364658420
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat (A000040 (A004736 (n + 1)).toNat).toNat

end

end A060175.P16467320143364658420

namespace A060175

/-- `val(1-C(∑[char[∑[n]]], 2)+n, A000040(A004736(n+1)))` -/
def P16467320143364658420.Spec : Prop :=
  ∀ n, (P16467320143364658420.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P11338552063215919898

`val(sqrt(A133819(n+1)), A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P11338552063215919898
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P11338552063215919898

namespace A060175

/-- `val(sqrt(A133819(n+1)), A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P11338552063215919898.Spec : Prop :=
  ∀ n, (P11338552063215919898.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P5466342601138671125

`val(sqrt(A143844(n))+1, A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P5466342601138671125
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.sqrt (A143844 n : ℝ) + 1)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P5466342601138671125

namespace A060175

/-- `val(sqrt(A143844(n))+1, A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P5466342601138671125.Spec : Prop :=
  ∀ n, (P5466342601138671125.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P9000043062955811530

`val(log2(A059268(n))+1, A000040(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A060175.P9000043062955811530
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ) + 1)).toNat (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

end

end A060175.P9000043062955811530

namespace A060175

/-- `val(log2(A059268(n))+1, A000040(C(comp[∑[n]]-n, 2)-n))` -/
def P9000043062955811530.Spec : Prop :=
  ∀ n, (P9000043062955811530.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P114451490730409292

`val(A002260(n+1), A000040(A193592(n)))`
-/

namespace A060175.P114451490730409292
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002260 (n + 1)).toNat (A000040 (A193592 n).toNat).toNat

end

end A060175.P114451490730409292

namespace A060175

/-- `val(A002260(n+1), A000040(A193592(n)))` -/
def P114451490730409292.Spec : Prop :=
  ∀ n, (P114451490730409292.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P10187915614553410240

`val(A002262(n)+1, A000040(A193592(n)))`
-/

namespace A060175.P10187915614553410240
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002262 n + 1).toNat (A000040 (A193592 n).toNat).toNat

end

end A060175.P10187915614553410240

namespace A060175

/-- `val(A002262(n)+1, A000040(A193592(n)))` -/
def P10187915614553410240.Spec : Prop :=
  ∀ n, (P10187915614553410240.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P12476251712324029071

`val(A002260(n+1), A000040(A193739(n)))`
-/

namespace A060175.P12476251712324029071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002260 (n + 1)).toNat (A000040 (A193739 n).toNat).toNat

end

end A060175.P12476251712324029071

namespace A060175

/-- `val(A002260(n+1), A000040(A193739(n)))` -/
def P12476251712324029071.Spec : Prop :=
  ∀ n, (P12476251712324029071.a n : ℤ) = A060175 (n + 1)

end A060175

/-! ## A060175.P5757316302739651473

`val(A002260(n+1), A000040(A004736(n+1)))`
-/

namespace A060175.P5757316302739651473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002260 (n + 1)).toNat (A000040 (A004736 (n + 1)).toNat).toNat

end

end A060175.P5757316302739651473

namespace A060175

/-- `val(A002260(n+1), A000040(A004736(n+1)))` -/
def P5757316302739651473.Spec : Prop :=
  ∀ n, (P5757316302739651473.a n : ℤ) = A060175 (n + 1)

end A060175

/-!
# A060176: Square array A(n,k) = the largest power of k-th prime which divides n, read by falling antidiagonals.

The programs for A060176, the canonical program `A060176.P5757415201403961736` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060176 has offset 1).

The definition of A060176 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060176.P5757415201403961736

`A104887(n+1)^A060175(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060176

/-- `A104887(n+1)^A060175(n+1)` -/
def P5757415201403961736.Spec : Prop :=
  ∀ n, P5757415201403961736.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P16589784850300373529

`A000040(C(comp[∑[n]]-n, 2)-n)^A060175(n+1)`
-/

namespace A060176.P16589784850300373529
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P16589784850300373529

namespace A060176

/-- `A000040(C(comp[∑[n]]-n, 2)-n)^A060175(n+1)` -/
def P16589784850300373529.Spec : Prop :=
  ∀ n, P16589784850300373529.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P10411870621608330691

`A000040(A065625(n))^A060175(n+1)`
-/

namespace A060176.P10411870621608330691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A065625 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P10411870621608330691

namespace A060176

/-- `A000040(A065625(n))^A060175(n+1)` -/
def P10411870621608330691.Spec : Prop :=
  ∀ n, P10411870621608330691.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P12388563750753962670

`A000040(A193592(n))^A060175(n+1)`
-/

namespace A060176.P12388563750753962670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A193592 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P12388563750753962670

namespace A060176

/-- `A000040(A193592(n))^A060175(n+1)` -/
def P12388563750753962670.Spec : Prop :=
  ∀ n, P12388563750753962670.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P11384113007159670988

`A000040(A193739(n))^A060175(n+1)`
-/

namespace A060176.P11384113007159670988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A193739 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P11384113007159670988

namespace A060176

/-- `A000040(A193739(n))^A060175(n+1)` -/
def P11384113007159670988.Spec : Prop :=
  ∀ n, P11384113007159670988.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P3229174804491192754

`A000040(A003983(n+1))^A060175(n+1)`
-/

namespace A060176.P3229174804491192754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A003983 (n + 1)).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P3229174804491192754

namespace A060176

/-- `A000040(A003983(n+1))^A060175(n+1)` -/
def P3229174804491192754.Spec : Prop :=
  ∀ n, P3229174804491192754.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P2435107171100933923

`A000040(A004736(n+1))^A060175(n+1)`
-/

namespace A060176.P2435107171100933923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A004736 (n + 1)).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P2435107171100933923

namespace A060176

/-- `A000040(A004736(n+1))^A060175(n+1)` -/
def P2435107171100933923.Spec : Prop :=
  ∀ n, P2435107171100933923.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P4240188051581542366

`A396348(row(n)-2*col(n)+n+1)`
-/

namespace A060176.P4240188051581542366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396348 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ) + 1).toNat

end

end A060176.P4240188051581542366

namespace A060176

/-- `A396348(row(n)-2*col(n)+n+1)` -/
def P4240188051581542366.Spec : Prop :=
  ∀ n, P4240188051581542366.a n = A060176 (n + 1)

end A060176

/-! ## A060176.P4631954824962761704

`A037126(A278818(n))^A060175(n+1)`
-/

namespace A060176.P4631954824962761704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037126 (A278818 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P4631954824962761704

namespace A060176

/-- `A037126(A278818(n))^A060175(n+1)` -/
def P4631954824962761704.Spec : Prop :=
  ∀ n, P4631954824962761704.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P10557339870573836782

`gcd(A182945(n+1), A296612(n))`
-/

namespace A060176.P10557339870573836782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A182945 (n + 1)) (A296612 n)

end

end A060176.P10557339870573836782

namespace A060176

/-- `gcd(A182945(n+1), A296612(n))` -/
def P10557339870573836782.Spec : Prop :=
  ∀ n, (P10557339870573836782.a n : ℤ) = A060176 (n + 1)

end A060176

/-! ## A060176.P8197667367830489310

`A020639(A083140(n+2))^A060175(n+1)`
-/

namespace A060176.P8197667367830489310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (A083140 (n + 2)).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P8197667367830489310

namespace A060176

/-- `A020639(A083140(n+2))^A060175(n+1)` -/
def P8197667367830489310.Spec : Prop :=
  ∀ n, P8197667367830489310.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P13707275898223468675

`A000040(A089688(n))^A060175(n+1)`
-/

namespace A060176.P13707275898223468675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A089688 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P13707275898223468675

namespace A060176

/-- `A000040(A089688(n))^A060175(n+1)` -/
def P13707275898223468675.Spec : Prop :=
  ∀ n, P13707275898223468675.a n = (A060176 (n + 1) : ℚ)

end A060176

/-! ## A060176.P15782036384567333844

`gcd(A182945(n+1)², A331886(n))`
-/

namespace A060176.P15782036384567333844
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A182945 (n + 1) ^ 2) (A331886 n)

end

end A060176.P15782036384567333844

namespace A060176

/-- `gcd(A182945(n+1)², A331886(n))` -/
def P15782036384567333844.Spec : Prop :=
  ∀ n, (P15782036384567333844.a n : ℤ) = A060176 (n + 1)

end A060176

/-! ## A060176.P3848839969100196263

`A000040(A309914(n))^A060175(n+1)`
-/

namespace A060176.P3848839969100196263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A309914 n).toNat : ℚ) ^ (A060175 (n + 1) : ℤ)

end

end A060176.P3848839969100196263

namespace A060176

/-- `A000040(A309914(n))^A060175(n+1)` -/
def P3848839969100196263.Spec : Prop :=
  ∀ n, P3848839969100196263.a n = (A060176 (n + 1) : ℚ)

end A060176

/-!
# A060177: Triangle of generalized sum of divisors function, read by rows.

The programs for A060177, there is no canonical definition to state claims against.
-/

/-! ## A060177.P14353598249350875207

`A001222(A319616(n+1)+A043695(n+1))`
-/

namespace A060177.P14353598249350875207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A319616 (n + 1) + A043695 (n + 1)).toNat

end

end A060177.P14353598249350875207

/-!
# A060178: Sum of orders of all odd permutations of n letters.

The programs for A060178, there is no canonical definition to state claims against.
-/

/-! ## A060178.P7230531337057231189

`A096596(n+1)+A060015(n+1)`
-/

namespace A060178.P7230531337057231189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096596 (n + 1) + A060015 (n + 1)

end

end A060178.P7230531337057231189

/-! ## A060178.P15713810638161943836

`A060014(n+1)-A060015(n+1)`
-/

namespace A060178.P15713810638161943836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060014 (n + 1) - A060015 (n + 1)

end

end A060178.P15713810638161943836

/-!
# A060180: Sum of distinct orders of degree-n even permutations.

The programs for A060180, there is no canonical definition to state claims against.
-/

/-! ## A060180.P9083051016202506860

`A208354(n)+A001222(A081149(n))`
-/

namespace A060180.P9083051016202506860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 n + A001222 (A081149 n).toNat

end

end A060180.P9083051016202506860

/-!
# A060181: Number of permutations in the symmetric group S_n whose order is 1 or prime.

The programs for A060181, there is no canonical definition to state claims against.
-/

/-! ## A060181.P11948684004647250610

`1+A214003(1+n)`
-/

namespace A060181.P11948684004647250610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A214003 (1 + n)

end

end A060181.P11948684004647250610

/-! ## A060181.P4371208211716374759

`A181954(n+1)+1-A186202(n+1)`
-/

namespace A060181.P4371208211716374759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181954 (n + 1) + (1 - A186202 (n + 1))

end

end A060181.P4371208211716374759

/-! ## A060181.P6361262100574456927

`A181954(n+1)+1-(A181951(n+1)+A001465(n+1))`
-/

namespace A060181.P6361262100574456927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181954 (n + 1) + 1 - (A181951 (n + 1) + A001465 (n + 1))

end

end A060181.P6361262100574456927

/-! ## A060181.P8760155674088075791

`A001465(n+1)+A181955(n+1)-A181951(n+1)+1`
-/

namespace A060181.P8760155674088075791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001465 (n + 1) + (A181955 (n + 1) - A181951 (n + 1)) + 1

end

end A060181.P8760155674088075791

/-! ## A060181.P8442703489544658734

`A001465(n+1)+A181955(n+1)+A001465(n+1)+1-A186202(n+1)`
-/

namespace A060181.P8442703489544658734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001465 (n + 1) + (A181955 (n + 1) + A001465 (n + 1)) + 1 - A186202 (n + 1)

end

end A060181.P8442703489544658734

/-!
# A060182: a(0) = 1, a(1) = 5, a(2) = 13; a(n) = 2*a(n-1) + 2, n > 2.

The programs for A060182, the canonical program `A060182.P10785952581833929026` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060182 has offset 0).

The definition of A060182 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2` (program `A060182.P10785952581833929026`, by `A060182.P10785952581833929026.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060182.P5296745211182452148

`ogf((1+2x-x^3)/(1-3x+2x^2))`
-/

namespace A060182.P5296745211182452148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -1] [1, -3, 2] n

end

end A060182.P5296745211182452148

namespace A060182

/-- `ogf((1+2x-x^3)/(1-3x+2x^2))` -/
def P5296745211182452148.Spec : Prop :=
  ∀ n, P5296745211182452148.a n = A060182 n

/-- Found by the tactic `generating_function`. -/
theorem P5296745211182452148.correct : P5296745211182452148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060182, Nat.add_sub_cancel, A060182.P5296745211182452148.a, A060182.P10785952581833929026.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060182

/-! ## A060182.P10785952581833929026

`2*a(n-1)+2` with `a(0)=1, a(1)=5, a(2)=13`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060182

/-- `2*a(n-1)+2` -/
def P10785952581833929026.Spec : Prop :=
  ∀ n, (P10785952581833929026.a n : ℤ) = A060182 n

theorem P10785952581833929026.correct : P10785952581833929026.Spec := by
  intro n
  simp only [A060182]

end A060182

/-! ## A060182.P14421987873166897824

`floor(15*∑[2^(n-3)])`
-/

namespace A060182.P14421987873166897824
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊15 * (∑ j ∈ Finset.range (n + 1), f1 j)⌋

end

end A060182.P14421987873166897824

namespace A060182

/-- `floor(15*∑[2^(n-3)])` -/
def P14421987873166897824.Spec : Prop :=
  ∀ n, P14421987873166897824.a n = A060182 n

end A060182

/-! ## A060182.P18147286654427973532

`2*(a(n-1)+1)` with `a(0)=1, a(1)=5, a(2)=13`
-/

namespace A060182.P18147286654427973532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 13] fun n a =>
  2 * (a (n - 1) + 1)

end

end A060182.P18147286654427973532

namespace A060182

/-- `2*(a(n-1)+1)` -/
def P18147286654427973532.Spec : Prop :=
  ∀ n, (P18147286654427973532.a n : ℤ) = A060182 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18147286654427973532.correct : P18147286654427973532.Spec := by
  intro n
  simp only [A060182, Nat.add_sub_cancel, A060182.P18147286654427973532.a, A060182.P10785952581833929026.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060182

/-! ## A060182.P2960577819472630814

`2+a(n-1)+a(n-1)` with `a(0)=1, a(1)=5, a(2)=13`
-/

namespace A060182.P2960577819472630814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 13] fun n a =>
  2 + a (n - 1) + a (n - 1)

end

end A060182.P2960577819472630814

namespace A060182

/-- `2+a(n-1)+a(n-1)` -/
def P2960577819472630814.Spec : Prop :=
  ∀ n, (P2960577819472630814.a n : ℤ) = A060182 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2960577819472630814.correct : P2960577819472630814.Spec := by
  intro n
  simp only [A060182, Nat.add_sub_cancel, A060182.P2960577819472630814.a, A060182.P10785952581833929026.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060182

/-! ## A060182.P612217547076411113

`2-((1-n)*floor(2/n)-2*a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A060182.P612217547076411113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 - ((1 - (n : ℤ)) * ⌊2 / (n : ℚ)⌋ - 2 * a (n - 1))

end

end A060182.P612217547076411113

namespace A060182

/-- `2-((1-n)*floor(2/n)-2*a(n-1))` -/
def P612217547076411113.Spec : Prop :=
  ∀ n, P612217547076411113.a n = A060182 n

end A060182

/-! ## A060182.P590352768205593545

`A055010(n)+A052996(n)`
-/

namespace A060182.P590352768205593545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n + A052996 n

end

end A060182.P590352768205593545

namespace A060182

/-- `A055010(n)+A052996(n)` -/
def P590352768205593545.Spec : Prop :=
  ∀ n, P590352768205593545.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P590352768205593545.correct : P590352768205593545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P590352768205593545.a, A060182.P10785952581833929026.a] [A052996, A052996.P4414164472271338417.a, A055010, A055010.P5809687151668349460.a]

end A060182

/-! ## A060182.P4570470287798721167

`A397439(n)+A296953(n)`
-/

namespace A060182.P4570470287798721167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397439 n + A296953 n

end

end A060182.P4570470287798721167

namespace A060182

/-- `A397439(n)+A296953(n)` -/
def P4570470287798721167.Spec : Prop :=
  ∀ n, P4570470287798721167.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4570470287798721167.correct : P4570470287798721167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P4570470287798721167.a, A060182.P10785952581833929026.a] [A296953, A296953.P363088643308766720.a, A397439, A397439.P2030397398083014680.a]

end A060182

/-! ## A060182.P8395621984446813099

`A134067(n)-A166444(n)`
-/

namespace A060182.P8395621984446813099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n - A166444 n

end

end A060182.P8395621984446813099

namespace A060182

/-- `A134067(n)-A166444(n)` -/
def P8395621984446813099.Spec : Prop :=
  ∀ n, P8395621984446813099.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8395621984446813099.correct : P8395621984446813099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P8395621984446813099.a, A060182.P10785952581833929026.a] [A134067, A134067.P7250719761547310803.a, A166444, A166444.P241271537979937135.a]

end A060182

/-! ## A060182.P2824322182324312085

`A052549(n)+A084215(n)-1`
-/

namespace A060182.P2824322182324312085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052549 n + (A084215 n - 1)

end

end A060182.P2824322182324312085

namespace A060182

/-- `A052549(n)+A084215(n)-1` -/
def P2824322182324312085.Spec : Prop :=
  ∀ n, P2824322182324312085.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2824322182324312085.correct : P2824322182324312085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P2824322182324312085.a, A060182.P10785952581833929026.a] [A052549, A052549.P17972618579142578720.a, A084215, A084215.P17935689327445096835.a]

end A060182

/-! ## A060182.P12695283960196176058

`A033484(n)+Δ[A266550(n+1)]`
-/

namespace A060182.P12695283960196176058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n + (f1 (n + 1) - f1 n)

end

end A060182.P12695283960196176058

namespace A060182

/-- `A033484(n)+Δ[A266550(n+1)]` -/
def P12695283960196176058.Spec : Prop :=
  ∀ n, P12695283960196176058.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12695283960196176058.correct : P12695283960196176058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P12695283960196176058.f1, A060182.P12695283960196176058.a, A060182.P10785952581833929026.a] [A033484, A033484.P10856640375789116383.a, A266550, A266550.P14581450661997540046.a]

end A060182

/-! ## A060182.P14282842587048607704

`A125176(n+1)+A126646(n)-1`
-/

namespace A060182.P14282842587048607704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125176 (n + 1) + (A126646 n - 1)

end

end A060182.P14282842587048607704

namespace A060182

/-- `A125176(n+1)+A126646(n)-1` -/
def P14282842587048607704.Spec : Prop :=
  ∀ n, P14282842587048607704.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14282842587048607704.correct : P14282842587048607704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P14282842587048607704.a, A060182.P10785952581833929026.a] [A125176, A125176.P743025516115653419.a, A126646, A126646.P3746310572697910447.a]

end A060182

/-! ## A060182.P7789473443125669839

`A125176(n+1)+2*A000225(n)`
-/

namespace A060182.P7789473443125669839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125176 (n + 1) + 2 * A000225 n

end

end A060182.P7789473443125669839

namespace A060182

/-- `A125176(n+1)+2*A000225(n)` -/
def P7789473443125669839.Spec : Prop :=
  ∀ n, P7789473443125669839.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7789473443125669839.correct : P7789473443125669839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P7789473443125669839.a, A060182.P10785952581833929026.a] [A000225, A000225.P6535533121115206393.a, A125176, A125176.P743025516115653419.a]

end A060182

/-! ## A060182.P5168877199620911957

`∑[A098011(n+1)+A042950(n)]-2`
-/

namespace A060182.P5168877199620911957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098011 (n + 1) + A042950 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A060182.P5168877199620911957

namespace A060182

/-- `∑[A098011(n+1)+A042950(n)]-2` -/
def P5168877199620911957.Spec : Prop :=
  ∀ n, P5168877199620911957.a n = A060182 n

end A060182

/-! ## A060182.P15812157603719056033

`A000225(n+2)-1-A076736(2*n+1)`
-/

namespace A060182.P15812157603719056033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 2) - 1 - A076736 (2 * n + 1)

end

end A060182.P15812157603719056033

namespace A060182

/-- `A000225(n+2)-1-A076736(2*n+1)` -/
def P15812157603719056033.Spec : Prop :=
  ∀ n, P15812157603719056033.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15812157603719056033.correct : P15812157603719056033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P15812157603719056033.a, A060182.P10785952581833929026.a] [A000225, A000225.P6535533121115206393.a, A076736, A076736.P17828977214609758998.a]

end A060182

/-! ## A060182.P14188837678282309231

`A143095(2*n+1)-(A076736(2*n+1)+2)`
-/

namespace A060182.P14188837678282309231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143095 (2 * n + 1) - (A076736 (2 * n + 1) + 2)

end

end A060182.P14188837678282309231

namespace A060182

/-- `A143095(2*n+1)-(A076736(2*n+1)+2)` -/
def P14188837678282309231.Spec : Prop :=
  ∀ n, P14188837678282309231.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14188837678282309231.correct : P14188837678282309231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P14188837678282309231.a, A060182.P10785952581833929026.a] [A076736, A076736.P17828977214609758998.a, A143095, A143095.P12742843081317708221.a]

end A060182

/-! ## A060182.P8573448285799985097

`A052996(n+1)+A052996(n)-A007283(n)`
-/

namespace A060182.P8573448285799985097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052996 (n + 1) + (A052996 n - A007283 n)

end

end A060182.P8573448285799985097

namespace A060182

/-- `A052996(n+1)+A052996(n)-A007283(n)` -/
def P8573448285799985097.Spec : Prop :=
  ∀ n, P8573448285799985097.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8573448285799985097.correct : P8573448285799985097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P8573448285799985097.a, A060182.P10785952581833929026.a] [A007283, A007283.P7218590649391847614.a, A052996, A052996.P4414164472271338417.a]

end A060182

/-! ## A060182.P15747091100495016090

`A033484(n)+A083329(n)-A266550(n+1)`
-/

namespace A060182.P15747091100495016090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n + (A083329 n - A266550 (n + 1))

end

end A060182.P15747091100495016090

namespace A060182

/-- `A033484(n)+A083329(n)-A266550(n+1)` -/
def P15747091100495016090.Spec : Prop :=
  ∀ n, P15747091100495016090.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15747091100495016090.correct : P15747091100495016090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P15747091100495016090.a, A060182.P10785952581833929026.a] [A033484, A033484.P10856640375789116383.a, A083329, A083329.P4694049377414067129.a, A266550, A266550.P14581450661997540046.a]

end A060182

/-! ## A060182.P2758241250027808494

`A266550(n+2)+A033484(n)-A266550(n+1)`
-/

namespace A060182.P2758241250027808494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 2) + (A033484 n - A266550 (n + 1))

end

end A060182.P2758241250027808494

namespace A060182

/-- `A266550(n+2)+A033484(n)-A266550(n+1)` -/
def P2758241250027808494.Spec : Prop :=
  ∀ n, P2758241250027808494.a n = A060182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2758241250027808494.correct : P2758241250027808494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060182] [A060182.P2758241250027808494.a, A060182.P10785952581833929026.a] [A033484, A033484.P10856640375789116383.a, A266550, A266550.P14581450661997540046.a]

end A060182

/-! ## A060182.P6192200917464954919

`A051633(n)-A257113(n+1)`
-/

namespace A060182.P6192200917464954919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051633 n - A257113 (n + 1)

end

end A060182.P6192200917464954919

namespace A060182

/-- `A051633(n)-A257113(n+1)` -/
def P6192200917464954919.Spec : Prop :=
  ∀ n, P6192200917464954919.a n = A060182 n

end A060182

/-!
# A060183: a(0)=1, a(n) = 100*a(n-1) + 36*n - 128.

The programs for A060183, the canonical program `A060183.P15605256349882817951` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060183 has offset 0).

The definition of A060183 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*a(n-1)+36*n-128` (program `A060183.P15605256349882817951`, by `A060183.P15605256349882817951.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060183.P17322817015320306746

`ogf((1-94x+129x^2)/(1-102x+201x^2-100x^3))`
-/

namespace A060183.P17322817015320306746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -94, 129] [1, -102, 201, -100] n

end

end A060183.P17322817015320306746

namespace A060183

/-- `ogf((1-94x+129x^2)/(1-102x+201x^2-100x^3))` -/
def P17322817015320306746.Spec : Prop :=
  ∀ n, P17322817015320306746.a n = A060183 n

/-- Found by the tactic `generating_function`. -/
theorem P17322817015320306746.correct : P17322817015320306746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060183, Nat.add_sub_cancel, A060183.P17322817015320306746.a, A060183.P15605256349882817951.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060183

/-! ## A060183.P15605256349882817951

`100*a(n-1)+36*n-128` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060183

/-- `100*a(n-1)+36*n-128` -/
def P15605256349882817951.Spec : Prop :=
  ∀ n, P15605256349882817951.a n = A060183 n

theorem P15605256349882817951.correct : P15605256349882817951.Spec := by
  intro n
  simp only [A060183]

end A060183

/-! ## A060183.P10291905243195799072

`(9*100^n-44*n+112)/121`
-/

namespace A060183.P10291905243195799072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 100 ^ n : ℤ) - (44 * n : ℤ) + 112 : ℚ) / 121

end

end A060183.P10291905243195799072

namespace A060183

/-- `(9*100^n-44*n+112)/121` -/
def P10291905243195799072.Spec : Prop :=
  ∀ n, P10291905243195799072.a n = (A060183 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10291905243195799072.correct : P10291905243195799072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A060183, Nat.add_sub_cancel, A060183.P10291905243195799072.a, A060183.P15605256349882817951.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A060183, Nat.add_sub_cancel, A060183.P10291905243195799072.a, A060183.P15605256349882817951.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060183

/-!
# A060184: Triangle of generalized sum of divisors function, read by rows.

The programs for A060184, there is no canonical definition to state claims against.
-/

/-! ## A060184.P3376801874171562612

`xor(A016378(A132411(n)), A049321(n))`
-/

namespace A060184.P3376801874171562612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A016378 (A132411 n).toNat) (A049321 n)

end

end A060184.P3376801874171562612

/-! ## A060184.P2420260995331790795

`A060500(A274130(n+1))-A060500(n)`
-/

namespace A060184.P2420260995331790795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A274130 (n + 1)).toNat - A060500 n

end

end A060184.P2420260995331790795

/-! ## A060184.P9742940500323585301

`A321931(A010177(n)*A026137(n+1))`
-/

namespace A060184.P9742940500323585301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321931 (A010177 n * A026137 (n + 1)).toNat

end

end A060184.P9742940500323585301

/-! ## A060184.P15759730620880800975

`A158924(floor(A017126(n)/A051340(n)))+A081221(n+1)`
-/

namespace A060184.P15759730620880800975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158924 ⌊(A017126 n : ℚ) / (A051340 n : ℚ)⌋.toNat + A081221 (n + 1)

end

end A060184.P15759730620880800975

/-!
# A060187: Triangle read by rows: Eulerian numbers of type B, T(n,k) (1 <= k <= n) given by T(n, 1) = T(n,n) = 1, otherwise T(n, k) = (2*n - 2*k + 1)*T(n-1, k-1) + (2*k - 1)*T(n-1, k).

The programs for A060187, the canonical program `A060187.P2858299442381557721` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060187 has offset 1).

The definition of A060187 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(row(n)+1)-2*(col(n)+1)+1)*T(n-1,k-1)+(2*(col(n)+1)-1)*T(n-1,k)` (program `A060187.P2858299442381557721`, by `A060187.P2858299442381557721.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060187.P2858299442381557721

`(2*(row(n)+1)-2*(col(n)+1)+1)*T(n-1,k-1)+(2*(col(n)+1)-1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060187

/-- `(2*(row(n)+1)-2*(col(n)+1)+1)*T(n-1,k-1)+(2*(col(n)+1)-1)*T(n-1,k)` -/
def P2858299442381557721.Spec : Prop :=
  ∀ n, P2858299442381557721.a n = A060187 (n + 1)

theorem P2858299442381557721.correct : P2858299442381557721.Spec := by
  intro n
  simp only [A060187, Nat.add_sub_cancel]

end A060187

/-! ## A060187.P1967461792024185194

`2*(T(n-1,k-1)+T(n-1,k)+row(n)*T(n-1,k-1)+(T(n-1,k)-T(n-1,k-1))*col(n))-(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A060187.P1967461792024185194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triCol n : ℤ))) - (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A060187.P1967461792024185194

namespace A060187

/-- `2*(T(n-1,k-1)+T(n-1,k)+row(n)*T(n-1,k-1)+(T(n-1,k)-T(n-1,k-1))*col(n))-(T(n-1,k)+T(n-1,k-1))` -/
def P1967461792024185194.Spec : Prop :=
  ∀ n, P1967461792024185194.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P5629469889805211332

`A290448(n)+A168551(n)`
-/

namespace A060187.P5629469889805211332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290448 n + A168551 n

end

end A060187.P5629469889805211332

namespace A060187

/-- `A290448(n)+A168551(n)` -/
def P5629469889805211332.Spec : Prop :=
  ∀ n, P5629469889805211332.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P17764601175374856669

`A168517(n)-A290448(n)`
-/

namespace A060187.P17764601175374856669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168517 n - A290448 n

end

end A060187.P17764601175374856669

namespace A060187

/-- `A168517(n)-A290448(n)` -/
def P17764601175374856669.Spec : Prop :=
  ∀ n, P17764601175374856669.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P17607711709875258949

`(A168551(n)+A168517(n))/2`
-/

namespace A060187.P17607711709875258949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168551 n + A168517 n : ℚ) / 2

end

end A060187.P17607711709875258949

namespace A060187

/-- `(A168551(n)+A168517(n))/2` -/
def P17607711709875258949.Spec : Prop :=
  ∀ n, P17607711709875258949.a n = (A060187 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17607711709875258949.correct : P17607711709875258949.Spec := by
  intro n
  simp only [A060187, Nat.add_sub_cancel, A060187.P17607711709875258949.a, A060187.P2858299442381557721.a, A168517, A168517.P3987419255871127776.a, A168551, A168551.P16251001762095970515.a, A008292, A008292.P4316933739076784938.a, A141689, A141689.P17765687442390039653.a, A014473, A014473.P14186955903002457323.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060187

/-! ## A060187.P3553994772431976136

`2*A262226(A061579(n))-A130595(n)`
-/

namespace A060187.P3553994772431976136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262226 (A061579 n).toNat - A130595 n

end

end A060187.P3553994772431976136

namespace A060187

/-- `2*A262226(A061579(n))-A130595(n)` -/
def P3553994772431976136.Spec : Prop :=
  ∀ n, P3553994772431976136.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P7758895680553831061

`A257612(n)/A137688(n)`
-/

namespace A060187.P7758895680553831061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257612 n : ℚ) / (A137688 n : ℚ)

end

end A060187.P7758895680553831061

namespace A060187

/-- `A257612(n)/A137688(n)` -/
def P7758895680553831061.Spec : Prop :=
  ∀ n, P7758895680553831061.a n = (A060187 (n + 1) : ℚ)

end A060187

/-! ## A060187.P17084395752168662359

`A256890(n)/A257613(n)*A257612(n)`
-/

namespace A060187.P17084395752168662359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A256890 n : ℚ) / (A257613 n : ℚ) * (A257612 n : ℚ)

end

end A060187.P17084395752168662359

namespace A060187

/-- `A256890(n)/A257613(n)*A257612(n)` -/
def P17084395752168662359.Spec : Prop :=
  ∀ n, P17084395752168662359.a n = (A060187 (n + 1) : ℚ)

end A060187

/-! ## A060187.P362905470607330430

`A008292(n+1)/A257609(n)*A257612(n)`
-/

namespace A060187.P362905470607330430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008292 (n + 1) : ℚ) / (A257609 n : ℚ) * (A257612 n : ℚ)

end

end A060187.P362905470607330430

namespace A060187

/-- `A008292(n+1)/A257609(n)*A257612(n)` -/
def P362905470607330430.Spec : Prop :=
  ∀ n, P362905470607330430.a n = (A060187 (n + 1) : ℚ)

end A060187

/-! ## A060187.P8577432445551254411

`abs(A138076(n))`
-/

namespace A060187.P8577432445551254411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A138076 n|

end

end A060187.P8577432445551254411

namespace A060187

/-- `abs(A138076(n))` -/
def P8577432445551254411.Spec : Prop :=
  ∀ n, P8577432445551254411.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P13943565094744299247

`ceil(A176198(n)/2)`
-/

namespace A060187.P13943565094744299247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A176198 n : ℚ) / 2⌉

end

end A060187.P13943565094744299247

namespace A060187

/-- `ceil(A176198(n)/2)` -/
def P13943565094744299247.Spec : Prop :=
  ∀ n, P13943565094744299247.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P1487585680728228278

`A097807(n)*A138076(n)`
-/

namespace A060187.P1487585680728228278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A138076 n

end

end A060187.P1487585680728228278

namespace A060187

/-- `A097807(n)*A138076(n)` -/
def P1487585680728228278.Spec : Prop :=
  ∀ n, P1487585680728228278.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P7067633473133193615

`gcd(A000038(n), A138076(n))`
-/

namespace A060187.P7067633473133193615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A138076 n)

end

end A060187.P7067633473133193615

namespace A060187

/-- `gcd(A000038(n), A138076(n))` -/
def P7067633473133193615.Spec : Prop :=
  ∀ n, (P7067633473133193615.a n : ℤ) = A060187 (n + 1)

end A060187

/-! ## A060187.P2076121417772492338

`lcm(A020985(n), A138076(n))`
-/

namespace A060187.P2076121417772492338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A138076 n)

end

end A060187.P2076121417772492338

namespace A060187

/-- `lcm(A020985(n), A138076(n))` -/
def P2076121417772492338.Spec : Prop :=
  ∀ n, (P2076121417772492338.a n : ℤ) = A060187 (n + 1)

end A060187

/-! ## A060187.P2105463953678263977

`2*A147565(n)-A007318(n)`
-/

namespace A060187.P2105463953678263977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A147565 n - A007318 n

end

end A060187.P2105463953678263977

namespace A060187

/-- `2*A147565(n)-A007318(n)` -/
def P2105463953678263977.Spec : Prop :=
  ∀ n, P2105463953678263977.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P9222260094671285547

`2*A168517(n)-A168523(n)`
-/

namespace A060187.P9222260094671285547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168517 n - A168523 n

end

end A060187.P9222260094671285547

namespace A060187

/-- `2*A168517(n)-A168523(n)` -/
def P9222260094671285547.Spec : Prop :=
  ∀ n, P9222260094671285547.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P12794840392171481139

`2*A168523(n)-A168524(n)`
-/

namespace A060187.P12794840392171481139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168523 n - A168524 n

end

end A060187.P12794840392171481139

namespace A060187

/-- `2*A168523(n)-A168524(n)` -/
def P12794840392171481139.Spec : Prop :=
  ∀ n, P12794840392171481139.a n = A060187 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12794840392171481139.correct : P12794840392171481139.Spec := by
  intro n
  simp only [A060187, Nat.add_sub_cancel, A060187.P12794840392171481139.a, A060187.P2858299442381557721.a, A168523, A168523.P2818392945840428829.a, A168524, A168524.P793834532850151239.a, A007318, A007318.P11755526479805562006.a, A008292, A008292.P4316933739076784938.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060187

/-! ## A060187.P16048738931694983237

`A168523(n)+A168551(n)-A168517(n)`
-/

namespace A060187.P16048738931694983237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168523 n + (A168551 n - A168517 n)

end

end A060187.P16048738931694983237

namespace A060187

/-- `A168523(n)+A168551(n)-A168517(n)` -/
def P16048738931694983237.Spec : Prop :=
  ∀ n, P16048738931694983237.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P6754761871140688813

`A168523(n)+A168552(n)-A168551(n)`
-/

namespace A060187.P6754761871140688813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168523 n + (A168552 n - A168551 n)

end

end A060187.P6754761871140688813

namespace A060187

/-- `A168523(n)+A168552(n)-A168551(n)` -/
def P6754761871140688813.Spec : Prop :=
  ∀ n, P6754761871140688813.a n = A060187 (n + 1)

end A060187

/-! ## A060187.P4374967853761787624

`A008292(n+1)+A168523(n)-A141690(n)`
-/

namespace A060187.P4374967853761787624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) + (A168523 n - A141690 n)

end

end A060187.P4374967853761787624

namespace A060187

/-- `A008292(n+1)+A168523(n)-A141690(n)` -/
def P4374967853761787624.Spec : Prop :=
  ∀ n, P4374967853761787624.a n = A060187 (n + 1)

end A060187

/-!
# A060188: A column and diagonal of A060187.

The programs for A060188, the canonical program `A060188.P11107692300150342190` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060188 has offset 2).

The definition of A060188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060188.P4131828153727644970

`ogf((1+x)/(1-5x+7x^2-3x^3))`
-/

namespace A060188.P4131828153727644970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -5, 7, -3] n

end

end A060188.P4131828153727644970

namespace A060188

/-- `ogf((1+x)/(1-5x+7x^2-3x^3))` -/
def P4131828153727644970.Spec : Prop :=
  ∀ n, P4131828153727644970.a n = A060188 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P4131828153727644970.correct : P4131828153727644970.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060188, Nat.add_sub_cancel, A060188.P4131828153727644970.a, A060188.P11107692300150342190.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060188

/-! ## A060188.P11107692300150342190

`3^(n+1)-(n+2)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060188

/-- `3^(n+1)-(n+2)` -/
def P11107692300150342190.Spec : Prop :=
  ∀ n, P11107692300150342190.a n = A060188 (n + 2)

theorem P11107692300150342190.correct : P11107692300150342190.Spec := by
  intro n
  simp only [A060188, Nat.add_sub_cancel]

end A060188

/-! ## A060188.P10630701442842458262

`4*a(n-1)-3*a(n-2)+2` with `a(0)=1, a(1)=6`
-/

namespace A060188.P10630701442842458262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) + 2

end

end A060188.P10630701442842458262

namespace A060188

/-- `4*a(n-1)-3*a(n-2)+2` -/
def P10630701442842458262.Spec : Prop :=
  ∀ n, P10630701442842458262.a n = A060188 (n + 2)

/-- Found by the tactic `recursion_induction`. -/
theorem P10630701442842458262.correct : P10630701442842458262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A060188, Nat.add_sub_cancel, A060188.P10630701442842458262.a, A060188.P11107692300150342190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A060188, Nat.add_sub_cancel, A060188.P10630701442842458262.a, A060188.P11107692300150342190.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060188

/-! ## A060188.P9139550276999388605

`∑[xor(3, Δ[3^n])]`
-/

namespace A060188.P9139550276999388605
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P9139550276999388605

namespace A060188

/-- `∑[xor(3, Δ[3^n])]` -/
def P9139550276999388605.Spec : Prop :=
  ∀ n, P9139550276999388605.a n = A060188 (n + 2)

end A060188

/-! ## A060188.P13091846908673409006

`∑[lcm(2, 3^n)-1]`
-/

namespace A060188.P13091846908673409006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (3 ^ n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P13091846908673409006

namespace A060188

/-- `∑[lcm(2, 3^n)-1]` -/
def P13091846908673409006.Spec : Prop :=
  ∀ n, P13091846908673409006.a n = A060188 (n + 2)

end A060188

/-! ## A060188.P6426342792948375343

`∑[ogf((1+x)/(1-4x+3x^2))]`
-/

namespace A060188.P6426342792948375343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -4, 3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P6426342792948375343

namespace A060188

/-- `∑[ogf((1+x)/(1-4x+3x^2))]` -/
def P6426342792948375343.Spec : Prop :=
  ∀ n, P6426342792948375343.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P6426342792948375343.correct : P6426342792948375343.Spec := by
  sequence_tactic Tactics.keepers_merged [A060188] [A060188.P6426342792948375343.f1, A060188.P6426342792948375343.a, A060188.P11107692300150342190.a] []

end A060188

/-! ## A060188.P12071992592314297669

`record[ceil(3^(n-1)-n)]`
-/

namespace A060188.P12071992592314297669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (n : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060188.P12071992592314297669

namespace A060188

/-- `record[ceil(3^(n-1)-n)]` -/
def P12071992592314297669.Spec : Prop :=
  ∀ n, P12071992592314297669.a n = A060188 (n + 2)

end A060188

/-! ## A060188.P16653309693755362280

`∑[3*a(n-1)+2]` with `a(0)=1`
-/

namespace A060188.P16653309693755362280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P16653309693755362280

namespace A060188

/-- `∑[3*a(n-1)+2]` -/
def P16653309693755362280.Spec : Prop :=
  ∀ n, (P16653309693755362280.a n : ℤ) = A060188 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P16653309693755362280.correct : P16653309693755362280.Spec := by
  sequence_tactic Tactics.keepers_merged [A060188] [A060188.P16653309693755362280.f1, A060188.P16653309693755362280.a, A060188.P11107692300150342190.a] []

end A060188

/-! ## A060188.P107487102824851047

`∑[∑[3*a(n-1)]]` with `a(0)=1, a(1)=4`
-/

namespace A060188.P107487102824851047
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P107487102824851047

namespace A060188

/-- `∑[∑[3*a(n-1)]]` -/
def P107487102824851047.Spec : Prop :=
  ∀ n, (P107487102824851047.a n : ℤ) = A060188 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P107487102824851047.correct : P107487102824851047.Spec := by
  sequence_tactic Tactics.keepers_merged [A060188] [A060188.P107487102824851047.f2, A060188.P107487102824851047.f1, A060188.P107487102824851047.a, A060188.P11107692300150342190.a] []

end A060188

/-! ## A060188.P910018147921047653

`Δ[n²+3*a(n-1)]` with `a(0)=0`
-/

namespace A060188.P910018147921047653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  n ^ 2 + 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A060188.P910018147921047653

namespace A060188

/-- `Δ[n²+3*a(n-1)]` -/
def P910018147921047653.Spec : Prop :=
  ∀ n, P910018147921047653.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P910018147921047653.correct : P910018147921047653.Spec := by
  sequence_tactic Tactics.keepers_merged [A060188] [A060188.P910018147921047653.f1, A060188.P910018147921047653.a, A060188.P11107692300150342190.a] []

end A060188

/-! ## A060188.P1037252118773408027

`round(record[3^(n-2)-(n-1)])`
-/

namespace A060188.P1037252118773408027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - ((n : ℤ) - 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A060188.P1037252118773408027

namespace A060188

/-- `round(record[3^(n-2)-(n-1)])` -/
def P1037252118773408027.Spec : Prop :=
  ∀ n, P1037252118773408027.a n = A060188 (n + 2)

end A060188

/-! ## A060188.P15929851756380839328

`3*a(n-1)+2*n+1` with `a(0)=1`
-/

namespace A060188.P15929851756380839328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (2 * n + 1)

end

end A060188.P15929851756380839328

namespace A060188

/-- `3*a(n-1)+2*n+1` -/
def P15929851756380839328.Spec : Prop :=
  ∀ n, (P15929851756380839328.a n : ℤ) = A060188 (n + 2)

/-- Found by the tactic `recursion_induction`. -/
theorem P15929851756380839328.correct : P15929851756380839328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A060188, Nat.add_sub_cancel, A060188.P15929851756380839328.a, A060188.P11107692300150342190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A060188, Nat.add_sub_cancel, A060188.P15929851756380839328.a, A060188.P11107692300150342190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060188

/-! ## A060188.P7979797834447826185

`∑[a(n-1)+a(n-1)+a(n-1)+2]` with `a(0)=1`
-/

namespace A060188.P7979797834447826185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + (f1 (n - 1) + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P7979797834447826185

namespace A060188

/-- `∑[a(n-1)+a(n-1)+a(n-1)+2]` -/
def P7979797834447826185.Spec : Prop :=
  ∀ n, (P7979797834447826185.a n : ℤ) = A060188 (n + 2)

end A060188

/-! ## A060188.P10421023818183386119

`∑[A048473(n)]`
-/

namespace A060188.P10421023818183386119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048473 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P10421023818183386119

namespace A060188

/-- `∑[A048473(n)]` -/
def P10421023818183386119.Spec : Prop :=
  ∀ n, P10421023818183386119.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10421023818183386119.correct : P10421023818183386119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P10421023818183386119.f1, A060188.P10421023818183386119.a, A060188.P11107692300150342190.a] [A048473, A048473.P18137977496735268190.a]

end A060188

/-! ## A060188.P14631834877582272334

`Δ[A368528(n)]`
-/

namespace A060188.P14631834877582272334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060188.P14631834877582272334

namespace A060188

/-- `Δ[A368528(n)]` -/
def P14631834877582272334.Spec : Prop :=
  ∀ n, P14631834877582272334.a n = A060188 (n + 2)

end A060188

/-! ## A060188.P12004778945507965151

`∑[∑[A003946(n)]]`
-/

namespace A060188.P12004778945507965151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P12004778945507965151

namespace A060188

/-- `∑[∑[A003946(n)]]` -/
def P12004778945507965151.Spec : Prop :=
  ∀ n, P12004778945507965151.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12004778945507965151.correct : P12004778945507965151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P12004778945507965151.f2, A060188.P12004778945507965151.f1, A060188.P12004778945507965151.a, A060188.P11107692300150342190.a] [A003946, A003946.P16906267465822723131.a]

end A060188

/-! ## A060188.P15739679015328057242

`∑[A100774(n)+1]`
-/

namespace A060188.P15739679015328057242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100774 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P15739679015328057242

namespace A060188

/-- `∑[A100774(n)+1]` -/
def P15739679015328057242.Spec : Prop :=
  ∀ n, P15739679015328057242.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15739679015328057242.correct : P15739679015328057242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P15739679015328057242.f1, A060188.P15739679015328057242.a, A060188.P11107692300150342190.a] [A100774, A100774.P2437826719099000407.a]

end A060188

/-! ## A060188.P17831238975059583133

`∑[A008776(n)-1]`
-/

namespace A060188.P17831238975059583133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P17831238975059583133

namespace A060188

/-- `∑[A008776(n)-1]` -/
def P17831238975059583133.Spec : Prop :=
  ∀ n, P17831238975059583133.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17831238975059583133.correct : P17831238975059583133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P17831238975059583133.f1, A060188.P17831238975059583133.a, A060188.P11107692300150342190.a] [A008776, A008776.P11088121667404015999.a]

end A060188

/-! ## A060188.P2834790984983453504

`∑[A154992(n+2)]`
-/

namespace A060188.P2834790984983453504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P2834790984983453504

namespace A060188

/-- `∑[A154992(n+2)]` -/
def P2834790984983453504.Spec : Prop :=
  ∀ n, P2834790984983453504.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2834790984983453504.correct : P2834790984983453504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P2834790984983453504.f1, A060188.P2834790984983453504.a, A060188.P11107692300150342190.a] [A154992, A154992.P16188601840061605728.a]

end A060188

/-! ## A060188.P11107254190880841914

`∑[2-A165746(n)]`
-/

namespace A060188.P11107254190880841914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A165746 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060188.P11107254190880841914

namespace A060188

/-- `∑[2-A165746(n)]` -/
def P11107254190880841914.Spec : Prop :=
  ∀ n, P11107254190880841914.a n = A060188 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11107254190880841914.correct : P11107254190880841914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060188] [A060188.P11107254190880841914.f1, A060188.P11107254190880841914.a, A060188.P11107692300150342190.a] [A165746, A165746.P9992936474950471143.a]

end A060188

/-!
# A060189: A column and diagonal of A060187 (k=3).

The programs for A060189, the canonical program `A060189.P896260258389675203` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060189 has offset 3).

The definition of A060189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060189.P13581374426103331958

`5^(n+2)-(n+3)*3^(n+2)+(n+3)*(n+2)/2`
-/

namespace A060189.P13581374426103331958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 2) : ℤ) - ((n + 3) * 3 ^ (n + 2) : ℤ) : ℚ) + ((n + 3) * (n + 2) : ℚ) / 2

end

end A060189.P13581374426103331958

namespace A060189

/-- `5^(n+2)-(n+3)*3^(n+2)+(n+3)*(n+2)/2` -/
def P13581374426103331958.Spec : Prop :=
  ∀ n, P13581374426103331958.a n = (A060189 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13581374426103331958.correct : P13581374426103331958.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060189, Nat.add_sub_cancel, A060189.P13581374426103331958.a, A060189.P896260258389675203.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060189

/-! ## A060189.P896260258389675203

`ogf((1+9x-17x^2-9x^3)/(1-14x+75x^2-196x^3+263x^4-174x^5+45x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060189

/-- `ogf((1+9x-17x^2-9x^3)/(1-14x+75x^2-196x^3+263x^4-174x^5+45x^6))` -/
def P896260258389675203.Spec : Prop :=
  ∀ n, P896260258389675203.a n = A060189 (n + 3)

theorem P896260258389675203.correct : P896260258389675203.Spec := by
  intro n
  simp only [A060189, Nat.add_sub_cancel]

end A060189

/-! ## A060189.P10166094864338504365

`A060187(C(n+3, 2)+3)`
-/

namespace A060189.P10166094864338504365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (Nat.choose (n + 3) 2 + 3)

end

end A060189.P10166094864338504365

namespace A060189

/-- `A060187(C(n+3, 2)+3)` -/
def P10166094864338504365.Spec : Prop :=
  ∀ n, P10166094864338504365.a n = A060189 (n + 3)

end A060189

/-! ## A060189.P16599256230828870560

`A060187(∑[n+2]+4)`
-/

namespace A060189.P16599256230828870560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A060189.P16599256230828870560

namespace A060189

/-- `A060187(∑[n+2]+4)` -/
def P16599256230828870560.Spec : Prop :=
  ∀ n, P16599256230828870560.a n = A060189 (n + 3)

end A060189

/-! ## A060189.P16522145496471479813

`record[gcd(A060187(n+2), A098825(n))]`
-/

namespace A060189.P16522145496471479813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060187 (n + 2)) (A098825 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060189.P16522145496471479813

namespace A060189

/-- `record[gcd(A060187(n+2), A098825(n))]` -/
def P16522145496471479813.Spec : Prop :=
  ∀ n, (P16522145496471479813.a n : ℤ) = A060189 (n + 3)

end A060189

/-! ## A060189.P17218953391669959638

`record[A060187(A167614(C(comp[∑[n]]-n, 2)-n))]`
-/

namespace A060189.P17218953391669959638
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (A167614 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060189.P17218953391669959638

namespace A060189

/-- `record[A060187(A167614(C(comp[∑[n]]-n, 2)-n))]` -/
def P17218953391669959638.Spec : Prop :=
  ∀ n, P17218953391669959638.a n = A060189 (n + 3)

end A060189

/-! ## A060189.P17225193724133079823

`record[A060187(A167614(abs(round(sqrt(2*(n+1)))²-(2*n+1))+1))]`
-/

namespace A060189.P17225193724133079823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (A167614 (|SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)| + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060189.P17225193724133079823

namespace A060189

/-- `record[A060187(A167614(abs(round(sqrt(2*(n+1)))²-(2*n+1))+1))]` -/
def P17225193724133079823.Spec : Prop :=
  ∀ n, P17225193724133079823.a n = A060189 (n + 3)

end A060189

/-!
# A060190: A column and diagonal of A060187 (k=4).

The programs for A060190, the canonical program `A060190.P9961604824322363237` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060190 has offset 4).

The definition of A060190 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060190.P9961604824322363237

`∑{#}[3, (-1)^#*C(n+4, #)*(7-2*#)^(n+3)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060190

/-- `∑{#}[3, (-1)^#*C(n+4, #)*(7-2*#)^(n+3)]` -/
def P9961604824322363237.Spec : Prop :=
  ∀ n, P9961604824322363237.a n = A060190 (n + 4)

theorem P9961604824322363237.correct : P9961604824322363237.Spec := by
  intro n
  simp only [A060190, Nat.add_sub_cancel]

end A060190

/-! ## A060190.P15517385021107605907

`A060187(C(n+4, 2)+4)`
-/

namespace A060190.P15517385021107605907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (Nat.choose (n + 4) 2 + 4)

end

end A060190.P15517385021107605907

namespace A060190

/-- `A060187(C(n+4, 2)+4)` -/
def P15517385021107605907.Spec : Prop :=
  ∀ n, P15517385021107605907.a n = A060190 (n + 4)

end A060190

/-!
# A060191: Union_i p(4i), p(4i+1), where p(k) = k-th prime.

The programs for A060191, the canonical program `A060191.P13050475962778099044` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060191 has offset 0).

The definition of A060191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060191.P7001536451050965524

`A100479(n+1)-A060192(n)`
-/

namespace A060191.P7001536451050965524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100479 (n + 1) - A060192 n

end

end A060191.P7001536451050965524

namespace A060191

/-- `A100479(n+1)-A060192(n)` -/
def P7001536451050965524.Spec : Prop :=
  ∀ n, P7001536451050965524.a n = A060191 n

/-- Found by the tactic `unfold_references`. -/
theorem P7001536451050965524.correct : P7001536451050965524.Spec := by
  intro n
  simp only [A060191, Nat.add_sub_cancel, A060191.P7001536451050965524.a, A060191.P13050475962778099044.f1, A060191.P13050475962778099044.f2, A060191.P13050475962778099044.a, A031337, A031337.P9914527934000565798.a, A031385, A031385.P15452940551572154078.a, A060192, A060192.P8871710138267274484.a, A100479, A100479.P2671842593850112912.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060191

/-! ## A060191.P1976649928844898047

`A089581(n+1)/A060192(n)`
-/

namespace A060191.P1976649928844898047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089581 (n + 1) : ℚ) / (A060192 n : ℚ)

end

end A060191.P1976649928844898047

namespace A060191

/-- `A089581(n+1)/A060192(n)` -/
def P1976649928844898047.Spec : Prop :=
  ∀ n, P1976649928844898047.a n = (A060191 n : ℚ)

end A060191

/-! ## A060191.P13050475962778099044

`∪[A031337(n+1), A031385(n+1)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060191

/-- `∪[A031337(n+1), A031385(n+1)]` -/
def P13050475962778099044.Spec : Prop :=
  ∀ n, (P13050475962778099044.a n : ℤ) = A060191 n

theorem P13050475962778099044.correct : P13050475962778099044.Spec := by
  intro n
  simp only [A060191]

end A060191

/-! ## A060191.P2017722981676405927

`A000040(∑[3^(n%2)])`
-/

namespace A060191.P2017722981676405927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060191.P2017722981676405927

namespace A060191

/-- `A000040(∑[3^(n%2)])` -/
def P2017722981676405927.Spec : Prop :=
  ∀ n, P2017722981676405927.a n = A060191 n

end A060191

/-! ## A060191.P6599080493242556764

`sqrt(A001248(∑[2-(-1)^n]))`
-/

namespace A060191.P6599080493242556764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (-1) ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℝ)

end

end A060191.P6599080493242556764

namespace A060191

/-- `sqrt(A001248(∑[2-(-1)^n]))` -/
def P6599080493242556764.Spec : Prop :=
  ∀ n, P6599080493242556764.a n = (A060191 n : ℝ)

end A060191

/-! ## A060191.P4417570036263436494

`record[A000040(C(3, and(3, n)²)+n)]`
-/

namespace A060191.P4417570036263436494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.choose 3 (Nat.land 3 n ^ 2) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060191.P4417570036263436494

namespace A060191

/-- `record[A000040(C(3, and(3, n)²)+n)]` -/
def P4417570036263436494.Spec : Prop :=
  ∀ n, P4417570036263436494.a n = A060191 n

end A060191

/-! ## A060191.P4699825896684233492

`p?[(A000040(n+1)-2)*and(2, n+1)!+2]`
-/

namespace A060191.P4699825896684233492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - 2) * (Nat.factorial (Nat.land 2 (n + 1)) : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060191.P4699825896684233492

namespace A060191

/-- `p?[(A000040(n+1)-2)*and(2, n+1)!+2]` -/
def P4699825896684233492.Spec : Prop :=
  ∀ n, P4699825896684233492.a n = A060191 n

end A060191

/-! ## A060191.P15223755580914657624

`record[A000040(A263449(n))]`
-/

namespace A060191.P15223755580914657624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A263449 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060191.P15223755580914657624

namespace A060191

/-- `record[A000040(A263449(n))]` -/
def P15223755580914657624.Spec : Prop :=
  ∀ n, P15223755580914657624.a n = A060191 n

end A060191

/-! ## A060191.P971903808576531442

`record[A000040(A284307(n+1))]`
-/

namespace A060191.P971903808576531442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A284307 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060191.P971903808576531442

namespace A060191

/-- `record[A000040(A284307(n+1))]` -/
def P971903808576531442.Spec : Prop :=
  ∀ n, P971903808576531442.a n = A060191 n

end A060191

/-! ## A060191.P17327119171831678675

`A040976(A140201(2*n+1))+2`
-/

namespace A060191.P17327119171831678675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A140201 (2 * n + 1)).toNat + 2

end

end A060191.P17327119171831678675

namespace A060191

/-- `A040976(A140201(2*n+1))+2` -/
def P17327119171831678675.Spec : Prop :=
  ∀ n, P17327119171831678675.a n = A060191 n

end A060191

/-! ## A060191.P2340272963843894455

`record[A008578(n+and(2, n-1))]`
-/

namespace A060191.P2340272963843894455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 ((n : ℤ) + Int.land 2 ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060191.P2340272963843894455

namespace A060191

/-- `record[A008578(n+and(2, n-1))]` -/
def P2340272963843894455.Spec : Prop :=
  ∀ n, P2340272963843894455.a n = A060191 n

end A060191

/-! ## A060191.P4729458218449336784

`A008578(2+comp[or(1, n)+n])`
-/

namespace A060191.P4729458218449336784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A060191.P4729458218449336784

namespace A060191

/-- `A008578(2+comp[or(1, n)+n])` -/
def P4729458218449336784.Spec : Prop :=
  ∀ n, P4729458218449336784.a n = A060191 n

end A060191

/-! ## A060191.P2463151341594105767

`p?[A008578(char[2*n]+2*n)]`
-/

namespace A060191.P2463151341594105767
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 ((if ∃ j, f2 j = n then 1 else 0) + 2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060191.P2463151341594105767

namespace A060191

/-- `p?[A008578(char[2*n]+2*n)]` -/
def P2463151341594105767.Spec : Prop :=
  ∀ n, P2463151341594105767.a n = A060191 n

end A060191

/-! ## A060191.P6877335564802973684

`A158611(A042964(n+2))`
-/

namespace A060191.P6877335564802973684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A042964 (n + 2)).toNat

end

end A060191.P6877335564802973684

namespace A060191

/-- `A158611(A042964(n+2))` -/
def P6877335564802973684.Spec : Prop :=
  ∀ n, P6877335564802973684.a n = A060191 n

end A060191

/-! ## A060191.P12104444646409912415

`A067747(A047522(n+1))`
-/

namespace A060191.P12104444646409912415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A047522 (n + 1)).toNat

end

end A060191.P12104444646409912415

namespace A060191

/-- `A067747(A047522(n+1))` -/
def P12104444646409912415.Spec : Prop :=
  ∀ n, P12104444646409912415.a n = A060191 n

end A060191

/-! ## A060191.P393523547237050890

`A109763(A047524(n+1))`
-/

namespace A060191.P393523547237050890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (A047524 (n + 1)).toNat

end

end A060191.P393523547237050890

namespace A060191

/-- `A109763(A047524(n+1))` -/
def P393523547237050890.Spec : Prop :=
  ∀ n, P393523547237050890.a n = A060191 n

end A060191

/-! ## A060191.P8446901371670920417

`A082500(A047467(n+2))`
-/

namespace A060191.P8446901371670920417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (A047467 (n + 2)).toNat

end

end A060191.P8446901371670920417

namespace A060191

/-- `A082500(A047467(n+2))` -/
def P8446901371670920417.Spec : Prop :=
  ∀ n, P8446901371670920417.a n = A060191 n

end A060191

/-! ## A060191.P16240238098413012545

`A130008(A047471(n+2))`
-/

namespace A060191.P16240238098413012545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (A047471 (n + 2)).toNat

end

end A060191.P16240238098413012545

namespace A060191

/-- `A130008(A047471(n+2))` -/
def P16240238098413012545.Spec : Prop :=
  ∀ n, P16240238098413012545.a n = A060191 n

end A060191

/-! ## A060191.P6710942914018322053

`A162753(A047470(n+2))`
-/

namespace A060191.P6710942914018322053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 (A047470 (n + 2)).toNat

end

end A060191.P6710942914018322053

namespace A060191

/-- `A162753(A047470(n+2))` -/
def P6710942914018322053.Spec : Prop :=
  ∀ n, P6710942914018322053.a n = A060191 n

end A060191

/-! ## A060191.P6897469012887225738

`A061898(A060192(n))`
-/

namespace A060191.P6897469012887225738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061898 (A060192 n).toNat

end

end A060191.P6897469012887225738

namespace A060191

/-- `A061898(A060192(n))` -/
def P6897469012887225738.Spec : Prop :=
  ∀ n, P6897469012887225738.a n = A060191 n

end A060191

/-!
# A060192: Union_i p(4i+2), p(4i+3), where p(k) = k-th prime.

The programs for A060192, the canonical program `A060192.P8871710138267274484` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060192 has offset 0).

The definition of A060192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060192.P8871710138267274484

`A100479(n+1)-A060191(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060192

/-- `A100479(n+1)-A060191(n)` -/
def P8871710138267274484.Spec : Prop :=
  ∀ n, P8871710138267274484.a n = A060192 n

theorem P8871710138267274484.correct : P8871710138267274484.Spec := by
  intro n
  simp only [A060192]

end A060192

/-! ## A060192.P10543368823000026302

`A089581(n+1)/A060191(n)`
-/

namespace A060192.P10543368823000026302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089581 (n + 1) : ℚ) / (A060191 n : ℚ)

end

end A060192.P10543368823000026302

namespace A060192

/-- `A089581(n+1)/A060191(n)` -/
def P10543368823000026302.Spec : Prop :=
  ∀ n, P10543368823000026302.a n = (A060192 n : ℚ)

end A060192

/-! ## A060192.P15708844444057755361

`∪[A031370(n+1), A031378(n+1)]`
-/

namespace A060192.P15708844444057755361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060192.P15708844444057755361

namespace A060192

/-- `∪[A031370(n+1), A031378(n+1)]` -/
def P15708844444057755361.Spec : Prop :=
  ∀ n, (P15708844444057755361.a n : ℤ) = A060192 n

end A060192

/-! ## A060192.P12912074217542746995

`A000040(record[or(2, n)])`
-/

namespace A060192.P12912074217542746995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A060192.P12912074217542746995

namespace A060192

/-- `A000040(record[or(2, n)])` -/
def P12912074217542746995.Spec : Prop :=
  ∀ n, P12912074217542746995.a n = A060192 n

end A060192

/-! ## A060192.P2187473332773083035

`A065091(or(1, n)+n)`
-/

namespace A060192.P2187473332773083035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (Nat.lor 1 n + n)

end

end A060192.P2187473332773083035

namespace A060192

/-- `A065091(or(1, n)+n)` -/
def P2187473332773083035.Spec : Prop :=
  ∀ n, P2187473332773083035.a n = A060192 n

end A060192

/-! ## A060192.P13663265169639930892

`A008578(A014601(n+1))`
-/

namespace A060192.P13663265169639930892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A014601 (n + 1)).toNat

end

end A060192.P13663265169639930892

namespace A060192

/-- `A008578(A014601(n+1))` -/
def P13663265169639930892.Spec : Prop :=
  ∀ n, P13663265169639930892.a n = A060192 n

end A060192

/-! ## A060192.P14305200782801409193

`A006005(A053438(n+1))`
-/

namespace A060192.P14305200782801409193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A053438 (n + 1)).toNat

end

end A060192.P14305200782801409193

namespace A060192

/-- `A006005(A053438(n+1))` -/
def P14305200782801409193.Spec : Prop :=
  ∀ n, P14305200782801409193.a n = A060192 n

end A060192

/-! ## A060192.P7725927949207139630

`A063934(A047463(n+1))`
-/

namespace A060192.P7725927949207139630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A047463 (n + 1)).toNat

end

end A060192.P7725927949207139630

namespace A060192

/-- `A063934(A047463(n+1))` -/
def P7725927949207139630.Spec : Prop :=
  ∀ n, P7725927949207139630.a n = A060192 n

end A060192

/-! ## A060192.P7264222409066376680

`A067747(A047621(n+1))`
-/

namespace A060192.P7264222409066376680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A047621 (n + 1)).toNat

end

end A060192.P7264222409066376680

namespace A060192

/-- `A067747(A047621(n+1))` -/
def P7264222409066376680.Spec : Prop :=
  ∀ n, P7264222409066376680.a n = A060192 n

end A060192

/-! ## A060192.P13341087847966193748

`A073846(A047406(n+1))`
-/

namespace A060192.P13341087847966193748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A047406 (n + 1)).toNat

end

end A060192.P13341087847966193748

namespace A060192

/-- `A073846(A047406(n+1))` -/
def P13341087847966193748.Spec : Prop :=
  ∀ n, P13341087847966193748.a n = A060192 n

end A060192

/-! ## A060192.P11767145949387014696

`A109763(A047398(n+1))`
-/

namespace A060192.P11767145949387014696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (A047398 (n + 1)).toNat

end

end A060192.P11767145949387014696

namespace A060192

/-- `A109763(A047398(n+1))` -/
def P11767145949387014696.Spec : Prop :=
  ∀ n, P11767145949387014696.a n = A060192 n

end A060192

/-! ## A060192.P670242924825644627

`A116570(A047471(n+1))`
-/

namespace A060192.P670242924825644627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 (A047471 (n + 1)).toNat

end

end A060192.P670242924825644627

namespace A060192

/-- `A116570(A047471(n+1))` -/
def P670242924825644627.Spec : Prop :=
  ∀ n, P670242924825644627.a n = A060192 n

end A060192

/-! ## A060192.P10012428257098158459

`A130008(A047550(n+1))`
-/

namespace A060192.P10012428257098158459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (A047550 (n + 1)).toNat

end

end A060192.P10012428257098158459

namespace A060192

/-- `A130008(A047550(n+1))` -/
def P10012428257098158459.Spec : Prop :=
  ∀ n, P10012428257098158459.a n = A060192 n

end A060192

/-! ## A060192.P1851643207472008176

`A162753(A047436(n+1))`
-/

namespace A060192.P1851643207472008176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 (A047436 (n + 1)).toNat

end

end A060192.P1851643207472008176

namespace A060192

/-- `A162753(A047436(n+1))` -/
def P1851643207472008176.Spec : Prop :=
  ∀ n, P1851643207472008176.a n = A060192 n

end A060192

/-! ## A060192.P9834754464237061105

`A075643(A154708(n+1))`
-/

namespace A060192.P9834754464237061105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075643 (A154708 (n + 1)).toNat

end

end A060192.P9834754464237061105

namespace A060192

/-- `A075643(A154708(n+1))` -/
def P9834754464237061105.Spec : Prop :=
  ∀ n, P9834754464237061105.a n = A060192 n

end A060192

/-! ## A060192.P16078792046186397781

`A061898(A060191(n))`
-/

namespace A060192.P16078792046186397781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061898 (A060191 n).toNat

end

end A060192.P16078792046186397781

namespace A060192

/-- `A061898(A060191(n))` -/
def P16078792046186397781.Spec : Prop :=
  ∀ n, P16078792046186397781.a n = A060192 n

end A060192

/-! ## A060192.P2312894140214692983

`A295642(A370727(A109613(n)+n+1))`
-/

namespace A060192.P2312894140214692983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295642 (A370727 (A109613 n + (n + 1 : ℤ)).toNat).toNat

end

end A060192.P2312894140214692983

namespace A060192

/-- `A295642(A370727(A109613(n)+n+1))` -/
def P2312894140214692983.Spec : Prop :=
  ∀ n, P2312894140214692983.a n = A060192 n

end A060192

/-! ## A060192.P4296660603788023397

`A118306(A000040(A007310(n+1)-n))`
-/

namespace A060192.P4296660603788023397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118306 (A000040 (A007310 (n + 1) - (n : ℤ)).toNat).toNat

end

end A060192.P4296660603788023397

namespace A060192

/-- `A118306(A000040(A007310(n+1)-n))` -/
def P4296660603788023397.Spec : Prop :=
  ∀ n, P4296660603788023397.a n = A060192 n

end A060192

/-! ## A060192.P14813665449466052862

`A033302(A060191(n+1))`
-/

namespace A060192.P14813665449466052862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033302 (A060191 (n + 1)).toNat

end

end A060192.P14813665449466052862

namespace A060192

/-- `A033302(A060191(n+1))` -/
def P14813665449466052862.Spec : Prop :=
  ∀ n, P14813665449466052862.a n = A060192 n

end A060192

/-! ## A060192.P5245567027492822143

`A103889(A055670(A133256(A103889(2*n+1))))`
-/

namespace A060192.P5245567027492822143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (A055670 (A133256 (A103889 (2 * n + 1)).toNat).toNat).toNat

end

end A060192.P5245567027492822143

namespace A060192

/-- `A103889(A055670(A133256(A103889(2*n+1))))` -/
def P5245567027492822143.Spec : Prop :=
  ∀ n, P5245567027492822143.a n = A060192 n

end A060192

/-!
# A060193: Partial products of A060191.

The programs for A060193, there is no canonical definition to state claims against.
-/

/-! ## A060193.P1145350237627634477

`∏[A060191(n)]`
-/

namespace A060193.P1145350237627634477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060193.P1145350237627634477

/-! ## A060193.P1680450413450788578

`∏[p?[A026098(2*n+1)]]`
-/

namespace A060193.P1680450413450788578
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026098 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060193.P1680450413450788578

/-! ## A060193.P92529810397303045

`∏[p?[A077320(2*n+1)]]`
-/

namespace A060193.P92529810397303045
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077320 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060193.P92529810397303045

/-! ## A060193.P13561300128583439909

`∏[p?[A083173(2*n+1)]]`
-/

namespace A060193.P13561300128583439909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083173 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060193.P13561300128583439909

/-! ## A060193.P1499095363631798690

`∏[p?[A272214(2*n+1)]]`
-/

namespace A060193.P1499095363631798690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272214 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060193.P1499095363631798690

/-!
# A060194: Partial products of A060192.

The programs for A060194, there is no canonical definition to state claims against.
-/

/-! ## A060194.P15477129335965076226

`∏[A060192(n)]`
-/

namespace A060194.P15477129335965076226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060194.P15477129335965076226

/-! ## A060194.P9725279887406182091

`∏[A000040(record[or(2, n)])]`
-/

namespace A060194.P9725279887406182091
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060194.P9725279887406182091

/-! ## A060194.P13984390211450186435

`∏[A000040(record[xor(2, n)])]`
-/

namespace A060194.P13984390211450186435
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060194.P13984390211450186435

/-! ## A060194.P13993626342046837816

`∏[A216886(record[xor(2, n)])]`
-/

namespace A060194.P13993626342046837816
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216886 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060194.P13993626342046837816

/-! ## A060194.P1585168588922366021

`∏[p?[A026098(2*(n+1))]]`
-/

namespace A060194.P1585168588922366021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026098 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060194.P1585168588922366021

/-!
# A060195: a(n) = 8^(n-1)*(2^n - 1).

The programs for A060195, the canonical program `A060195.P3689866117997531892` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060195 has offset 1).

The definition of A060195 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n*(2^(n+1)-1)` (program `A060195.P3689866117997531892`, by `A060195.P3689866117997531892.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060195.P18152492721490802325

`ogf(1/(1-24x+128x^2))`
-/

namespace A060195.P18152492721490802325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -24, 128] n

end

end A060195.P18152492721490802325

namespace A060195

/-- `ogf(1/(1-24x+128x^2))` -/
def P18152492721490802325.Spec : Prop :=
  ∀ n, P18152492721490802325.a n = A060195 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18152492721490802325.correct : P18152492721490802325.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060195, Nat.add_sub_cancel, A060195.P18152492721490802325.a, A060195.P3689866117997531892.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060195

/-! ## A060195.P3689866117997531892

`8^n*(2^(n+1)-1)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060195

/-- `8^n*(2^(n+1)-1)` -/
def P3689866117997531892.Spec : Prop :=
  ∀ n, P3689866117997531892.a n = A060195 (n + 1)

theorem P3689866117997531892.correct : P3689866117997531892.Spec := by
  intro n
  simp only [A060195, Nat.add_sub_cancel]

end A060195

/-! ## A060195.P8506901811738208791

`24*a(n-1)-128*a(n-2)` with `a(0)=1, a(1)=24`
-/

namespace A060195.P8506901811738208791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  24 * a (n - 1) - 128 * a (n - 2)

end

end A060195.P8506901811738208791

namespace A060195

/-- `24*a(n-1)-128*a(n-2)` -/
def P8506901811738208791.Spec : Prop :=
  ∀ n, P8506901811738208791.a n = A060195 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8506901811738208791.correct : P8506901811738208791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A060195, Nat.add_sub_cancel, A060195.P8506901811738208791.a, A060195.P3689866117997531892.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A060195, Nat.add_sub_cancel, A060195.P8506901811738208791.a, A060195.P3689866117997531892.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060195

/-! ## A060195.P1958175712173427773

`lcm(8^n, ∑[2^n])`
-/

namespace A060195.P1958175712173427773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (8 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060195.P1958175712173427773

namespace A060195

/-- `lcm(8^n, ∑[2^n])` -/
def P1958175712173427773.Spec : Prop :=
  ∀ n, (P1958175712173427773.a n : ℤ) = A060195 (n + 1)

end A060195

/-! ## A060195.P11842286618912526006

`∑{#}[n, 2^(4*n-#)]`
-/

namespace A060195.P11842286618912526006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℚ) ^ ((4 * n : ℤ) - (k : ℤ) : ℤ)

end

end A060195.P11842286618912526006

namespace A060195

/-- `∑{#}[n, 2^(4*n-#)]` -/
def P11842286618912526006.Spec : Prop :=
  ∀ n, P11842286618912526006.a n = (A060195 (n + 1) : ℚ)

end A060195

/-! ## A060195.P7770721832115926359

`8^n*or(1, ∑[2^n])`
-/

namespace A060195.P7770721832115926359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n * Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060195.P7770721832115926359

namespace A060195

/-- `8^n*or(1, ∑[2^n])` -/
def P7770721832115926359.Spec : Prop :=
  ∀ n, (P7770721832115926359.a n : ℤ) = A060195 (n + 1)

end A060195

/-! ## A060195.P11172099037721913725

`A091143(2*n)`
-/

namespace A060195.P11172099037721913725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091143 (2 * n)

end

end A060195.P11172099037721913725

namespace A060195

/-- `A091143(2*n)` -/
def P11172099037721913725.Spec : Prop :=
  ∀ n, P11172099037721913725.a n = A060195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11172099037721913725.correct : P11172099037721913725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060195] [A060195.P11172099037721913725.a, A060195.P3689866117997531892.a] [A091143, A091143.P15692410574933453105.a]

end A060195

/-! ## A060195.P14845140718493585566

`A013776(n)-8^n`
-/

namespace A060195.P14845140718493585566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013776 n - (8 ^ n : ℤ)

end

end A060195.P14845140718493585566

namespace A060195

/-- `A013776(n)-8^n` -/
def P14845140718493585566.Spec : Prop :=
  ∀ n, P14845140718493585566.a n = A060195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14845140718493585566.correct : P14845140718493585566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060195] [A060195.P14845140718493585566.a, A060195.P3689866117997531892.a] [A013776, A013776.P14588626366756344851.a]

end A060195

/-! ## A060195.P10759101644793960284

`(A036563(n+2)+1)*8^n/2`
-/

namespace A060195.P10759101644793960284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A036563 (n + 2) + 1) * (8 ^ n : ℤ) : ℚ) / 2

end

end A060195.P10759101644793960284

namespace A060195

/-- `(A036563(n+2)+1)*8^n/2` -/
def P10759101644793960284.Spec : Prop :=
  ∀ n, P10759101644793960284.a n = (A060195 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10759101644793960284.correct : P10759101644793960284.Spec := by
  intro n
  simp only [A060195, Nat.add_sub_cancel, A060195.P10759101644793960284.a, A060195.P3689866117997531892.a, A036563, A036563.P16747850807333830855.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060195

/-! ## A060195.P17011273864910365280

`record[A000079(n)*A287470(n)]`
-/

namespace A060195.P17011273864910365280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A287470 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060195.P17011273864910365280

namespace A060195

/-- `record[A000079(n)*A287470(n)]` -/
def P17011273864910365280.Spec : Prop :=
  ∀ n, P17011273864910365280.a n = A060195 (n + 1)

end A060195

/-!
# A060197: Start at n, repeatedly apply pi(x) until reach 0; a(n) = number of steps to reach 0.

The programs for A060197, the canonical program `A060197.P3378896105221396837` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060197 has offset 1).

The definition of A060197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060197.P3378896105221396837

`a(∑[∑{e}[n+1, #]!%2]-2)+1` with `a(0)=2`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A060197

/-- `a(∑[∑{e}[n+1, #]!%2]-2)+1` -/
def P3378896105221396837.Spec : Prop :=
  ∀ n, (P3378896105221396837.a n : ℤ) = A060197 (n + 1)

theorem P3378896105221396837.correct : P3378896105221396837.Spec := by
  intro n
  simp only [A060197, Nat.add_sub_cancel]

end A060197

/-! ## A060197.P15639551228770619894

`a(∑[∑{p}[n+1, val(#, n+1)]]-1)+1` with `a(0)=2`
-/

namespace A060197.P15639551228770619894
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1

end

end A060197.P15639551228770619894

namespace A060197

/-- `a(∑[∑{p}[n+1, val(#, n+1)]]-1)+1` -/
def P15639551228770619894.Spec : Prop :=
  ∀ n, (P15639551228770619894.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P16111509856739372995

`a(∑[∑{p}[n+1, C(#, n+1)]]-1)+1` with `a(0)=2`
-/

namespace A060197.P16111509856739372995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1

end

end A060197.P16111509856739372995

namespace A060197

/-- `a(∑[∑{p}[n+1, C(#, n+1)]]-1)+1` -/
def P16111509856739372995.Spec : Prop :=
  ∀ n, (P16111509856739372995.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P2826048874120853978

`a(∑[∑{p}[n+1, floor(#/(n+1))]]-1)+1` with `a(0)=2`
-/

namespace A060197.P2826048874120853978
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ⌊(p : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat + 1

end

end A060197.P2826048874120853978

namespace A060197

/-- `a(∑[∑{p}[n+1, floor(#/(n+1))]]-1)+1` -/
def P2826048874120853978.Spec : Prop :=
  ∀ n, (P2826048874120853978.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P6204995169260848937

`a(∑[round(∑{p}[n+1, (#/(n+1))²])]-1)+1` with `a(0)=2`
-/

namespace A060197.P6204995169260848937
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f2 n), ((p : ℚ) / (n + 1 : ℚ)) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat + 1

end

end A060197.P6204995169260848937

namespace A060197

/-- `a(∑[round(∑{p}[n+1, (#/(n+1))²])]-1)+1` -/
def P6204995169260848937.Spec : Prop :=
  ∀ n, (P6204995169260848937.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P12637568387033273311

`A071578(1+n)+2`
-/

namespace A060197.P12637568387033273311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071578 (1 + n) + 2

end

end A060197.P12637568387033273311

namespace A060197

/-- `A071578(1+n)+2` -/
def P12637568387033273311.Spec : Prop :=
  ∀ n, P12637568387033273311.a n = A060197 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12637568387033273311.correct : P12637568387033273311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060197] [A060197.P12637568387033273311.a, A060197.P3378896105221396837.f2, A060197.P3378896105221396837.f1, A060197.P3378896105221396837.a] [A071578, A071578.P14197670125788474709.a]

end A060197

/-! ## A060197.P159575761112915580

`1+a(A033270(n+1))` with `a(0)=2`
-/

namespace A060197.P159575761112915580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  1 + a (A033270 (n + 1)).toNat

end

end A060197.P159575761112915580

namespace A060197

/-- `1+a(A033270(n+1))` -/
def P159575761112915580.Spec : Prop :=
  ∀ n, (P159575761112915580.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P8754239213270618731

`∑[char[A007097(n)-1]]+1`
-/

namespace A060197.P8754239213270618731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007097 n - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A060197.P8754239213270618731

namespace A060197

/-- `∑[char[A007097(n)-1]]+1` -/
def P8754239213270618731.Spec : Prop :=
  ∀ n, (P8754239213270618731.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P13301262701088050606

`∑[C(2, A109129(n+1)+1)]`
-/

namespace A060197.P13301262701088050606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A109129 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060197.P13301262701088050606

namespace A060197

/-- `∑[C(2, A109129(n+1)+1)]` -/
def P13301262701088050606.Spec : Prop :=
  ∀ n, (P13301262701088050606.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P10925023285509062475

`1+a(A000720(n+1)-1)` with `a(0)=2`
-/

namespace A060197.P10925023285509062475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  1 + a (A000720 (n + 1) - 1).toNat

end

end A060197.P10925023285509062475

namespace A060197

/-- `1+a(A000720(n+1)-1)` -/
def P10925023285509062475.Spec : Prop :=
  ∀ n, (P10925023285509062475.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P5114514169001189190

`a(n-A062298(n+1))+1` with `a(0)=2`
-/

namespace A060197.P5114514169001189190
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a ((n : ℤ) - A062298 (n + 1)).toNat + 1

end

end A060197.P5114514169001189190

namespace A060197

/-- `a(n-A062298(n+1))+1` -/
def P5114514169001189190.Spec : Prop :=
  ∀ n, (P5114514169001189190.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P6572864594878448472

`max(A082090(n+1), a(n-1))` with `a(0)=2`
-/

namespace A060197.P6572864594878448472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  max (A082090 (n + 1)) (a (n - 1))

end

end A060197.P6572864594878448472

namespace A060197

/-- `max(A082090(n+1), a(n-1))` -/
def P6572864594878448472.Spec : Prop :=
  ∀ n, P6572864594878448472.a n = A060197 (n + 1)

end A060197

/-! ## A060197.P3477260673458722277

`a(∑[A080545(n+1)]-1)+1` with `a(0)=2`
-/

namespace A060197.P3477260673458722277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080545 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat + 1

end

end A060197.P3477260673458722277

namespace A060197

/-- `a(∑[A080545(n+1)]-1)+1` -/
def P3477260673458722277.Spec : Prop :=
  ∀ n, (P3477260673458722277.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P15179999868965026473

`a(∑[char[A000040(n+2)-1]])+1` with `a(0)=2`
-/

namespace A060197.P15179999868965026473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A060197.P15179999868965026473

namespace A060197

/-- `a(∑[char[A000040(n+2)-1]])+1` -/
def P15179999868965026473.Spec : Prop :=
  ∀ n, (P15179999868965026473.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P11127311685585130943

`a(∑[char[A020639(n+2)-1]]-1)+1` with `a(0)=2`
-/

namespace A060197.P11127311685585130943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1

end

end A060197.P11127311685585130943

namespace A060197

/-- `a(∑[char[A020639(n+2)-1]]-1)+1` -/
def P11127311685585130943.Spec : Prop :=
  ∀ n, (P11127311685585130943.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P4183769160076726534

`a(∑[char[A006530(2*(n+1))-1]]-1)+1` with `a(0)=2`
-/

namespace A060197.P4183769160076726534
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1)) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1

end

end A060197.P4183769160076726534

namespace A060197

/-- `a(∑[char[A006530(2*(n+1))-1]]-1)+1` -/
def P4183769160076726534.Spec : Prop :=
  ∀ n, (P4183769160076726534.a n : ℤ) = A060197 (n + 1)

end A060197

/-! ## A060197.P8038905391251333671

`A071578(A006450(n+1))`
-/

namespace A060197.P8038905391251333671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071578 (A006450 (n + 1)).toNat

end

end A060197.P8038905391251333671

namespace A060197

/-- `A071578(A006450(n+1))` -/
def P8038905391251333671.Spec : Prop :=
  ∀ n, P8038905391251333671.a n = A060197 (n + 1)

end A060197

/-!
# A060199: Number of primes between n^3 and (n+1)^3.

The programs for A060199, the canonical program `A060199.P5370723851310340854` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060199 has offset 0).

The definition of A060199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 529 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060199.P5370723851310340854

`Δ[A038098(floor(sqrt(n²+1)))]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060199

/-- `Δ[A038098(floor(sqrt(n²+1)))]` -/
def P5370723851310340854.Spec : Prop :=
  ∀ n, P5370723851310340854.a n = A060199 n

theorem P5370723851310340854.correct : P5370723851310340854.Spec := by
  intro n
  simp only [A060199]

end A060199

/-! ## A060199.P16350432548755522864

`Δ[A038098(A028310(n))%A158592(n)]`
-/

namespace A060199.P16350432548755522864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038098 (A028310 n).toNat) (A158592 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060199.P16350432548755522864

namespace A060199

/-- `Δ[A038098(A028310(n))%A158592(n)]` -/
def P16350432548755522864.Spec : Prop :=
  ∀ n, P16350432548755522864.a n = A060199 n

end A060199

/-! ## A060199.P10382639615380197584

`A038098(n+1)-A038098(A028310(n))`
-/

namespace A060199.P10382639615380197584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (n + 1) - A038098 (A028310 n).toNat

end

end A060199.P10382639615380197584

namespace A060199

/-- `A038098(n+1)-A038098(A028310(n))` -/
def P10382639615380197584.Spec : Prop :=
  ∀ n, P10382639615380197584.a n = A060199 n

end A060199

/-! ## A060199.P15923644237489873761

`A038098(n+1)-A038098(A065033(2*n))`
-/

namespace A060199.P15923644237489873761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (n + 1) - A038098 (A065033 (2 * n)).toNat

end

end A060199.P15923644237489873761

namespace A060199

/-- `A038098(n+1)-A038098(A065033(2*n))` -/
def P15923644237489873761.Spec : Prop :=
  ∀ n, P15923644237489873761.a n = A060199 n

end A060199

/-! ## A060199.P8190335386913679145

`A038098(n+1)-A038098(A000007(n)+n)`
-/

namespace A060199.P8190335386913679145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (n + 1) - A038098 (A000007 n + (n : ℤ)).toNat

end

end A060199.P8190335386913679145

namespace A060199

/-- `A038098(n+1)-A038098(A000007(n)+n)` -/
def P8190335386913679145.Spec : Prop :=
  ∀ n, P8190335386913679145.a n = A060199 n

end A060199

/-! ## A060199.P1048093656340692838

`A014085(n)+Δ[A079648(n)]`
-/

namespace A060199.P1048093656340692838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 n + (f1 (n + 1) - f1 n)

end

end A060199.P1048093656340692838

namespace A060199

/-- `A014085(n)+Δ[A079648(n)]` -/
def P1048093656340692838.Spec : Prop :=
  ∀ n, P1048093656340692838.a n = A060199 n

end A060199

