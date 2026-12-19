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
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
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
import Seq.B001.C015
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
import Seq.B003.C003
import Seq.B003.C004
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A080000: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,1,2}.

The programs for A080000, the canonical program `A080000.P18023823250209715559` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080000 has offset 0).

The definition of A080000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080000.P5751524190174170297

`ogf((1-x^5)/(1-x-2x^5+x^6-x^7+x^10))`
-/

namespace A080000.P5751524190174170297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, -1] [1, -1, 0, 0, 0, -2, 1, -1, 0, 0, 1] n

end

end A080000.P5751524190174170297

namespace A080000

/-- `ogf((1-x^5)/(1-x-2x^5+x^6-x^7+x^10))` -/
def P5751524190174170297.Spec : Prop :=
  ∀ n, P5751524190174170297.a n = A080000 n

/-- Found by the tactic `generating_function`. -/
theorem P5751524190174170297.correct : P5751524190174170297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080000, Nat.add_sub_cancel, A080000.P5751524190174170297.a, A080000.P18023823250209715559.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080000

/-! ## A080000.P18023823250209715559

`a(n-1)+2*a(n-5)-a(n-6)+a(n-7)-a(n-10)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=2, a(6)=3, a(7)=5, a(8)=7, a(9)=9`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080000

/-- `a(n-1)+2*a(n-5)-a(n-6)+a(n-7)-a(n-10)` -/
def P18023823250209715559.Spec : Prop :=
  ∀ n, P18023823250209715559.a n = A080000 n

theorem P18023823250209715559.correct : P18023823250209715559.Spec := by
  intro n
  simp only [A080000]

end A080000

/-!
# A080001: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,0,2}.

The programs for A080001, the canonical program `A080001.P15140016223186763828` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080001 has offset 0).

The definition of A080001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080001.P15226922591998491610

`ogf((1-x^5)/(1-x^3-x^4-2x^5+x^9+x^10))`
-/

namespace A080001.P15226922591998491610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, -1] [1, 0, 0, -1, -1, -2, 0, 0, 0, 1, 1] n

end

end A080001.P15226922591998491610

namespace A080001

/-- `ogf((1-x^5)/(1-x^3-x^4-2x^5+x^9+x^10))` -/
def P15226922591998491610.Spec : Prop :=
  ∀ n, P15226922591998491610.a n = A080001 n

/-- Found by the tactic `generating_function`. -/
theorem P15226922591998491610.correct : P15226922591998491610.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080001, Nat.add_sub_cancel, A080001.P15226922591998491610.a, A080001.P15140016223186763828.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080001

/-! ## A080001.P15140016223186763828

`a(n-3)+a(n-4)+2*a(n-5)-a(n-9)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=1, a(6)=1, a(7)=2, a(8)=4, a(9)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080001

/-- `a(n-3)+a(n-4)+2*a(n-5)-a(n-9)-a(n-10)` -/
def P15140016223186763828.Spec : Prop :=
  ∀ n, P15140016223186763828.a n = A080001 n

theorem P15140016223186763828.correct : P15140016223186763828.Spec := by
  intro n
  simp only [A080001]

end A080001

/-!
# A080002: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,0,1}.

The programs for A080002, the canonical program `A080002.P18107956309046411093` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080002 has offset 0).

The definition of A080002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080002.P13048628074499062403

`ogf((1-x^2-x^5)/(1-x^2-x^4-2x^5+x^6+x^7+x^10))`
-/

namespace A080002.P13048628074499062403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 0, 0, -1] [1, 0, -1, 0, -1, -2, 1, 1, 0, 0, 1] n

end

end A080002.P13048628074499062403

namespace A080002

/-- `ogf((1-x^2-x^5)/(1-x^2-x^4-2x^5+x^6+x^7+x^10))` -/
def P13048628074499062403.Spec : Prop :=
  ∀ n, P13048628074499062403.a n = A080002 n

/-- Found by the tactic `generating_function`. -/
theorem P13048628074499062403.correct : P13048628074499062403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080002, Nat.add_sub_cancel, A080002.P13048628074499062403.a, A080002.P18107956309046411093.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080002

/-! ## A080002.P18107956309046411093

`a(n-2)+a(n-4)+2*a(n-5)-a(n-6)-a(n-7)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=1, a(6)=0, a(7)=0, a(8)=1, a(9)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080002

/-- `a(n-2)+a(n-4)+2*a(n-5)-a(n-6)-a(n-7)-a(n-10)` -/
def P18107956309046411093.Spec : Prop :=
  ∀ n, P18107956309046411093.a n = A080002 n

theorem P18107956309046411093.correct : P18107956309046411093.Spec := by
  intro n
  simp only [A080002]

end A080002

/-!
# A080003: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={1,2}.

The programs for A080003, the canonical program `A080003.P6337871385192315652` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080003 has offset 0).

The definition of A080003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080003.P6337871385192315652

`ogf((1-x^3-x^5)/(1-x-x^3-2x^4-2x^5-x^7+x^8+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080003

/-- `ogf((1-x^3-x^5)/(1-x-x^3-2x^4-2x^5-x^7+x^8+x^10))` -/
def P6337871385192315652.Spec : Prop :=
  ∀ n, P6337871385192315652.a n = A080003 n

theorem P6337871385192315652.correct : P6337871385192315652.Spec := by
  intro n
  simp only [A080003]

end A080003

/-! ## A080003.P3526778783146553534

`A372306(A376718(n))`
-/

namespace A080003.P3526778783146553534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372306 (A376718 n).toNat

end

end A080003.P3526778783146553534

namespace A080003

/-- `A372306(A376718(n))` -/
def P3526778783146553534.Spec : Prop :=
  ∀ n, P3526778783146553534.a n = A080003 n

end A080003

/-! ## A080003.P17336265740802069113

`A138530(lcm(6, A124302(n)))`
-/

namespace A080003.P17336265740802069113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138530 (Int.lcm 6 (A124302 n))

end

end A080003.P17336265740802069113

namespace A080003

/-- `A138530(lcm(6, A124302(n)))` -/
def P17336265740802069113.Spec : Prop :=
  ∀ n, P17336265740802069113.a n = A080003 n

end A080003

/-! ## A080003.P10505341030091179982

`A084618(or(2, A005314(n)))`
-/

namespace A080003.P10505341030091179982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084618 (Int.lor 2 (A005314 n)).toNat

end

end A080003.P10505341030091179982

namespace A080003

/-- `A084618(or(2, A005314(n)))` -/
def P10505341030091179982.Spec : Prop :=
  ∀ n, P10505341030091179982.a n = A080003 n

end A080003

/-! ## A080003.P4315363614623626112

`A168258(A246006(n)+A007051(n))`
-/

namespace A080003.P4315363614623626112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168258 (A246006 n + A007051 n).toNat

end

end A080003.P4315363614623626112

namespace A080003

/-- `A168258(A246006(n)+A007051(n))` -/
def P4315363614623626112.Spec : Prop :=
  ∀ n, P4315363614623626112.a n = A080003 n

end A080003

/-!
# A080004: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,2}.

The programs for A080004, the canonical program `A080004.P18378898304654684021` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080004 has offset 0).

The definition of A080004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080004.P18378898304654684021

`ogf((1-x^5)/(1-x-x^3-x^4-4x^5+x^6-x^7+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080004

/-- `ogf((1-x^5)/(1-x-x^3-x^4-4x^5+x^6-x^7+x^9+x^10))` -/
def P18378898304654684021.Spec : Prop :=
  ∀ n, P18378898304654684021.a n = A080004 n

theorem P18378898304654684021.correct : P18378898304654684021.Spec := by
  intro n
  simp only [A080004]

end A080004

/-! ## A080004.P17342444447744793098

`A324078(Δ[Δ[A000571(n+1)]])`
-/

namespace A080004.P17342444447744793098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324078 (f1 (n + 1) - f1 n).toNat

end

end A080004.P17342444447744793098

namespace A080004

/-- `A324078(Δ[Δ[A000571(n+1)]])` -/
def P17342444447744793098.Spec : Prop :=
  ∀ n, P17342444447744793098.a n = A080004 n

end A080004

/-! ## A080004.P322902599434164036

`A000196(xor(A133494(n), A191797(n)))`
-/

namespace A080004.P322902599434164036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.xor (A133494 n) (A191797 n)).toNat

end

end A080004.P322902599434164036

namespace A080004

/-- `A000196(xor(A133494(n), A191797(n)))` -/
def P322902599434164036.Spec : Prop :=
  ∀ n, P322902599434164036.a n = A080004 n

end A080004

/-! ## A080004.P2483433509624146895

`A277143(2*n+1)+A003056(A003080(n))`
-/

namespace A080004.P2483433509624146895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277143 (2 * n + 1) + A003056 (A003080 n).toNat

end

end A080004.P2483433509624146895

namespace A080004

/-- `A277143(2*n+1)+A003056(A003080(n))` -/
def P2483433509624146895.Spec : Prop :=
  ∀ n, P2483433509624146895.a n = A080004 n

end A080004

/-! ## A080004.P5984108630586373793

`A003059(A014137(n))-A344739(2*n+3)`
-/

namespace A080004.P5984108630586373793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A014137 n).toNat - A344739 (2 * n + 3)

end

end A080004.P5984108630586373793

namespace A080004

/-- `A003059(A014137(n))-A344739(2*n+3)` -/
def P5984108630586373793.Spec : Prop :=
  ∀ n, P5984108630586373793.a n = A080004 n

end A080004

/-!
# A080005: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,1}.

The programs for A080005, the canonical program `A080005.P16452064148169938463` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080005 has offset 0).

The definition of A080005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080005.P16452064148169938463

`ogf((1-x^2-x^5)/(1-x-x^2-x^4-x^5+2x^6-x^8+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080005

/-- `ogf((1-x^2-x^5)/(1-x-x^2-x^4-x^5+2x^6-x^8+x^10))` -/
def P16452064148169938463.Spec : Prop :=
  ∀ n, P16452064148169938463.a n = A080005 n

theorem P16452064148169938463.correct : P16452064148169938463.Spec := by
  intro n
  simp only [A080005]

end A080005

/-! ## A080005.P12587058617355971931

`A135304(A003242(n+1))`
-/

namespace A080005.P12587058617355971931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135304 (A003242 (n + 1)).toNat

end

end A080005.P12587058617355971931

namespace A080005

/-- `A135304(A003242(n+1))` -/
def P12587058617355971931.Spec : Prop :=
  ∀ n, P12587058617355971931.a n = A080005 n

end A080005

/-! ## A080005.P16390977509357003901

`A320456(A274162(n))+A238591(n+1)`
-/

namespace A080005.P16390977509357003901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320456 (A274162 n).toNat + A238591 (n + 1)

end

end A080005.P16390977509357003901

namespace A080005

/-- `A320456(A274162(n))+A238591(n+1)` -/
def P16390977509357003901.Spec : Prop :=
  ∀ n, P16390977509357003901.a n = A080005 n

end A080005

/-! ## A080005.P1931706390239301878

`or(A003056(A024500(n+1)), A024503(n))`
-/

namespace A080005.P1931706390239301878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003056 (A024500 (n + 1)).toNat) (A024503 n)

end

end A080005.P1931706390239301878

namespace A080005

/-- `or(A003056(A024500(n+1)), A024503(n))` -/
def P1931706390239301878.Spec : Prop :=
  ∀ n, P1931706390239301878.a n = A080005 n

end A080005

/-! ## A080005.P13397743376886864985

`or(A003056(A268619(n+1)), A054923(n))`
-/

namespace A080005.P13397743376886864985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003056 (A268619 (n + 1)).toNat) (A054923 n)

end

end A080005.P13397743376886864985

namespace A080005

/-- `or(A003056(A268619(n+1)), A054923(n))` -/
def P13397743376886864985.Spec : Prop :=
  ∀ n, P13397743376886864985.a n = A080005 n

end A080005

/-!
# A080006: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={0,2}.

The programs for A080006, the canonical program `A080006.P11224927821751101779` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080006 has offset 0).

The definition of A080006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080006.P11224927821751101779

`ogf((1-x^3-x^5)/(1-x^2-2x^3-2x^4-3x^5-x^6+x^8+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080006

/-- `ogf((1-x^3-x^5)/(1-x^2-2x^3-2x^4-3x^5-x^6+x^8+x^9+x^10))` -/
def P11224927821751101779.Spec : Prop :=
  ∀ n, P11224927821751101779.a n = A080006 n

theorem P11224927821751101779.correct : P11224927821751101779.Spec := by
  intro n
  simp only [A080006]

end A080006

/-! ## A080006.P7349592054561506232

`A339418(n)+A248333(A000031(n))`
-/

namespace A080006.P7349592054561506232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339418 n + A248333 (A000031 n).toNat

end

end A080006.P7349592054561506232

namespace A080006

/-- `A339418(n)+A248333(A000031(n))` -/
def P7349592054561506232.Spec : Prop :=
  ∀ n, P7349592054561506232.a n = A080006 n

end A080006

/-! ## A080006.P9621392884624448550

`A121649(n)-A003982(A001868(n))`
-/

namespace A080006.P9621392884624448550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121649 n - A003982 (A001868 n).toNat

end

end A080006.P9621392884624448550

namespace A080006

/-- `A121649(n)-A003982(A001868(n))` -/
def P9621392884624448550.Spec : Prop :=
  ∀ n, P9621392884624448550.a n = A080006 n

end A080006

/-! ## A080006.P9547041593689055785

`A121649(n)-A090418(A028859(n))`
-/

namespace A080006.P9547041593689055785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121649 n - A090418 (A028859 n).toNat

end

end A080006.P9547041593689055785

namespace A080006

/-- `A121649(n)-A090418(A028859(n))` -/
def P9547041593689055785.Spec : Prop :=
  ∀ n, P9547041593689055785.a n = A080006 n

end A080006

/-! ## A080006.P6747249360301665541

`A120401(A118658(n))-A103221(n)`
-/

namespace A080006.P6747249360301665541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120401 (A118658 n).toNat - A103221 n

end

end A080006.P6747249360301665541

namespace A080006

/-- `A120401(A118658(n))-A103221(n)` -/
def P6747249360301665541.Spec : Prop :=
  ∀ n, P6747249360301665541.a n = A080006 n

end A080006

/-!
# A080007: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={0,1}.

The programs for A080007, the canonical program `A080007.P9056106986689513921` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080007 has offset 0).

The definition of A080007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080007.P9056106986689513921

`ogf((1-x^2-x^3-x^5)/(1-x^2-2x^3-2x^4-4x^5+2x^7+x^8+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080007

/-- `ogf((1-x^2-x^3-x^5)/(1-x^2-2x^3-2x^4-4x^5+2x^7+x^8+x^10))` -/
def P9056106986689513921.Spec : Prop :=
  ∀ n, P9056106986689513921.a n = A080007 n

theorem P9056106986689513921.correct : P9056106986689513921.Spec := by
  intro n
  simp only [A080007]

end A080007

/-! ## A080007.P16431909450954310679

`A227413(A000975(n+1))%A005145(A128014(n))`
-/

namespace A080007.P16431909450954310679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A227413 (A000975 (n + 1)).toNat) (A005145 (A128014 n).toNat)

end

end A080007.P16431909450954310679

namespace A080007

/-- `A227413(A000975(n+1))%A005145(A128014(n))` -/
def P16431909450954310679.Spec : Prop :=
  ∀ n, P16431909450954310679.a n = A080007 n

end A080007

/-!
# A080008: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1,0}.

The programs for A080008, the canonical program `A080008.P13484891512842501498` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080008 has offset 0).

The definition of A080008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080008.P13484891512842501498

`ogf((1-x^2-x^5)/(1-x^2-x^3-2x^4-2x^5+x^7+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080008

/-- `ogf((1-x^2-x^5)/(1-x^2-x^3-2x^4-2x^5+x^7+x^9+x^10))` -/
def P13484891512842501498.Spec : Prop :=
  ∀ n, P13484891512842501498.a n = A080008 n

theorem P13484891512842501498.correct : P13484891512842501498.Spec := by
  intro n
  simp only [A080008]

end A080008

/-!
# A080009: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={2}.

The programs for A080009, the canonical program `A080009.P638262160092477094` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080009 has offset 0).

The definition of A080009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080009.P638262160092477094

`ogf((1-x^3-x^5)/(1-x-x^2-2x^3-3x^4-5x^5-x^7+x^8+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080009

/-- `ogf((1-x^3-x^5)/(1-x-x^2-2x^3-3x^4-5x^5-x^7+x^8+x^9+x^10))` -/
def P638262160092477094.Spec : Prop :=
  ∀ n, P638262160092477094.a n = A080009 n

theorem P638262160092477094.correct : P638262160092477094.Spec := by
  intro n
  simp only [A080009]

end A080009

/-! ## A080009.P9834150353626390593

`A002478(n)-A003285(A000142(n))`
-/

namespace A080009.P9834150353626390593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002478 n - A003285 (A000142 n).toNat

end

end A080009.P9834150353626390593

namespace A080009

/-- `A002478(n)-A003285(A000142(n))` -/
def P9834150353626390593.Spec : Prop :=
  ∀ n, P9834150353626390593.a n = A080009 n

end A080009

/-! ## A080009.P3628715695606677288

`A002478(n)-A003285(A154655(n))`
-/

namespace A080009.P3628715695606677288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002478 n - A003285 (A154655 n).toNat

end

end A080009.P3628715695606677288

namespace A080009

/-- `A002478(n)-A003285(A154655(n))` -/
def P3628715695606677288.Spec : Prop :=
  ∀ n, P3628715695606677288.a n = A080009 n

end A080009

/-! ## A080009.P13717751276722751956

`A132118(A176334(n*A135225(n)))`
-/

namespace A080009.P13717751276722751956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132118 (A176334 ((n : ℤ) * A135225 n).toNat).toNat

end

end A080009.P13717751276722751956

namespace A080009

/-- `A132118(A176334(n*A135225(n)))` -/
def P13717751276722751956.Spec : Prop :=
  ∀ n, P13717751276722751956.a n = A080009 n

end A080009

/-!
# A080010: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={1}.

The programs for A080010, the canonical program `A080010.P10940710512433044148` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080010 has offset 0).

The definition of A080010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080010.P10940710512433044148

`ogf((1-x^2-x^3-x^5)/(1-x-x^2-2x^3-3x^4-3x^5+2x^6+x^7+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080010

/-- `ogf((1-x^2-x^3-x^5)/(1-x-x^2-2x^3-3x^4-3x^5+2x^6+x^7+x^10))` -/
def P10940710512433044148.Spec : Prop :=
  ∀ n, P10940710512433044148.a n = A080010 n

theorem P10940710512433044148.correct : P10940710512433044148.Spec := by
  intro n
  simp only [A080010]

end A080010

/-! ## A080010.P5161658418280701075

`A221917(A006211(n+1))+A002799(n)`
-/

namespace A080010.P5161658418280701075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221917 (A006211 (n + 1)).toNat + A002799 n

end

end A080010.P5161658418280701075

namespace A080010

/-- `A221917(A006211(n+1))+A002799(n)` -/
def P5161658418280701075.Spec : Prop :=
  ∀ n, P5161658418280701075.a n = A080010 n

end A080010

/-!
# A080011: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={-1}.

The programs for A080011, the canonical program `A080011.P12443548039785209651` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080011 has offset 0).

The definition of A080011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080011.P12443548039785209651

`ogf((1-x^2-x^5)/(1-x-x^2-x^3-2x^4-3x^5+x^6-x^8+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080011

/-- `ogf((1-x^2-x^5)/(1-x-x^2-x^3-2x^4-3x^5+x^6-x^8+x^9+x^10))` -/
def P12443548039785209651.Spec : Prop :=
  ∀ n, P12443548039785209651.a n = A080011 n

theorem P12443548039785209651.correct : P12443548039785209651.Spec := by
  intro n
  simp only [A080011]

end A080011

/-! ## A080011.P7561102261634569127

`or(∑{e}[n+1, #], A229791(A004148(n)))`
-/

namespace A080011.P7561102261634569127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A229791 (A004148 n).toNat)

end

end A080011.P7561102261634569127

namespace A080011

/-- `or(∑{e}[n+1, #], A229791(A004148(n)))` -/
def P7561102261634569127.Spec : Prop :=
  ∀ n, P7561102261634569127.a n = A080011 n

end A080011

/-! ## A080011.P16670071590892143249

`A276581(A080005(n)*A292553(n))`
-/

namespace A080011.P16670071590892143249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A080005 n * A292553 n).toNat

end

end A080011.P16670071590892143249

namespace A080011

/-- `A276581(A080005(n)*A292553(n))` -/
def P16670071590892143249.Spec : Prop :=
  ∀ n, P16670071590892143249.a n = A080011 n

end A080011

/-! ## A080011.P13980597136873768244

`A003986(or(A033321(n), A181768(n)))`
-/

namespace A080011.P13980597136873768244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 (Int.lor (A033321 n) (A181768 n)).toNat

end

end A080011.P13980597136873768244

namespace A080011

/-- `A003986(or(A033321(n), A181768(n)))` -/
def P13980597136873768244.Spec : Prop :=
  ∀ n, P13980597136873768244.a n = A080011 n

end A080011

/-! ## A080011.P7791279111117530992

`or(A001222(A216494(n)), A079991(n))`
-/

namespace A080011.P7791279111117530992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A216494 n).toNat) (A079991 n)

end

end A080011.P7791279111117530992

namespace A080011

/-- `or(A001222(A216494(n)), A079991(n))` -/
def P7791279111117530992.Spec : Prop :=
  ∀ n, P7791279111117530992.a n = A080011 n

end A080011

/-!
# A080012: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=3, I={0}.

The programs for A080012, the canonical program `A080012.P3099548300045805580` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080012 has offset 0).

The definition of A080012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080012.P3099548300045805580

`ogf((1-x^2-x^3-x^5)/(1-2x^2-3x^3-4x^4-5x^5-x^6+2x^7+x^8+x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080012

/-- `ogf((1-x^2-x^3-x^5)/(1-2x^2-3x^3-4x^4-5x^5-x^6+2x^7+x^8+x^9+x^10))` -/
def P3099548300045805580.Spec : Prop :=
  ∀ n, P3099548300045805580.a n = A080012 n

theorem P3099548300045805580.correct : P3099548300045805580.Spec := by
  intro n
  simp only [A080012]

end A080012

/-!
# A080013: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=2, I={0,1}.

The programs for A080013, the canonical program `A080013.P14681329481030823303` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080013 has offset 0).

The definition of A080013 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080013.P3549534075524851418

`ogf((1-x^2)/(1-x^2-x^3-x^4+x^6))`
-/

namespace A080013.P3549534075524851418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, 0, -1, -1, -1, 0, 1] n

end

end A080013.P3549534075524851418

namespace A080013

/-- `ogf((1-x^2)/(1-x^2-x^3-x^4+x^6))` -/
def P3549534075524851418.Spec : Prop :=
  ∀ n, P3549534075524851418.a n = A080013 n

/-- Found by the tactic `generating_function`. -/
theorem P3549534075524851418.correct : P3549534075524851418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080013, Nat.add_sub_cancel, A080013.P3549534075524851418.a, A080013.P14681329481030823303.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080013

/-! ## A080013.P14681329481030823303

`a(n-2)+a(n-3)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080013

/-- `a(n-2)+a(n-3)+a(n-4)-a(n-6)` -/
def P14681329481030823303.Spec : Prop :=
  ∀ n, P14681329481030823303.a n = A080013 n

theorem P14681329481030823303.correct : P14681329481030823303.Spec := by
  intro n
  simp only [A080013]

end A080013

/-! ## A080013.P17564675228294552325

`A143438(n+4)-A143438(n+1)-A143438(n+2)`
-/

namespace A080013.P17564675228294552325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143438 (n + 4) - A143438 (n + 1) - A143438 (n + 2)

end

end A080013.P17564675228294552325

namespace A080013

/-- `A143438(n+4)-A143438(n+1)-A143438(n+2)` -/
def P17564675228294552325.Spec : Prop :=
  ∀ n, P17564675228294552325.a n = A080013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17564675228294552325.correct : P17564675228294552325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080013] [A080013.P17564675228294552325.a, A080013.P14681329481030823303.a] [A143438, A143438.P11754367932249617540.a]

end A080013

/-! ## A080013.P3263626873083638231

`Δ[Δ[A200661(n+5)]-A200661(n+2)]`
-/

namespace A080013.P3263626873083638231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200661 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A200661 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080013.P3263626873083638231

namespace A080013

/-- `Δ[Δ[A200661(n+5)]-A200661(n+2)]` -/
def P3263626873083638231.Spec : Prop :=
  ∀ n, P3263626873083638231.a n = A080013 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3263626873083638231.correct : P3263626873083638231.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080013] [A080013.P3263626873083638231.f2, A080013.P3263626873083638231.f1, A080013.P3263626873083638231.a, A080013.P14681329481030823303.a] [A200661, A200661.P8723582164782986320.a]

end A080013

/-! ## A080013.P18096822018136027144

`A264550(∑[n-2]+4)`
-/

namespace A080013.P18096822018136027144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264550 (∑ j ∈ Finset.range (n + 1), f1 j + 4).toNat

end

end A080013.P18096822018136027144

namespace A080013

/-- `A264550(∑[n-2]+4)` -/
def P18096822018136027144.Spec : Prop :=
  ∀ n, P18096822018136027144.a n = A080013 n

end A080013

/-!
# A080014: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=2, r=2, I={1}.

The programs for A080014, the canonical program `A080014.P14821569151887885535` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080014 has offset 0).

The definition of A080014 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080014.P13565384266611256606

`ogf((1-x^2)/(1-x-x^2-x^3-x^4+x^5+x^6))`
-/

namespace A080014.P13565384266611256606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -1, -1, -1, -1, 1, 1] n

end

end A080014.P13565384266611256606

namespace A080014

/-- `ogf((1-x^2)/(1-x-x^2-x^3-x^4+x^5+x^6))` -/
def P13565384266611256606.Spec : Prop :=
  ∀ n, P13565384266611256606.a n = A080014 n

/-- Found by the tactic `generating_function`. -/
theorem P13565384266611256606.correct : P13565384266611256606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080014, Nat.add_sub_cancel, A080014.P13565384266611256606.a, A080014.P14821569151887885535.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080014

/-! ## A080014.P14821569151887885535

`a(n-1)+a(n-2)+a(n-3)+a(n-4)-a(n-5)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=6, a(5)=10`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080014

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)-a(n-5)-a(n-6)` -/
def P14821569151887885535.Spec : Prop :=
  ∀ n, P14821569151887885535.a n = A080014 n

theorem P14821569151887885535.correct : P14821569151887885535.Spec := by
  intro n
  simp only [A080014]

end A080014

/-! ## A080014.P324720528560127637

`A202304(A024175(n))-A269175(2*(n+1))`
-/

namespace A080014.P324720528560127637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A024175 n).toNat - A269175 (2 * (n + 1))

end

end A080014.P324720528560127637

namespace A080014

/-- `A202304(A024175(n))-A269175(2*(n+1))` -/
def P324720528560127637.Spec : Prop :=
  ∀ n, P324720528560127637.a n = A080014 n

end A080014

/-! ## A080014.P3595339163784940712

`A003984(A294818(n))`
-/

namespace A080014.P3595339163784940712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 (A294818 n).toNat

end

end A080014.P3595339163784940712

namespace A080014

/-- `A003984(A294818(n))` -/
def P3595339163784940712.Spec : Prop :=
  ∀ n, P3595339163784940712.a n = A080014 n

end A080014

/-! ## A080014.P2952121728464345183

`A182113(A351938(n))`
-/

namespace A080014.P2952121728464345183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182113 (A351938 n).toNat

end

end A080014.P2952121728464345183

namespace A080014

/-- `A182113(A351938(n))` -/
def P2952121728464345183.Spec : Prop :=
  ∀ n, P2952121728464345183.a n = A080014 n

end A080014

/-!
# A080015: Expansion of theta_3(q) / theta_3(q^2) in powers of q.

The programs for A080015, there is no canonical definition to state claims against.
-/

/-! ## A080015.P14218656857614540100

`(-1)^n*A210030(n)`
-/

namespace A080015.P14218656857614540100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A210030 n

end

end A080015.P14218656857614540100

/-! ## A080015.P17476518068941882362

`(-1)^C(n, 2)*A080054(n)`
-/

namespace A080015.P17476518068941882362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.choose n 2 * A080054 n

end

end A080015.P17476518068941882362

/-! ## A080015.P1838468173637447716

`A057077(n)*A080054(n)`
-/

namespace A080015.P1838468173637447716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n * A080054 n

end

end A080015.P1838468173637447716

/-! ## A080015.P5472032436847685488

`A087960(n)*A108494(n)`
-/

namespace A080015.P5472032436847685488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n * A108494 n

end

end A080015.P5472032436847685488

/-! ## A080015.P13830261602256929078

`A040000(n)*A245432(n)`
-/

namespace A080015.P13830261602256929078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A245432 n

end

end A080015.P13830261602256929078

/-! ## A080015.P9271969885670149865

`A210030(n)/A033999(n)`
-/

namespace A080015.P9271969885670149865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210030 n : ℚ) / (A033999 n : ℚ)

end

end A080015.P9271969885670149865

/-! ## A080015.P1330963842064202026

`A020639(A001316(n))*A245432(n)`
-/

namespace A080015.P1330963842064202026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001316 n).toNat * A245432 n

end

end A080015.P1330963842064202026

/-! ## A080015.P3712069245958159961

`A210030(n)/A057077(A057077(n)+n)`
-/

namespace A080015.P3712069245958159961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210030 n : ℚ) / (A057077 (A057077 n + (n : ℤ)).toNat : ℚ)

end

end A080015.P3712069245958159961

/-! ## A080015.P9320537283729287335

`A080054(n)/A115671(n)*A245432(n)`
-/

namespace A080015.P9320537283729287335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080054 n : ℚ) / (A115671 n : ℚ) * (A245432 n : ℚ)

end

end A080015.P9320537283729287335

/-! ## A080015.P543671447645050117

`lcm(A057077(n), A108494(n))*A057077(n)`
-/

namespace A080015.P543671447645050117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A057077 n) (A108494 n) : ℤ) * A057077 n

end

end A080015.P543671447645050117

/-! ## A080015.P16488551058620834150

`A057077(n+1)*A108494(n)`
-/

namespace A080015.P16488551058620834150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (n + 1) * A108494 n

end

end A080015.P16488551058620834150

/-! ## A080015.P10092684912797496150

`A245432(n)+A214639(2*n)`
-/

namespace A080015.P10092684912797496150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245432 n + A214639 (2 * n)

end

end A080015.P10092684912797496150

/-! ## A080015.P5048611950456811592

`A245432(n)*A280560(2*n)`
-/

namespace A080015.P5048611950456811592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245432 n * A280560 (2 * n)

end

end A080015.P5048611950456811592

/-! ## A080015.P8278349108748526917

`A210030(n)/A057077(2*n)`
-/

namespace A080015.P8278349108748526917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210030 n : ℚ) / (A057077 (2 * n) : ℚ)

end

end A080015.P8278349108748526917

/-! ## A080015.P10793604145388981072

`A210030(n)/A087960(2*n)`
-/

namespace A080015.P10793604145388981072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210030 n : ℚ) / (A087960 (2 * n) : ℚ)

end

end A080015.P10793604145388981072

/-! ## A080015.P16297325091729988472

`A036453(2*n+1)*A245432(n)`
-/

namespace A080015.P16297325091729988472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (2 * n + 1) * A245432 n

end

end A080015.P16297325091729988472

/-!
# A080016: Numerators of the convergents to the continued fraction of Pi^2/6.

The programs for A080016, there is no canonical definition to state claims against.
-/

/-! ## A080016.P1590073181047779241

`A325353(A265947(n))+A111818(n)`
-/

namespace A080016.P1590073181047779241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325353 (A265947 n).toNat + A111818 n

end

end A080016.P1590073181047779241

/-!
# A080019: Positive integers such that the smallest positive real solution to x^n + x = 2*Pi*a(n) forms a monotonically increasing sequence as n grows.

The programs for A080019, there is no canonical definition to state claims against.
-/

/-! ## A080019.P5742978247631823382

`A214672(4*a(n-1))` with `a(0)=1`
-/

namespace A080019.P5742978247631823382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A214672 (4 * a (n - 1)).toNat

end

end A080019.P5742978247631823382

/-! ## A080019.P1097362600003805130

`A057354(A130497(14*a(n-1)))` with `a(0)=1`
-/

namespace A080019.P1097362600003805130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057354 (A130497 (14 * a (n - 1)).toNat).toNat

end

end A080019.P1097362600003805130

/-! ## A080019.P10005260525476929291

`A288156(A288156(14*a(n-1)))` with `a(0)=1`
-/

namespace A080019.P10005260525476929291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A288156 (A288156 (14 * a (n - 1)).toNat).toNat

end

end A080019.P10005260525476929291

/-! ## A080019.P12293749741817814729

`A194513(A218983(n+1))`
-/

namespace A080019.P12293749741817814729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194513 (A218983 (n + 1)).toNat

end

end A080019.P12293749741817814729

/-!
# A080021: log(n) is closer to an integer than is log(m) for any m with 2<=m<n.

The programs for A080021, there is no canonical definition to state claims against.
-/

/-! ## A080021.P1203709575507998165

`A079663(lt[A053300(n)², A332095(n+1)])`
-/

namespace A080021.P1203709575507998165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053300 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332095 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079663 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A080021.P1203709575507998165

/-! ## A080021.P12394016714193011313

`filter[A079663(n+1), A374769(#)]`
-/

namespace A080021.P12394016714193011313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079663 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374769 (f1 j).toNat = 1) n)

end

end A080021.P12394016714193011313

/-! ## A080021.P4535586133166483939

`A004791(n+1)/A072345(A003422(n))`
-/

namespace A080021.P4535586133166483939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004791 (n + 1) : ℚ) / (A072345 (A003422 n).toNat : ℚ)

end

end A080021.P4535586133166483939

/-!
# A080022: Numbers n such that log_pi(n) is closer to an integer than is log_pi(m) for any m with 2<=m<n.

The programs for A080022, there is no canonical definition to state claims against.
-/

/-! ## A080022.P6805695059570375828

`A135587(or(3, n)^n+1)`
-/

namespace A080022.P6805695059570375828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135587 (Nat.lor 3 n ^ n + 1)

end

end A080022.P6805695059570375828

/-!
# A080023: log_phi(n) is closer to an integer than is log_phi(m) for any m with 2<=m<n, where phi=(1+sqrt(5))/2 is the golden ratio.

The programs for A080023, the canonical program `A080023.P493398896989064028` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080023 has offset 1).

The definition of A080023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080023.P2188157322807612973

`round(ϕ^(n+1))`
-/

namespace A080023.P2188157322807612973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (n + 1))

end

end A080023.P2188157322807612973

namespace A080023

/-- `round(ϕ^(n+1))` -/
def P2188157322807612973.Spec : Prop :=
  ∀ n, P2188157322807612973.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P13278531371125080536

`record[round(ϕ^abs(1-n))]`
-/

namespace A080023.P13278531371125080536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (|1 - (n : ℤ)| : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080023.P13278531371125080536

namespace A080023

/-- `record[round(ϕ^abs(1-n))]` -/
def P13278531371125080536.Spec : Prop :=
  ∀ n, P13278531371125080536.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P12441408802420236561

`ogf((2+x-x^2)/(1-x-x^2))`
-/

namespace A080023.P12441408802420236561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -1] [1, -1, -1] n

end

end A080023.P12441408802420236561

namespace A080023

/-- `ogf((2+x-x^2)/(1-x-x^2))` -/
def P12441408802420236561.Spec : Prop :=
  ∀ n, P12441408802420236561.a n = A080023 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12441408802420236561.correct : P12441408802420236561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080023, Nat.add_sub_cancel, A080023.P12441408802420236561.a, A080023.P493398896989064028.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080023

/-! ## A080023.P8189461267426360141

`floor(cos(1)+ϕ^(n+1))`
-/

namespace A080023.P8189461267426360141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (1 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P8189461267426360141

namespace A080023

/-- `floor(cos(1)+ϕ^(n+1))` -/
def P8189461267426360141.Spec : Prop :=
  ∀ n, P8189461267426360141.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P14678510380779270252

`ceil(cos(2)+ϕ^(n+1))`
-/

namespace A080023.P14678510380779270252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (2 : ℝ) + Real.goldenRatio ^ (n + 1)⌉

end

end A080023.P14678510380779270252

namespace A080023

/-- `ceil(cos(2)+ϕ^(n+1))` -/
def P14678510380779270252.Spec : Prop :=
  ∀ n, P14678510380779270252.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P17467195515065243804

`floor(ϕ^(n+1)-sin(4))`
-/

namespace A080023.P17467195515065243804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio ^ (n + 1) - Real.sin (4 : ℝ)⌋

end

end A080023.P17467195515065243804

namespace A080023

/-- `floor(ϕ^(n+1)-sin(4))` -/
def P17467195515065243804.Spec : Prop :=
  ∀ n, P17467195515065243804.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P17392923181068245266

`ceil(sin(6)+ϕ^(n+1))`
-/

namespace A080023.P17392923181068245266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (6 : ℝ) + Real.goldenRatio ^ (n + 1)⌉

end

end A080023.P17392923181068245266

namespace A080023

/-- `ceil(sin(6)+ϕ^(n+1))` -/
def P17392923181068245266.Spec : Prop :=
  ∀ n, P17392923181068245266.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P16867258751456755384

`floor(sin(7)+ϕ^(n+1))`
-/

namespace A080023.P16867258751456755384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (7 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P16867258751456755384

namespace A080023

/-- `floor(sin(7)+ϕ^(n+1))` -/
def P16867258751456755384.Spec : Prop :=
  ∀ n, P16867258751456755384.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P13247416736412978839

`floor(tanh(1)+ϕ^(n+1))`
-/

namespace A080023.P13247416736412978839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tanh (1 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P13247416736412978839

namespace A080023

/-- `floor(tanh(1)+ϕ^(n+1))` -/
def P13247416736412978839.Spec : Prop :=
  ∀ n, P13247416736412978839.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P1023308927089540471

`ceil(tan(6)+ϕ^(n+1))`
-/

namespace A080023.P1023308927089540471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (6 : ℝ) + Real.goldenRatio ^ (n + 1)⌉

end

end A080023.P1023308927089540471

namespace A080023

/-- `ceil(tan(6)+ϕ^(n+1))` -/
def P1023308927089540471.Spec : Prop :=
  ∀ n, P1023308927089540471.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P16514566710295900957

`floor(cot(1)+ϕ^(n+1))`
-/

namespace A080023.P16514566710295900957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (1 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P16514566710295900957

namespace A080023

/-- `floor(cot(1)+ϕ^(n+1))` -/
def P16514566710295900957.Spec : Prop :=
  ∀ n, P16514566710295900957.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P10442597676733820895

`ceil(cot(2)+ϕ^(n+1))`
-/

namespace A080023.P10442597676733820895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (2 : ℝ) + Real.goldenRatio ^ (n + 1)⌉

end

end A080023.P10442597676733820895

namespace A080023

/-- `ceil(cot(2)+ϕ^(n+1))` -/
def P10442597676733820895.Spec : Prop :=
  ∀ n, P10442597676733820895.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P13451166881090417041

`floor(acot(2)+ϕ^(n+1))`
-/

namespace A080023.P13451166881090417041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (2 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P13451166881090417041

namespace A080023

/-- `floor(acot(2)+ϕ^(n+1))` -/
def P13451166881090417041.Spec : Prop :=
  ∀ n, P13451166881090417041.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P5768906976608288488

`floor(tan(10)+ϕ^(n+1))`
-/

namespace A080023.P5768906976608288488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (10 : ℝ) + Real.goldenRatio ^ (n + 1)⌋

end

end A080023.P5768906976608288488

namespace A080023

/-- `floor(tan(10)+ϕ^(n+1))` -/
def P5768906976608288488.Spec : Prop :=
  ∀ n, P5768906976608288488.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P6216967978311710103

`ceil(ϕ^(n+1)-acot(2))`
-/

namespace A080023.P6216967978311710103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio ^ (n + 1) - SequenceMachineLib.acot (2 : ℝ)⌉

end

end A080023.P6216967978311710103

namespace A080023

/-- `ceil(ϕ^(n+1)-acot(2))` -/
def P6216967978311710103.Spec : Prop :=
  ∀ n, P6216967978311710103.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P11608003640211628369

`floor(∑[ϕ*a(n-1)])` with `a(0)=2, a(1)=1`
-/

namespace A080023.P11608003640211628369
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  Real.goldenRatio * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A080023.P11608003640211628369

namespace A080023

/-- `floor(∑[ϕ*a(n-1)])` -/
def P11608003640211628369.Spec : Prop :=
  ∀ n, P11608003640211628369.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P493398896989064028

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=3, a(2)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080023

/-- `a(n-1)+a(n-2)` -/
def P493398896989064028.Spec : Prop :=
  ∀ n, (P493398896989064028.a n : ℤ) = A080023 (n + 1)

theorem P493398896989064028.correct : P493398896989064028.Spec := by
  intro n
  simp only [A080023, Nat.add_sub_cancel]

end A080023

/-! ## A080023.P8933674206365013376

`a(n-1)-(char[2]-a(n-2))` with `a(0)=2, a(1)=3`
-/

namespace A080023.P8933674206365013376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A080023.P8933674206365013376

namespace A080023

/-- `a(n-1)-(char[2]-a(n-2))` -/
def P8933674206365013376.Spec : Prop :=
  ∀ n, P8933674206365013376.a n = A080023 (n + 1)

end A080023

/-! ## A080023.P17731145229611103729

`2*a(n-1)-a(n-3)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=7`
-/

namespace A080023.P17731145229611103729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 4, 7] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A080023.P17731145229611103729

namespace A080023

/-- `2*a(n-1)-a(n-3)` -/
def P17731145229611103729.Spec : Prop :=
  ∀ n, P17731145229611103729.a n = A080023 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17731145229611103729.correct : P17731145229611103729.Spec := by
  sequence_tactic Tactics.keepers_merged [A080023] [A080023.P17731145229611103729.a, A080023.P493398896989064028.a] []

end A080023

/-! ## A080023.P13643657036219431507

`a(n-1)-floor(2/n-a(n-2))` with `a(0)=2, a(1)=3`
-/

namespace A080023.P13643657036219431507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - ⌊2 / (n : ℚ) - (a (n - 2) : ℚ)⌋

end

end A080023.P13643657036219431507

namespace A080023

/-- `a(n-1)-floor(2/n-a(n-2))` -/
def P13643657036219431507.Spec : Prop :=
  ∀ n, P13643657036219431507.a n = A080023 (n + 1)

end A080023

/-!
# A080024: Number of divisors d of n such that in binary representation d and n/d have the same number of 1's as n.

The programs for A080024, there is no canonical definition to state claims against.
-/

/-! ## A080024.P8084005047186373454

`A302193(floor(n/A152851(n)))*A354199(n+1)`
-/

namespace A080024.P8084005047186373454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302193 ⌊(n : ℚ) / (A152851 n : ℚ)⌋.toNat * A354199 (n + 1)

end

end A080024.P8084005047186373454

/-! ## A080024.P1343697253311930661

`A302193(n+1-A152851(n))*A354199(n+1)`
-/

namespace A080024.P1343697253311930661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302193 ((n + 1 : ℤ) - A152851 n).toNat * A354199 (n + 1)

end

end A080024.P1343697253311930661

/-! ## A080024.P13651189466269426347

`A302193(n)*A354199(n+1)`
-/

namespace A080024.P13651189466269426347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302193 n * A354199 (n + 1)

end

end A080024.P13651189466269426347

/-! ## A080024.P6527884095355316329

`A098108(A002654(1+n))*A302193(n)`
-/

namespace A080024.P6527884095355316329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098108 (A002654 (1 + n)).toNat * A302193 n

end

end A080024.P6527884095355316329

/-! ## A080024.P1631294635092572612

`A203951(A000593(1+n))*A302193(n)`
-/

namespace A080024.P1631294635092572612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203951 (A000593 (1 + n)).toNat * A302193 n

end

end A080024.P1631294635092572612

/-! ## A080024.P9986811524170066940

`val(A302192(n), 2)*A098108(A002654(n+1))`
-/

namespace A080024.P9986811524170066940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A302192 n).toNat 2 : ℤ) * A098108 (A002654 (n + 1)).toNat

end

end A080024.P9986811524170066940

/-! ## A080024.P4833604119573127195

`A326813(A065621(n+1)*A074044(n+1))`
-/

namespace A080024.P4833604119573127195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326813 (A065621 (n + 1) * A074044 (n + 1)).toNat

end

end A080024.P4833604119573127195

/-! ## A080024.P6861560675812573299

`A326813((n+1)*A065621(n+1))`
-/

namespace A080024.P6861560675812573299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326813 ((n + 1 : ℤ) * A065621 (n + 1)).toNat

end

end A080024.P6861560675812573299

/-! ## A080024.P5421518078418285931

`val(A130507(A105673(n+1)!)+2*n+1, 2)`
-/

namespace A080024.P5421518078418285931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A130507 (Nat.factorial (A105673 (n + 1)).toNat) + (2 * n + 1 : ℤ)).toNat 2

end

end A080024.P5421518078418285931

/-! ## A080024.P4903920963114328531

`A001511(n+1)*A130507(A105673(n+1)!)`
-/

namespace A080024.P4903920963114328531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) * A130507 (Nat.factorial (A105673 (n + 1)).toNat)

end

end A080024.P4903920963114328531

/-!
# A080025: Numbers k having at least one divisor d such that in binary representation d and k/d have the same number of 1's as k.

The programs for A080025, there is no canonical definition to state claims against.
-/

/-! ## A080025.P6312966836055774281

`lt[0, A080024(n+1)]+1`
-/

namespace A080025.P6312966836055774281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080024 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A080025.P6312966836055774281

/-! ## A080025.P4044398978011251712

`lt[A249832(n), A080024(A028310(n))]`
-/

namespace A080025.P4044398978011251712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080024 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A080025.P4044398978011251712

/-! ## A080025.P4101377182524669967

`lt[1, A080024(A004277(n))]`
-/

namespace A080025.P4101377182524669967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080024 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A080025.P4101377182524669967

/-! ## A080025.P15929081938498151924

`lt[1, A080024(A028310(2*n))]`
-/

namespace A080025.P15929081938498151924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080024 (A028310 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A080025.P15929081938498151924

/-! ## A080025.P5775012038513579535

`lt[1, A080024(A028310(n)+n)]`
-/

namespace A080025.P5775012038513579535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080024 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A080025.P5775012038513579535

/-!
# A080026: Numbers k having exactly one divisor d such that in binary representation d and k/d have the same number of 1's as k.

The programs for A080026, there is no canonical definition to state claims against.
-/

/-! ## A080026.P16133970462459999333

`A261586(n+1)^A005811(A000079(n))`
-/

namespace A080026.P16133970462459999333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261586 (n + 1) : ℚ) ^ (A005811 (A000079 n).toNat : ℤ)

end

end A080026.P16133970462459999333

/-!
# A080027: Let s(1) = 1; let s(2m) = {s(2m-1),m+1,s(2m-1)}, s(2m+1) = {s(2m),s(2m)}; sequence gives limit of s(k) for large k.

The programs for A080027, the canonical program `A080027.P5241121673755354376` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080027 has offset 1).

The definition of A080027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080027.P5241121673755354376

`A363228(A359794(1+n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A080027

/-- `A363228(A359794(1+n))` -/
def P5241121673755354376.Spec : Prop :=
  ∀ n, P5241121673755354376.a n = A080027 (n + 1)

theorem P5241121673755354376.correct : P5241121673755354376.Spec := by
  intro n
  simp only [A080027, Nat.add_sub_cancel]

end A080027

/-! ## A080027.P3040489196068842316

`A301848(eq[A301848(n), A337821(n+1)])`
-/

namespace A080027.P3040489196068842316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301848 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301848 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A080027.P3040489196068842316

namespace A080027

/-- `A301848(eq[A301848(n), A337821(n+1)])` -/
def P3040489196068842316.Spec : Prop :=
  ∀ n, P3040489196068842316.a n = A080027 (n + 1)

end A080027

/-! ## A080027.P3825950338053505565

`A261794(A011776(n+1)*A079625(n+3))`
-/

namespace A080027.P3825950338053505565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261794 (A011776 (n + 1) * A079625 (n + 3)).toNat

end

end A080027.P3825950338053505565

namespace A080027

/-- `A261794(A011776(n+1)*A079625(n+3))` -/
def P3825950338053505565.Spec : Prop :=
  ∀ n, P3825950338053505565.a n = A080027 (n + 1)

end A080027

/-! ## A080027.P12312589291785753565

`A325169(A260455(n+1)+A008578(n+5))`
-/

namespace A080027.P12312589291785753565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325169 (A260455 (n + 1) + A008578 (n + 5)).toNat

end

end A080027.P12312589291785753565

namespace A080027

/-- `A325169(A260455(n+1)+A008578(n+5))` -/
def P12312589291785753565.Spec : Prop :=
  ∀ n, P12312589291785753565.a n = A080027 (n + 1)

end A080027

/-! ## A080027.P14535247285903971323

`A124765(gcd(A238130(3*n+1), A335373(3*n+2)))`
-/

namespace A080027.P14535247285903971323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 (Int.gcd (A238130 (3 * n + 1)) (A335373 (3 * n + 2)))

end

end A080027.P14535247285903971323

namespace A080027

/-- `A124765(gcd(A238130(3*n+1), A335373(3*n+2)))` -/
def P14535247285903971323.Spec : Prop :=
  ∀ n, P14535247285903971323.a n = A080027 (n + 1)

end A080027

/-!
# A080028: Let s(1) = 1; let s(2m+1) = {s(2m),m+1,s(2m)}, s(2m) = {s(2m-1),s(2m-1)}; sequence gives limit of s(k) for large k.

The programs for A080028, the canonical program `A080028.P4965007689846730153` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080028 has offset 1).

The definition of A080028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080028.P5875374948203578257

`val(2*comp[n*and(n, -n)], 4)`
-/

namespace A080028.P5875374948203578257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land (n : ℤ) (-(n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) 4

end

end A080028.P5875374948203578257

namespace A080028

/-- `val(2*comp[n*and(n, -n)], 4)` -/
def P5875374948203578257.Spec : Prop :=
  ∀ n, (P5875374948203578257.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P4965007689846730153

`val(eq[1, and(n, -n)%3], 4)+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080028

/-- `val(eq[1, and(n, -n)%3], 4)+1` -/
def P4965007689846730153.Spec : Prop :=
  ∀ n, (P4965007689846730153.a n : ℤ) = A080028 (n + 1)

theorem P4965007689846730153.correct : P4965007689846730153.Spec := by
  intro n
  simp only [A080028, Nat.add_sub_cancel]

end A080028

/-! ## A080028.P4404048183468592445

`val(eq[0, xor(n, n-1)%3], 4)+1`
-/

namespace A080028.P4404048183468592445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (n : ℤ) ((n : ℤ) - 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) 4 + 1

end

end A080028.P4404048183468592445

namespace A080028

/-- `val(eq[0, xor(n, n-1)%3], 4)+1` -/
def P4404048183468592445.Spec : Prop :=
  ∀ n, (P4404048183468592445.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P5024032924277142101

`val(∑[runs[or(n, n+1)%3]], 4)+1`
-/

namespace A080028.P5024032924277142101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 4 + 1

end

end A080028.P5024032924277142101

namespace A080028

/-- `val(∑[runs[or(n, n+1)%3]], 4)+1` -/
def P5024032924277142101.Spec : Prop :=
  ∀ n, (P5024032924277142101.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P2011145951431675535

`val(2*(comp[or(n, val(n+2, 2))]+2), 4)`
-/

namespace A080028.P2011145951431675535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (SequenceMachineLib.valuation (n + 2) 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2)) 4

end

end A080028.P2011145951431675535

namespace A080028

/-- `val(2*(comp[or(n, val(n+2, 2))]+2), 4)` -/
def P2011145951431675535.Spec : Prop :=
  ∀ n, (P2011145951431675535.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P15895062320733861398

`val(4*(eq[0, val(n+1, 2)%2]+1), 4)`
-/

namespace A080028.P15895062320733861398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (4 * (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)) 4

end

end A080028.P15895062320733861398

namespace A080028

/-- `val(4*(eq[0, val(n+1, 2)%2]+1), 4)` -/
def P15895062320733861398.Spec : Prop :=
  ∀ n, (P15895062320733861398.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P16131450895442943538

`val(A108269(n+1), 4)`
-/

namespace A080028.P16131450895442943538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A108269 (n + 1)).toNat 4

end

end A080028.P16131450895442943538

namespace A080028

/-- `val(A108269(n+1), 4)` -/
def P16131450895442943538.Spec : Prop :=
  ∀ n, (P16131450895442943538.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P14161580083067076559

`A364213(n+1)/2+1`
-/

namespace A080028.P14161580083067076559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A364213 (n + 1) : ℚ) / 2 + 1

end

end A080028.P14161580083067076559

namespace A080028

/-- `A364213(n+1)/2+1` -/
def P14161580083067076559.Spec : Prop :=
  ∀ n, P14161580083067076559.a n = (A080028 (n + 1) : ℚ)

end A080028

/-! ## A080028.P574619726183415554

`val(A003159(n+1), 4)+1`
-/

namespace A080028.P574619726183415554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003159 (n + 1)).toNat 4 + 1

end

end A080028.P574619726183415554

namespace A080028

/-- `val(A003159(n+1), 4)+1` -/
def P574619726183415554.Spec : Prop :=
  ∀ n, (P574619726183415554.a n : ℤ) = A080028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P574619726183415554.correct : P574619726183415554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080028] [A080028.P574619726183415554.a, A080028.P4965007689846730153.f1, A080028.P4965007689846730153.f2, A080028.P4965007689846730153.a] [A003159, A003159.P11089210282787626786.f1, A003159.P11089210282787626786.f2, A003159.P11089210282787626786.a]

end A080028

/-! ## A080028.P13516106889476866364

`val(A036554(n+1), 4)+1`
-/

namespace A080028.P13516106889476866364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A036554 (n + 1)).toNat 4 + 1

end

end A080028.P13516106889476866364

namespace A080028

/-- `val(A036554(n+1), 4)+1` -/
def P13516106889476866364.Spec : Prop :=
  ∀ n, (P13516106889476866364.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P16701758392066844455

`val(A131323(n+1)+1, 4)`
-/

namespace A080028.P16701758392066844455
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A131323 (n + 1) + 1).toNat 4

end

end A080028.P16701758392066844455

namespace A080028

/-- `val(A131323(n+1)+1, 4)` -/
def P16701758392066844455.Spec : Prop :=
  ∀ n, (P16701758392066844455.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P14568670946899509943

`val(∑[4*A026465(n+1)], 4)`
-/

namespace A080028.P14568670946899509943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A026465 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j).toNat 4

end

end A080028.P14568670946899509943

namespace A080028

/-- `val(∑[4*A026465(n+1)], 4)` -/
def P14568670946899509943.Spec : Prop :=
  ∀ n, (P14568670946899509943.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P10785349184223737767

`val(A162648(n+1)+2, 4)+1`
-/

namespace A080028.P10785349184223737767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A162648 (n + 1) + 2).toNat 4 + 1

end

end A080028.P10785349184223737767

namespace A080028

/-- `val(A162648(n+1)+2, 4)+1` -/
def P10785349184223737767.Spec : Prop :=
  ∀ n, (P10785349184223737767.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P16837547939052661874

`val(2*(eq[3, A020639(xor(n, n+1))]+1), 4)`
-/

namespace A080028.P16837547939052661874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.xor n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)) 4

end

end A080028.P16837547939052661874

namespace A080028

/-- `val(2*(eq[3, A020639(xor(n, n+1))]+1), 4)` -/
def P16837547939052661874.Spec : Prop :=
  ∀ n, (P16837547939052661874.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P12009724655435083056

`A115362(A121539(n+1))`
-/

namespace A080028.P12009724655435083056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115362 (A121539 (n + 1)).toNat

end

end A080028.P12009724655435083056

namespace A080028

/-- `A115362(A121539(n+1))` -/
def P12009724655435083056.Spec : Prop :=
  ∀ n, P12009724655435083056.a n = A080028 (n + 1)

end A080028

/-! ## A080028.P16823756011656294960

`A235127(A108269(n+1))`
-/

namespace A080028.P16823756011656294960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235127 (A108269 (n + 1)).toNat

end

end A080028.P16823756011656294960

namespace A080028

/-- `A235127(A108269(n+1))` -/
def P16823756011656294960.Spec : Prop :=
  ∀ n, P16823756011656294960.a n = A080028 (n + 1)

end A080028

/-! ## A080028.P3561386857381280260

`A235127(A003159(n+1))+1`
-/

namespace A080028.P3561386857381280260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235127 (A003159 (n + 1)).toNat + 1

end

end A080028.P3561386857381280260

namespace A080028

/-- `A235127(A003159(n+1))+1` -/
def P3561386857381280260.Spec : Prop :=
  ∀ n, P3561386857381280260.a n = A080028 (n + 1)

end A080028

/-! ## A080028.P5118912382856875391

`A235127(A036554(n+1))+1`
-/

namespace A080028.P5118912382856875391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235127 (A036554 (n + 1)).toNat + 1

end

end A080028.P5118912382856875391

namespace A080028

/-- `A235127(A036554(n+1))+1` -/
def P5118912382856875391.Spec : Prop :=
  ∀ n, P5118912382856875391.a n = A080028 (n + 1)

end A080028

/-! ## A080028.P1666142731230177219

`val(Δ[A079523(n+1)²], 4)`
-/

namespace A080028.P1666142731230177219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079523 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 4

end

end A080028.P1666142731230177219

namespace A080028

/-- `val(Δ[A079523(n+1)²], 4)` -/
def P1666142731230177219.Spec : Prop :=
  ∀ n, (P1666142731230177219.a n : ℤ) = A080028 (n + 1)

end A080028

/-! ## A080028.P1048278661192363266

`A363228(A003159(n+1))`
-/

namespace A080028.P1048278661192363266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363228 (A003159 (n + 1)).toNat

end

end A080028.P1048278661192363266

namespace A080028

/-- `A363228(A003159(n+1))` -/
def P1048278661192363266.Spec : Prop :=
  ∀ n, P1048278661192363266.a n = A080028 (n + 1)

end A080028

/-!
# A080029: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is a multiple of 3".

The programs for A080029, the canonical program `A080029.P10167826981226000952` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080029 has offset 0).

The definition of A080029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080029.P8824537691245775121

`abs(Δ[n^((2*n)²%3)])+n`
-/

namespace A080029.P8824537691245775121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ ((2 * n) ^ 2 % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)| + (n : ℤ)

end

end A080029.P8824537691245775121

namespace A080029

/-- `abs(Δ[n^((2*n)²%3)])+n` -/
def P8824537691245775121.Spec : Prop :=
  ∀ n, P8824537691245775121.a n = A080029 n

end A080029

/-! ## A080029.P10167826981226000952

`gcd(n, n²%3)+(n-2)*(n%3)!+2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080029

/-- `gcd(n, n²%3)+(n-2)*(n%3)!+2` -/
def P10167826981226000952.Spec : Prop :=
  ∀ n, P10167826981226000952.a n = A080029 n

theorem P10167826981226000952.correct : P10167826981226000952.Spec := by
  intro n
  simp only [A080029]

end A080029

/-! ## A080029.P1173802840573493114

`ceil(3*A265667(n)/2)`
-/

namespace A080029.P1173802840573493114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * ((A265667 n : ℚ) / 2)⌉

end

end A080029.P1173802840573493114

namespace A080029

/-- `ceil(3*A265667(n)/2)` -/
def P1173802840573493114.Spec : Prop :=
  ∀ n, P1173802840573493114.a n = A080029 n

end A080029

/-! ## A080029.P4072795961264086226

`A222256(n)+A088439(n)`
-/

namespace A080029.P4072795961264086226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222256 n + A088439 n

end

end A080029.P4072795961264086226

namespace A080029

/-- `A222256(n)+A088439(n)` -/
def P4072795961264086226.Spec : Prop :=
  ∀ n, P4072795961264086226.a n = A080029 n

end A080029

/-! ## A080029.P12408213710580749095

`A080031(A064429(n)+1)-2`
-/

namespace A080029.P12408213710580749095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080031 (A064429 n + 1).toNat - 2

end

end A080029.P12408213710580749095

namespace A080029

/-- `A080031(A064429(n)+1)-2` -/
def P12408213710580749095.Spec : Prop :=
  ∀ n, P12408213710580749095.a n = A080029 n

end A080029

/-! ## A080029.P2756597637448106640

`A064429(n)+n%A064429(n+1)`
-/

namespace A080029.P2756597637448106640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 n + Int.tmod (n : ℤ) (A064429 (n + 1))

end

end A080029.P2756597637448106640

namespace A080029

/-- `A064429(n)+n%A064429(n+1)` -/
def P2756597637448106640.Spec : Prop :=
  ∀ n, P2756597637448106640.a n = A080029 n

end A080029

/-! ## A080029.P13623082701507773692

`A007494(A265667(n))`
-/

namespace A080029.P13623082701507773692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (A265667 n).toNat

end

end A080029.P13623082701507773692

namespace A080029

/-- `A007494(A265667(n))` -/
def P13623082701507773692.Spec : Prop :=
  ∀ n, P13623082701507773692.a n = A080029 n

end A080029

/-! ## A080029.P3732928053624844361

`A074306(comp[record[xor(3, n)]])`
-/

namespace A080029.P3732928053624844361
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074306 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A080029.P3732928053624844361

namespace A080029

/-- `A074306(comp[record[xor(3, n)]])` -/
def P3732928053624844361.Spec : Prop :=
  ∀ n, P3732928053624844361.a n = A080029 n

end A080029

/-! ## A080029.P17592329735491473921

`A006368(xor(1, A004773(n)+1))`
-/

namespace A080029.P17592329735491473921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 (Int.xor 1 (A004773 n + 1)).toNat

end

end A080029.P17592329735491473921

namespace A080029

/-- `A006368(xor(1, A004773(n)+1))` -/
def P17592329735491473921.Spec : Prop :=
  ∀ n, P17592329735491473921.a n = A080029 n

end A080029

/-! ## A080029.P4862098362743432545

`A032766(A265667(n)+1)-1`
-/

namespace A080029.P4862098362743432545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (A265667 n + 1).toNat - 1

end

end A080029.P4862098362743432545

namespace A080029

/-- `A032766(A265667(n)+1)-1` -/
def P4862098362743432545.Spec : Prop :=
  ∀ n, P4862098362743432545.a n = A080029 n

end A080029

/-! ## A080029.P7044795697531021028

`A001651(A265667(n)+2)-2`
-/

namespace A080029.P7044795697531021028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A265667 n + 2).toNat - 2

end

end A080029.P7044795697531021028

namespace A080029

/-- `A001651(A265667(n)+2)-2` -/
def P7044795697531021028.Spec : Prop :=
  ∀ n, P7044795697531021028.a n = A080029 n

end A080029

/-! ## A080029.P14140933171609655188

`A265667(n)+A004526(A265667(n)+1)`
-/

namespace A080029.P14140933171609655188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265667 n + A004526 (A265667 n + 1).toNat

end

end A080029.P14140933171609655188

namespace A080029

/-- `A265667(n)+A004526(A265667(n)+1)` -/
def P14140933171609655188.Spec : Prop :=
  ∀ n, P14140933171609655188.a n = A080029 n

end A080029

/-! ## A080029.P13773912201498809921

`filter[A074306(n), A204418(#)]`
-/

namespace A080029.P13773912201498809921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A204418 (f1 j).toNat = 1) n)

end

end A080029.P13773912201498809921

namespace A080029

/-- `filter[A074306(n), A204418(#)]` -/
def P13773912201498809921.Spec : Prop :=
  ∀ n, P13773912201498809921.a n = A080029 n

end A080029

/-! ## A080029.P13619667506295173879

`A057979(A047240(n+1)+1)+n`
-/

namespace A080029.P13619667506295173879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A047240 (n + 1) + 1).toNat + (n : ℤ)

end

end A080029.P13619667506295173879

namespace A080029

/-- `A057979(A047240(n+1)+1)+n` -/
def P13619667506295173879.Spec : Prop :=
  ∀ n, P13619667506295173879.a n = A080029 n

end A080029

/-! ## A080029.P5355042366390014460

`A029739(n+1)-gcd(n, A029739(A029739(n+1)))`
-/

namespace A080029.P5355042366390014460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029739 (n + 1) - (Int.gcd (n : ℤ) (A029739 (A029739 (n + 1)).toNat) : ℤ)

end

end A080029.P5355042366390014460

namespace A080029

/-- `A029739(n+1)-gcd(n, A029739(A029739(n+1)))` -/
def P5355042366390014460.Spec : Prop :=
  ∀ n, P5355042366390014460.a n = A080029 n

end A080029

/-! ## A080029.P18003341755957025272

`A291290(A047261(n+1))`
-/

namespace A080029.P18003341755957025272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291290 (A047261 (n + 1)).toNat

end

end A080029.P18003341755957025272

namespace A080029

/-- `A291290(A047261(n+1))` -/
def P18003341755957025272.Spec : Prop :=
  ∀ n, P18003341755957025272.a n = A080029 n

end A080029

/-! ## A080029.P7987672213767828795

`A249693(A173773(n))`
-/

namespace A080029.P7987672213767828795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249693 (A173773 n).toNat

end

end A080029.P7987672213767828795

namespace A080029

/-- `A249693(A173773(n))` -/
def P7987672213767828795.Spec : Prop :=
  ∀ n, P7987672213767828795.a n = A080029 n

end A080029

/-!
# A080030: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is congruent to 1 mod 3".

The programs for A080030, the canonical program `A080030.P11163507962179747739` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080030 has offset 0).

The definition of A080030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080030.P11163507962179747739

`abs(Δ[n*(2*n)%3]-n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080030

/-- `abs(Δ[n*(2*n)%3]-n)` -/
def P11163507962179747739.Spec : Prop :=
  ∀ n, P11163507962179747739.a n = A080030 n

theorem P11163507962179747739.correct : P11163507962179747739.Spec := by
  intro n
  simp only [A080030]

end A080030

/-! ## A080030.P710659256425965005

`a(n%3-3+n)+3` with `a(0)=2, a(1)=1`
-/

namespace A080030.P710659256425965005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (((n % 3 : ℕ) : ℤ) - 3 + (n : ℤ)).toNat + 3

end

end A080030.P710659256425965005

namespace A080030

/-- `a(n%3-3+n)+3` -/
def P710659256425965005.Spec : Prop :=
  ∀ n, (P710659256425965005.a n : ℤ) = A080030 n

end A080030

/-! ## A080030.P16302628113546778939

`3*n-a(n-a(n-2)%3)` with `a(0)=2, a(1)=1`
-/

namespace A080030.P16302628113546778939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  (3 * n : ℤ) - a ((n : ℤ) - Int.tmod (a (n - 2)) 3).toNat

end

end A080030.P16302628113546778939

namespace A080030

/-- `3*n-a(n-a(n-2)%3)` -/
def P16302628113546778939.Spec : Prop :=
  ∀ n, P16302628113546778939.a n = A080030 n

end A080030

/-! ## A080030.P340398092862701361

`∑{d}[a(n-1)-a(n-2), n-#]+3` with `a(0)=1, a(1)=3`
-/

namespace A080030.P340398092862701361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ((n : ℤ) - (d : ℤ)) + 3

end

end A080030.P340398092862701361

namespace A080030

/-- `∑{d}[a(n-1)-a(n-2), n-#]+3` -/
def P340398092862701361.Spec : Prop :=
  ∀ n, P340398092862701361.a n = A080030 n

end A080030

/-! ## A080030.P5078641305300191321

`3-∑{d}[a(n-1)-a(n-2), #-n]` with `a(0)=1, a(1)=3`
-/

namespace A080030.P5078641305300191321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ d ∈ Nat.divisors (f1 n).natAbs, ((d : ℤ) - (n : ℤ))

end

end A080030.P5078641305300191321

namespace A080030

/-- `3-∑{d}[a(n-1)-a(n-2), #-n]` -/
def P5078641305300191321.Spec : Prop :=
  ∀ n, P5078641305300191321.a n = A080030 n

end A080030

/-! ## A080030.P5516397009618073669

`A032766(xor(1, A006369(n)))+1`
-/

namespace A080030.P5516397009618073669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (Int.xor 1 (A006369 n)).toNat + 1

end

end A080030.P5516397009618073669

namespace A080030

/-- `A032766(xor(1, A006369(n)))+1` -/
def P5516397009618073669.Spec : Prop :=
  ∀ n, P5516397009618073669.a n = A080030 n

end A080030

/-! ## A080030.P13898855350387627360

`A166517(A006369(n))`
-/

namespace A080030.P13898855350387627360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 (A006369 n).toNat

end

end A080030.P13898855350387627360

namespace A080030

/-- `A166517(A006369(n))` -/
def P13898855350387627360.Spec : Prop :=
  ∀ n, P13898855350387627360.a n = A080030 n

end A080030

/-! ## A080030.P403279404391044027

`A004482(a(n-3))+5` with `a(0)=2, a(1)=1, a(2)=4`
-/

namespace A080030.P403279404391044027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 4] fun n a =>
  A004482 (a (n - 3)).toNat + 5

end

end A080030.P403279404391044027

namespace A080030

/-- `A004482(a(n-3))+5` -/
def P403279404391044027.Spec : Prop :=
  ∀ n, P403279404391044027.a n = A080030 n

end A080030

/-! ## A080030.P13219790227547218157

`A064429(A080031(n))`
-/

namespace A080030.P13219790227547218157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (A080031 n).toNat

end

end A080030.P13219790227547218157

namespace A080030

/-- `A064429(A080031(n))` -/
def P13219790227547218157.Spec : Prop :=
  ∀ n, P13219790227547218157.a n = A080030 n

end A080030

/-! ## A080030.P4462809900387245932

`A113655(A080029(n+1))`
-/

namespace A080030.P4462809900387245932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113655 (A080029 (n + 1)).toNat

end

end A080030.P4462809900387245932

namespace A080030

/-- `A113655(A080029(n+1))` -/
def P4462809900387245932.Spec : Prop :=
  ∀ n, P4462809900387245932.a n = A080030 n

end A080030

/-! ## A080030.P212887690067832437

`A291290(A047234(n+1)+1)+1`
-/

namespace A080030.P212887690067832437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291290 (A047234 (n + 1) + 1).toNat + 1

end

end A080030.P212887690067832437

namespace A080030

/-- `A291290(A047234(n+1)+1)+1` -/
def P212887690067832437.Spec : Prop :=
  ∀ n, P212887690067832437.a n = A080030 n

end A080030

/-! ## A080030.P10050678896913580699

`A074306(2*A006369(n)+1)`
-/

namespace A080030.P10050678896913580699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074306 (2 * A006369 n + 1).toNat

end

end A080030.P10050678896913580699

namespace A080030

/-- `A074306(2*A006369(n)+1)` -/
def P10050678896913580699.Spec : Prop :=
  ∀ n, P10050678896913580699.a n = A080030 n

end A080030

/-!
# A080031: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is congruent to 2 mod 3".

The programs for A080031, the canonical program `A080031.P846171349840780933` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080031 has offset 0).

The definition of A080031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080031.P2623275695529592978

`∑[n%3]+n^(n²%3)`
-/

namespace A080031.P2623275695529592978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ (n ^ 2 % 3)

end

end A080031.P2623275695529592978

namespace A080031

/-- `∑[n%3]+n^(n²%3)` -/
def P2623275695529592978.Spec : Prop :=
  ∀ n, (P2623275695529592978.a n : ℤ) = A080031 n

end A080031

/-! ## A080031.P846171349840780933

`abs(n+1-Δ[n*(2*n)%3])`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080031

/-- `abs(n+1-Δ[n*(2*n)%3])` -/
def P846171349840780933.Spec : Prop :=
  ∀ n, P846171349840780933.a n = A080031 n

theorem P846171349840780933.correct : P846171349840780933.Spec := by
  intro n
  simp only [A080031]

end A080031

/-! ## A080031.P9758299253963068292

`((n+2)%3-1+n)%(n+1)+n+1`
-/

namespace A080031.P9758299253963068292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((((n + 2) % 3 : ℕ) : ℤ) - 1 + (n : ℤ)) (n + 1 : ℤ) + (n + 1 : ℤ)

end

end A080031.P9758299253963068292

namespace A080031

/-- `((n+2)%3-1+n)%(n+1)+n+1` -/
def P9758299253963068292.Spec : Prop :=
  ∀ n, P9758299253963068292.a n = A080031 n

end A080031

/-! ## A080031.P5133581144793891090

`∑{d}[a(n-1)-a(n-2), 2-#+n]` with `a(0)=1, a(1)=3`
-/

namespace A080031.P5133581144793891090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (2 - (d : ℤ) + (n : ℤ))

end

end A080031.P5133581144793891090

namespace A080031

/-- `∑{d}[a(n-1)-a(n-2), 2-#+n]` -/
def P5133581144793891090.Spec : Prop :=
  ∀ n, P5133581144793891090.a n = A080031 n

end A080031

/-! ## A080031.P4707811691246060778

`3*n-a(n-1)/gcd(a(n-1)%3, a(n-1))` with `a(0)=1`
-/

namespace A080031.P4707811691246060778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (3 * n : ℚ) - a (n - 1) / (Int.gcd (Int.tmod (SequenceMachineLib.roundAway (a (n - 1))) 3) (SequenceMachineLib.roundAway (a (n - 1))) : ℚ)

end

end A080031.P4707811691246060778

namespace A080031

/-- `3*n-a(n-1)/gcd(a(n-1)%3, a(n-1))` -/
def P4707811691246060778.Spec : Prop :=
  ∀ n, P4707811691246060778.a n = (A080031 n : ℚ)

end A080031

/-! ## A080031.P11619799786520497590

`A117571(A091684(n))+n`
-/

namespace A080031.P11619799786520497590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117571 (A091684 n).toNat + (n : ℤ)

end

end A080031.P11619799786520497590

namespace A080031

/-- `A117571(A091684(n))+n` -/
def P11619799786520497590.Spec : Prop :=
  ∀ n, P11619799786520497590.a n = A080031 n

end A080031

/-! ## A080031.P5447224667200235103

`A168056(n)+A166711(n)`
-/

namespace A080031.P5447224667200235103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168056 n + A166711 n

end

end A080031.P5447224667200235103

namespace A080031

/-- `A168056(n)+A166711(n)` -/
def P5447224667200235103.Spec : Prop :=
  ∀ n, P5447224667200235103.a n = A080031 n

end A080031

/-! ## A080031.P5622880584025745733

`A080029(n+1)-1`
-/

namespace A080031.P5622880584025745733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080029 (n + 1) - 1

end

end A080031.P5622880584025745733

namespace A080031

/-- `A080029(n+1)-1` -/
def P5622880584025745733.Spec : Prop :=
  ∀ n, P5622880584025745733.a n = A080031 n

end A080031

/-! ## A080031.P2087642479959124795

`abs(Δ[n*A010892(n)])+n`
-/

namespace A080031.P2087642479959124795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A010892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| + (n : ℤ)

end

end A080031.P2087642479959124795

namespace A080031

/-- `abs(Δ[n*A010892(n)])+n` -/
def P2087642479959124795.Spec : Prop :=
  ∀ n, P2087642479959124795.a n = A080031 n

end A080031

/-! ## A080031.P782810293380194571

`A088439(n+1)+A222256(n+1)-1`
-/

namespace A080031.P782810293380194571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088439 (n + 1) + (A222256 (n + 1) - 1)

end

end A080031.P782810293380194571

namespace A080031

/-- `A088439(n+1)+A222256(n+1)-1` -/
def P782810293380194571.Spec : Prop :=
  ∀ n, P782810293380194571.a n = A080031 n

end A080031

/-! ## A080031.P17516464867125949588

`A001651(A006369(n)+1)`
-/

namespace A080031.P17516464867125949588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A006369 n + 1).toNat

end

end A080031.P17516464867125949588

namespace A080031

/-- `A001651(A006369(n)+1)` -/
def P17516464867125949588.Spec : Prop :=
  ∀ n, P17516464867125949588.a n = A080031 n

end A080031

/-! ## A080031.P9983125784880430497

`A007494(A006369(n)+1)-1`
-/

namespace A080031.P9983125784880430497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (A006369 n + 1).toNat - 1

end

end A080031.P9983125784880430497

namespace A080031

/-- `A007494(A006369(n)+1)-1` -/
def P9983125784880430497.Spec : Prop :=
  ∀ n, P9983125784880430497.a n = A080031 n

end A080031

/-! ## A080031.P427415988844037062

`A249693(A042965(n+1))`
-/

namespace A080031.P427415988844037062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249693 (A042965 (n + 1)).toNat

end

end A080031.P427415988844037062

namespace A080031

/-- `A249693(A042965(n+1))` -/
def P427415988844037062.Spec : Prop :=
  ∀ n, P427415988844037062.a n = A080031 n

end A080031

/-! ## A080031.P16255913086865905951

`A074306(A004773(n+1))-1`
-/

namespace A080031.P16255913086865905951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074306 (A004773 (n + 1)).toNat - 1

end

end A080031.P16255913086865905951

namespace A080031

/-- `A074306(A004773(n+1))-1` -/
def P16255913086865905951.Spec : Prop :=
  ∀ n, P16255913086865905951.a n = A080031 n

end A080031

/-! ## A080031.P17311411111013733121

`A130508(a(n-3)+5)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A080031.P17311411111013733121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  A130508 (a (n - 3) + 5).toNat

end

end A080031.P17311411111013733121

namespace A080031

/-- `A130508(a(n-3)+5)` -/
def P17311411111013733121.Spec : Prop :=
  ∀ n, P17311411111013733121.a n = A080031 n

end A080031

/-! ## A080031.P7123293697038008870

`A064429(A080030(n))`
-/

namespace A080031.P7123293697038008870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (A080030 n).toNat

end

end A080031.P7123293697038008870

namespace A080031

/-- `A064429(A080030(n))` -/
def P7123293697038008870.Spec : Prop :=
  ∀ n, P7123293697038008870.a n = A080031 n

end A080031

/-! ## A080031.P10796343952629857939

`A023443(A080029(n+1))`
-/

namespace A080031.P10796343952629857939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A080029 (n + 1)).toNat

end

end A080031.P10796343952629857939

namespace A080031

/-- `A023443(A080029(n+1))` -/
def P10796343952629857939.Spec : Prop :=
  ∀ n, P10796343952629857939.a n = A080031 n

end A080031

/-! ## A080031.P13445326281474247030

`filter[A249693(n), A011655(#)]`
-/

namespace A080031.P13445326281474247030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249693 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A080031.P13445326281474247030

namespace A080031

/-- `filter[A249693(n), A011655(#)]` -/
def P13445326281474247030.Spec : Prop :=
  ∀ n, P13445326281474247030.a n = A080031 n

end A080031

/-! ## A080031.P4898459929131834958

`A300076(A367705(n))`
-/

namespace A080031.P4898459929131834958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A367705 n).toNat

end

end A080031.P4898459929131834958

namespace A080031

/-- `A300076(A367705(n))` -/
def P4898459929131834958.Spec : Prop :=
  ∀ n, P4898459929131834958.a n = A080031 n

end A080031

/-! ## A080031.P8828928804289254641

`A271519(A347838(n+1))`
-/

namespace A080031.P8828928804289254641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271519 (A347838 (n + 1)).toNat

end

end A080031.P8828928804289254641

namespace A080031

/-- `A271519(A347838(n+1))` -/
def P8828928804289254641.Spec : Prop :=
  ∀ n, P8828928804289254641.a n = A080031 n

end A080031

/-!
# A080032: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is even".

The programs for A080032, the canonical program `A080032.P7814379876652041634` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080032 has offset 0).

The definition of A080032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080032.P7814379876652041634

`ogf((2x+4x^2+x^3+6x^4+3x^5+8x^7-x^9+2x^10-3x^11)/(1-2x^4+x^8))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080032

/-- `ogf((2x+4x^2+x^3+6x^4+3x^5+8x^7-x^9+2x^10-3x^11)/(1-2x^4+x^8))` -/
def P7814379876652041634.Spec : Prop :=
  ∀ n, P7814379876652041634.a n = A080032 n

theorem P7814379876652041634.correct : P7814379876652041634.Spec := by
  intro n
  simp only [A080032]

end A080032

/-! ## A080032.P3007929905764590988

`A079313(1+n)-1`
-/

namespace A080032.P3007929905764590988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079313 (1 + n) - 1

end

end A080032.P3007929905764590988

namespace A080032

/-- `A079313(1+n)-1` -/
def P3007929905764590988.Spec : Prop :=
  ∀ n, P3007929905764590988.a n = A080032 n

end A080032

/-! ## A080032.P12368111579998791137

`A023443(A079313(n+1))`
-/

namespace A080032.P12368111579998791137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A079313 (n + 1)).toNat

end

end A080032.P12368111579998791137

namespace A080032

/-- `A023443(A079313(n+1))` -/
def P12368111579998791137.Spec : Prop :=
  ∀ n, P12368111579998791137.a n = A080032 n

end A080032

/-!
# A080034: a(n) is taken to be the smallest positive integer not already present which is consistent with the condition "n is a member of the sequence if and only if a(n) is congruent to 3 mod 4".

The programs for A080034, there is no canonical definition to state claims against.
-/

/-! ## A080034.P3148029922124190823

`A080033(1+n)-1`
-/

namespace A080034.P3148029922124190823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080033 (1 + n) - 1

end

end A080034.P3148029922124190823

/-! ## A080034.P598754335147231465

`Δ[∑[A080033(n)]-n]`
-/

namespace A080034.P598754335147231465
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080033 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080034.P598754335147231465

/-! ## A080034.P2633261689654719613

`A023443(A080033(n+1))`
-/

namespace A080034.P2633261689654719613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A080033 (n + 1)).toNat

end

end A080034.P2633261689654719613

/-!
# A080035: "Orderly" Friedman numbers (or "good" or "nice" Friedman numbers): Friedman numbers (A036057) where the construction digits are used in the proper order.

The programs for A080035, there is no canonical definition to state claims against.
-/

/-! ## A080035.P5361072223870986703

`A280390(A376354(n+1)+A153178(n))`
-/

namespace A080035.P5361072223870986703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280390 (A376354 (n + 1) + A153178 n).toNat

end

end A080035.P5361072223870986703

/-!
# A080036: a(n) = n + round(sqrt(2*n)) + 1.

The programs for A080036, the canonical program `A080036.P11409306155101807946` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080036 has offset 0).

The definition of A080036 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+round(sqrt(2*n))+1` (program `A080036.P11409306155101807946`, by `A080036.P11409306155101807946.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080036.P11409306155101807946

`n+round(sqrt(2*n))+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080036

/-- `n+round(sqrt(2*n))+1` -/
def P11409306155101807946.Spec : Prop :=
  ∀ n, P11409306155101807946.a n = A080036 n

theorem P11409306155101807946.correct : P11409306155101807946.Spec := by
  intro n
  simp only [A080036]

end A080036

/-! ## A080036.P11445982803703700364

`∑[runs[1+T(n-1,k)]]` with `a(0)=0`
-/

namespace A080036.P11445982803703700364
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  1 + SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080036.P11445982803703700364

namespace A080036

/-- `∑[runs[1+T(n-1,k)]]` -/
def P11445982803703700364.Spec : Prop :=
  ∀ n, (P11445982803703700364.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P2738087883335496936

`eq[0, abs(T(n-1,k))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A080036.P2738087883335496936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080036.P2738087883335496936

namespace A080036

/-- `eq[0, abs(T(n-1,k))]` -/
def P2738087883335496936.Spec : Prop :=
  ∀ n, (P2738087883335496936.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P13923259790393561246

`eq[0, T(n-1,k)²]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A080036.P13923259790393561246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  SequenceMachineLib.triUp f2 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080036.P13923259790393561246

namespace A080036

/-- `eq[0, T(n-1,k)²]` -/
def P13923259790393561246.Spec : Prop :=
  ∀ n, (P13923259790393561246.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P10551483476249778239

`eq[0, -T(n-1,k)]` with `a(0)=4, a(1)=0, a(2)=1`
-/

namespace A080036.P10551483476249778239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 0, 1] fun n f2 =>
  -SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080036.P10551483476249778239

namespace A080036

/-- `eq[0, -T(n-1,k)]` -/
def P10551483476249778239.Spec : Prop :=
  ∀ n, (P10551483476249778239.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P9647146996526887728

`∑[T(n-1,k)!]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=1`
-/

namespace A080036.P9647146996526887728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 1] fun n f1 =>
  Nat.factorial (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080036.P9647146996526887728

namespace A080036

/-- `∑[T(n-1,k)!]` -/
def P9647146996526887728.Spec : Prop :=
  ∀ n, (P9647146996526887728.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P9334829552615846545

`lt[abs(T(n-1,k)), 2]` with `a(0)=2, a(1)=0, a(2)=3`
-/

namespace A080036.P9334829552615846545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 3] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A080036.P9334829552615846545

namespace A080036

/-- `lt[abs(T(n-1,k)), 2]` -/
def P9334829552615846545.Spec : Prop :=
  ∀ n, (P9334829552615846545.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P2362360631704795905

`eq[0, dr(T(n-1,k))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A080036.P2362360631704795905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.triUp f2 n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080036.P2362360631704795905

namespace A080036

/-- `eq[0, dr(T(n-1,k))]` -/
def P2362360631704795905.Spec : Prop :=
  ∀ n, (P2362360631704795905.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P3886102449487807488

`eq[0, floor(T(n-1,k))]` with `a(0)=1, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A080036.P3886102449487807488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080036.P3886102449487807488

namespace A080036

/-- `eq[0, floor(T(n-1,k))]` -/
def P3886102449487807488.Spec : Prop :=
  ∀ n, (P3886102449487807488.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P12446036012628948434

`lt[floor(T(n-1,k)), 2]` with `a(0)=2, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A080036.P12446036012628948434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A080036.P12446036012628948434

namespace A080036

/-- `lt[floor(T(n-1,k)), 2]` -/
def P12446036012628948434.Spec : Prop :=
  ∀ n, (P12446036012628948434.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P11932760145690002857

`comp[∑[runs[row(n)]]]+1`
-/

namespace A080036.P11932760145690002857
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A080036.P11932760145690002857

namespace A080036

/-- `comp[∑[runs[row(n)]]]+1` -/
def P11932760145690002857.Spec : Prop :=
  ∀ n, (P11932760145690002857.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P8665866925726823457

`lt[row(T(n-1,k)), 1]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A080036.P8665866925726823457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A080036.P8665866925726823457

namespace A080036

/-- `lt[row(T(n-1,k)), 1]` -/
def P8665866925726823457.Spec : Prop :=
  ∀ n, (P8665866925726823457.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P210351812768753855

`eq[0, round(T(n-1,k))]` with `a(0)=-1, a(1)=0, a(2)=-2`

`round` is left out, it is the identity on integers.
-/

namespace A080036.P210351812768753855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, -2] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080036.P210351812768753855

namespace A080036

/-- `eq[0, round(T(n-1,k))]` -/
def P210351812768753855.Spec : Prop :=
  ∀ n, (P210351812768753855.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P1357643605467739758

`comp[C(2+n, 2)]+1`
-/

namespace A080036.P1357643605467739758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + n) 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A080036.P1357643605467739758

namespace A080036

/-- `comp[C(2+n, 2)]+1` -/
def P1357643605467739758.Spec : Prop :=
  ∀ n, (P1357643605467739758.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P5989813701643594309

`eq[0, 3*T(n-1,k)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A080036.P5989813701643594309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  3 * SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080036.P5989813701643594309

namespace A080036

/-- `eq[0, 3*T(n-1,k)]` -/
def P5989813701643594309.Spec : Prop :=
  ∀ n, (P5989813701643594309.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P14381233803116617966

`comp[a(n-1)+n]` with `a(0)=0, a(1)=2`
-/

namespace A080036.P14381233803116617966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A080036.P14381233803116617966

namespace A080036

/-- `comp[a(n-1)+n]` -/
def P14381233803116617966.Spec : Prop :=
  ∀ n, (P14381233803116617966.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P7062994374449042877

`∪[∑[n+1], comp[∑[n]]+1]`
-/

namespace A080036.P7062994374449042877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = x) n

end

end A080036.P7062994374449042877

namespace A080036

/-- `∪[∑[n+1], comp[∑[n]]+1]` -/
def P7062994374449042877.Spec : Prop :=
  ∀ n, (P7062994374449042877.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P12697704538606260063

`∑[char[a(n-1)+n]+1]` with `a(0)=1`
-/

namespace A080036.P12697704538606260063
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080036.P12697704538606260063

namespace A080036

/-- `∑[char[a(n-1)+n]+1]` -/
def P12697704538606260063.Spec : Prop :=
  ∀ n, (P12697704538606260063.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P9434087486873680726

`T(col(n), T(n-1,k))+T(n-1,k)+row(n)+1` with `a(0)=1`
-/

namespace A080036.P9434087486873680726
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + 1

end

end A080036.P9434087486873680726

namespace A080036

/-- `T(col(n), T(n-1,k))+T(n-1,k)+row(n)+1` -/
def P9434087486873680726.Spec : Prop :=
  ∀ n, (P9434087486873680726.a n : ℤ) = A080036 n

end A080036

/-! ## A080036.P15386845370664945488

`T(row(n), 2*T(n-1,k))+T(n-1,k)+row(n)+1` with `a(0)=1`
-/

namespace A080036.P15386845370664945488
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triRow n : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + 1

end

end A080036.P15386845370664945488

namespace A080036

/-- `T(row(n), 2*T(n-1,k))+T(n-1,k)+row(n)+1` -/
def P15386845370664945488.Spec : Prop :=
  ∀ n, (P15386845370664945488.a n : ℤ) = A080036 n

end A080036

/-!
# A080037: a(0)=2; for n > 0, a(n) = n + floor(sqrt(4n-3)) + 2.

The programs for A080037, the canonical program `A080037.P7803047585790766488` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080037 has offset 0).

The definition of A080037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080037.P5982155691516894008

`comp[floor(n/acot(n/4))]`
-/

namespace A080037.P5982155691516894008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / SequenceMachineLib.acot ((n : ℚ) / 4 : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080037.P5982155691516894008

namespace A080037

/-- `comp[floor(n/acot(n/4))]` -/
def P5982155691516894008.Spec : Prop :=
  ∀ n, (P5982155691516894008.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P13423750299902927374

`comp[∑[char[2]+ceil(n/2)]]`
-/

namespace A080037.P13423750299902927374
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ) + ⌈(n : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080037.P13423750299902927374

namespace A080037

/-- `comp[∑[char[2]+ceil(n/2)]]` -/
def P13423750299902927374.Spec : Prop :=
  ∀ n, (P13423750299902927374.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P13859227128685068801

`comp[∑[∑[n%2]+1]]+2`
-/

namespace A080037.P13859227128685068801
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2

end

end A080037.P13859227128685068801

namespace A080037

/-- `comp[∑[∑[n%2]+1]]+2` -/
def P13859227128685068801.Spec : Prop :=
  ∀ n, (P13859227128685068801.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P8029882886545646949

`comp[∑[∑[and(1, n)]+1]]+2`
-/

namespace A080037.P8029882886545646949
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2

end

end A080037.P8029882886545646949

namespace A080037

/-- `comp[∑[∑[and(1, n)]+1]]+2` -/
def P8029882886545646949.Spec : Prop :=
  ∀ n, (P8029882886545646949.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P15746783180416695812

`floor(record[sqrt(lcm(2, n))]+n+2)`
-/

namespace A080037.P15746783180416695812
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.lcm 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 2 : ℝ)⌋

end

end A080037.P15746783180416695812

namespace A080037

/-- `floor(record[sqrt(lcm(2, n))]+n+2)` -/
def P15746783180416695812.Spec : Prop :=
  ∀ n, P15746783180416695812.a n = A080037 n

end A080037

/-! ## A080037.P18418778957522938633

`ceil((sqrt(n)+1)²)+floor(acot(n))`
-/

namespace A080037.P18418778957522938633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (n : ℝ) + 1) ^ 2⌉ + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A080037.P18418778957522938633

namespace A080037

/-- `ceil((sqrt(n)+1)²)+floor(acot(n))` -/
def P18418778957522938633.Spec : Prop :=
  ∀ n, P18418778957522938633.a n = A080037 n

end A080037

/-! ## A080037.P5106013885735189693

`ceil((sqrt(n)+1)²)*ceil(acot(n))`
-/

namespace A080037.P5106013885735189693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (n : ℝ) + 1) ^ 2⌉ * ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A080037.P5106013885735189693

namespace A080037

/-- `ceil((sqrt(n)+1)²)*ceil(acot(n))` -/
def P5106013885735189693.Spec : Prop :=
  ∀ n, P5106013885735189693.a n = A080037 n

end A080037

/-! ## A080037.P7171543528461119067

`comp[a(n-2)+n]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A080037.P7171543528461119067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5] fun n f1 =>
  f1 (n - 2) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A080037.P7171543528461119067

namespace A080037

/-- `comp[a(n-2)+n]` -/
def P7171543528461119067.Spec : Prop :=
  ∀ n, (P7171543528461119067.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P15424183469051800382

`ceil((sqrt(n)+1)²)+C(2, n+2)`
-/

namespace A080037.P15424183469051800382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (n : ℝ) + 1) ^ 2⌉ + (Nat.choose 2 (n + 2) : ℤ)

end

end A080037.P15424183469051800382

namespace A080037

/-- `ceil((sqrt(n)+1)²)+C(2, n+2)` -/
def P15424183469051800382.Spec : Prop :=
  ∀ n, P15424183469051800382.a n = A080037 n

end A080037

/-! ## A080037.P3999442997401899895

`fp[a(n-2)+n]+n+2` with `a(0)=1, a(1)=2`
-/

namespace A080037.P3999442997401899895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 2) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + (n + 2)

end

end A080037.P3999442997401899895

namespace A080037

/-- `fp[a(n-2)+n]+n+2` -/
def P3999442997401899895.Spec : Prop :=
  ∀ n, (P3999442997401899895.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P17973082191665076711

`fp[∑[n²/(2*n+1)]]+n+1`
-/

namespace A080037.P17973082191665076711
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (2 * n + 1 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + (n + 1)

end

end A080037.P17973082191665076711

namespace A080037

/-- `fp[∑[n²/(2*n+1)]]+n+1` -/
def P17973082191665076711.Spec : Prop :=
  ∀ n, (P17973082191665076711.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P14580331919504440541

`comp[A024206(n+2)]+2`
-/

namespace A080037.P14580331919504440541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024206 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A080037.P14580331919504440541

namespace A080037

/-- `comp[A024206(n+2)]+2` -/
def P14580331919504440541.Spec : Prop :=
  ∀ n, (P14580331919504440541.a n : ℤ) = A080037 n

end A080037

/-! ## A080037.P16992876470778859224

`A267635(n)+A183866(n+1)`
-/

namespace A080037.P16992876470778859224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267635 n + A183866 (n + 1)

end

end A080037.P16992876470778859224

namespace A080037

/-- `A267635(n)+A183866(n+1)` -/
def P16992876470778859224.Spec : Prop :=
  ∀ n, P16992876470778859224.a n = A080037 n

end A080037

/-! ## A080037.P7803047585790766488

`A049068(n+1)-A240025(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080037

/-- `A049068(n+1)-A240025(n)` -/
def P7803047585790766488.Spec : Prop :=
  ∀ n, P7803047585790766488.a n = A080037 n

theorem P7803047585790766488.correct : P7803047585790766488.Spec := by
  intro n
  simp only [A080037]

end A080037

/-! ## A080037.P4173045369018918810

`A135668(A000194(A028391(n))+n+1)`
-/

namespace A080037.P4173045369018918810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135668 (A000194 (A028391 n).toNat + (n + 1 : ℤ)).toNat

end

end A080037.P4173045369018918810

namespace A080037

/-- `A135668(A000194(A028391(n))+n+1)` -/
def P4173045369018918810.Spec : Prop :=
  ∀ n, P4173045369018918810.a n = A080037 n

end A080037

/-! ## A080037.P4430072345862800216

`A000267(a(n-1))+n` with `a(0)=2`
-/

namespace A080037.P4430072345862800216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000267 (a (n - 1)).toNat + (n : ℤ)

end

end A080037.P4430072345862800216

namespace A080037

/-- `A000267(a(n-1))+n` -/
def P4430072345862800216.Spec : Prop :=
  ∀ n, P4430072345862800216.a n = A080037 n

end A080037

/-! ## A080037.P15633381684149859956

`A055086(a(n-1))+n+1` with `a(0)=2`
-/

namespace A080037.P15633381684149859956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A055086 (a (n - 1)).toNat + (n + 1 : ℤ)

end

end A080037.P15633381684149859956

namespace A080037

/-- `A055086(a(n-1))+n+1` -/
def P15633381684149859956.Spec : Prop :=
  ∀ n, P15633381684149859956.a n = A080037 n

end A080037

/-! ## A080037.P18314320298171378510

`A000267(A002620(A360924(n)))+n+1`
-/

namespace A080037.P18314320298171378510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A002620 (A360924 n).toNat).toNat + (n + 1 : ℤ)

end

end A080037.P18314320298171378510

namespace A080037

/-- `A000267(A002620(A360924(n)))+n+1` -/
def P18314320298171378510.Spec : Prop :=
  ∀ n, P18314320298171378510.a n = A080037 n

end A080037

/-! ## A080037.P2614715140701022120

`A049068(n+1)-A167752(n)²`
-/

namespace A080037.P2614715140701022120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049068 (n + 1) - A167752 n ^ 2

end

end A080037.P2614715140701022120

namespace A080037

/-- `A049068(n+1)-A167752(n)²` -/
def P2614715140701022120.Spec : Prop :=
  ∀ n, P2614715140701022120.a n = A080037 n

end A080037

/-!
# A080038: Start with a(1)=3; apply 3 -> 343, 4 -> 3443; iterate.

The programs for A080038, there is no canonical definition to state claims against.
-/

/-! ## A080038.P7157863011716991801

`Δ[A080753(1+n)]`
-/

namespace A080038.P7157863011716991801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080753 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080038.P7157863011716991801

/-! ## A080038.P6704161956809844460

`Δ[A284941(n+1)]+2`
-/

namespace A080038.P6704161956809844460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A080038.P6704161956809844460

/-! ## A080038.P5129978228524056994

`Δ[A285375(n+1)]+2`
-/

namespace A080038.P5129978228524056994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285375 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A080038.P5129978228524056994

/-! ## A080038.P17250151868876660012

`A019466(Δ[A284941(n+1)])`
-/

namespace A080038.P17250151868876660012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019466 (f1 (n + 1) - f1 n).toNat

end

end A080038.P17250151868876660012

/-! ## A080038.P16180856662235332950

`A080753(n+2)-A080753(n+1)`
-/

namespace A080038.P16180856662235332950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080753 (n + 2) - A080753 (n + 1)

end

end A080038.P16180856662235332950

/-! ## A080038.P1784559174542220500

`A133621(A284941(n+2)%A284941(n+1))`
-/

namespace A080038.P1784559174542220500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133621 (Int.tmod (A284941 (n + 2)) (A284941 (n + 1))).toNat

end

end A080038.P1784559174542220500

/-! ## A080038.P10891741495469245925

`4-A284939(A284931(n+1))`
-/

namespace A080038.P10891741495469245925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A284939 (A284931 (n + 1)).toNat

end

end A080038.P10891741495469245925

/-!
# A080039: a(n) = floor((1+sqrt(2))^n).

The programs for A080039, the canonical program `A080039.P5257670102986030557` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080039 has offset 0).

The definition of A080039 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 262 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080039.P15031381293942374359

`ogf((1-x^2+2x^3)/(1-2x-2x^2+2x^3+x^4))`
-/

namespace A080039.P15031381293942374359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 2] [1, -2, -2, 2, 1] n

end

end A080039.P15031381293942374359

namespace A080039

/-- `ogf((1-x^2+2x^3)/(1-2x-2x^2+2x^3+x^4))` -/
def P15031381293942374359.Spec : Prop :=
  ∀ n, P15031381293942374359.a n = A080039 n

end A080039

/-! ## A080039.P5257670102986030557

`xor(3, 2*a(n-1)+a(n-2)+1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080039

/-- `xor(3, 2*a(n-1)+a(n-2)+1)` -/
def P5257670102986030557.Spec : Prop :=
  ∀ n, (P5257670102986030557.a n : ℤ) = A080039 n

theorem P5257670102986030557.correct : P5257670102986030557.Spec := by
  intro n
  simp only [A080039]

end A080039

/-! ## A080039.P4540246928093784556

`a(n-2)+2*(a(n-1)+n%2)` with `a(0)=1, a(1)=2`
-/

namespace A080039.P4540246928093784556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + 2 * (a (n - 1) + n % 2)

end

end A080039.P4540246928093784556

namespace A080039

/-- `a(n-2)+2*(a(n-1)+n%2)` -/
def P4540246928093784556.Spec : Prop :=
  ∀ n, (P4540246928093784556.a n : ℤ) = A080039 n

end A080039

/-! ## A080039.P13857598957018289195

`A100227(n)+n%2`
-/

namespace A080039.P13857598957018289195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 n + ((n % 2 : ℕ) : ℤ)

end

end A080039.P13857598957018289195

namespace A080039

/-- `A100227(n)+n%2` -/
def P13857598957018289195.Spec : Prop :=
  ∀ n, P13857598957018289195.a n = A080039 n

end A080039

/-! ## A080039.P3186506903821808514

`A182143(n)-and(1, n)`
-/

namespace A080039.P3186506903821808514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182143 n - (Nat.land 1 n : ℤ)

end

end A080039.P3186506903821808514

namespace A080039

/-- `A182143(n)-and(1, n)` -/
def P3186506903821808514.Spec : Prop :=
  ∀ n, P3186506903821808514.a n = A080039 n

end A080039

/-! ## A080039.P951472905047809465

`A002203(n)-char[2*n]`
-/

namespace A080039.P951472905047809465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A080039.P951472905047809465

namespace A080039

/-- `A002203(n)-char[2*n]` -/
def P951472905047809465.Spec : Prop :=
  ∀ n, P951472905047809465.a n = A080039 n

end A080039

/-! ## A080039.P15623259828776669947

`abs(2-A124696(n))+1-char[2*n]`
-/

namespace A080039.P15623259828776669947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A124696 n| + 1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A080039.P15623259828776669947

namespace A080039

/-- `abs(2-A124696(n))+1-char[2*n]` -/
def P15623259828776669947.Spec : Prop :=
  ∀ n, P15623259828776669947.a n = A080039 n

end A080039

/-! ## A080039.P3601728371285285775

`A100227(n)+A000035(n)`
-/

namespace A080039.P3601728371285285775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 n + A000035 n

end

end A080039.P3601728371285285775

namespace A080039

/-- `A100227(n)+A000035(n)` -/
def P3601728371285285775.Spec : Prop :=
  ∀ n, P3601728371285285775.a n = A080039 n

end A080039

/-! ## A080039.P7899951154146959845

`A182143(n)-A000035(n)`
-/

namespace A080039.P7899951154146959845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182143 n - A000035 n

end

end A080039.P7899951154146959845

namespace A080039

/-- `A182143(n)-A000035(n)` -/
def P7899951154146959845.Spec : Prop :=
  ∀ n, P7899951154146959845.a n = A080039 n

end A080039

/-! ## A080039.P8091766536381031615

`A124696(n)-A134451(n)`
-/

namespace A080039.P8091766536381031615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124696 n - A134451 n

end

end A080039.P8091766536381031615

namespace A080039

/-- `A124696(n)-A134451(n)` -/
def P8091766536381031615.Spec : Prop :=
  ∀ n, P8091766536381031615.a n = A080039 n

end A080039

/-! ## A080039.P13493362293558619816

`xor(A010693(n), A051927(n))`
-/

namespace A080039.P13493362293558619816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010693 n) (A051927 n)

end

end A080039.P13493362293558619816

namespace A080039

/-- `xor(A010693(n), A051927(n))` -/
def P13493362293558619816.Spec : Prop :=
  ∀ n, P13493362293558619816.a n = A080039 n

end A080039

/-! ## A080039.P13271215093712142280

`xor(A010674(n), A100227(n))`
-/

namespace A080039.P13271215093712142280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010674 n) (A100227 n)

end

end A080039.P13271215093712142280

namespace A080039

/-- `xor(A010674(n), A100227(n))` -/
def P13271215093712142280.Spec : Prop :=
  ∀ n, P13271215093712142280.a n = A080039 n

end A080039

/-! ## A080039.P2698617667027499803

`A100227(n)+Δ[A004526(n)]`
-/

namespace A080039.P2698617667027499803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 n + (f1 (n + 1) - f1 n)

end

end A080039.P2698617667027499803

namespace A080039

/-- `A100227(n)+Δ[A004526(n)]` -/
def P2698617667027499803.Spec : Prop :=
  ∀ n, P2698617667027499803.a n = A080039 n

end A080039

/-! ## A080039.P99409390371398180

`A097076(n)+A033539(n+1)`
-/

namespace A080039.P99409390371398180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097076 n + A033539 (n + 1)

end

end A080039.P99409390371398180

namespace A080039

/-- `A097076(n)+A033539(n+1)` -/
def P99409390371398180.Spec : Prop :=
  ∀ n, P99409390371398180.a n = A080039 n

end A080039

/-! ## A080039.P6351320993974186099

`A051927(n)-A168361(n+1)`
-/

namespace A080039.P6351320993974186099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051927 n - A168361 (n + 1)

end

end A080039.P6351320993974186099

namespace A080039

/-- `A051927(n)-A168361(n+1)` -/
def P6351320993974186099.Spec : Prop :=
  ∀ n, P6351320993974186099.a n = A080039 n

end A080039

/-! ## A080039.P6006167522118647495

`A000034(n)+A002203(n)-2`
-/

namespace A080039.P6006167522118647495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (A002203 n - 2)

end

end A080039.P6006167522118647495

namespace A080039

/-- `A000034(n)+A002203(n)-2` -/
def P6006167522118647495.Spec : Prop :=
  ∀ n, P6006167522118647495.a n = A080039 n

end A080039

/-! ## A080039.P15166385761213515413

`A100227(n)+A010673(n)/2`
-/

namespace A080039.P15166385761213515413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100227 n : ℚ) + (A010673 n : ℚ) / 2

end

end A080039.P15166385761213515413

namespace A080039

/-- `A100227(n)+A010673(n)/2` -/
def P15166385761213515413.Spec : Prop :=
  ∀ n, P15166385761213515413.a n = (A080039 n : ℚ)

end A080039

/-! ## A080039.P589882606374851398

`A182143(n)-A010673(n)/2`
-/

namespace A080039.P589882606374851398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182143 n : ℚ) - (A010673 n : ℚ) / 2

end

end A080039.P589882606374851398

namespace A080039

/-- `A182143(n)-A010673(n)/2` -/
def P589882606374851398.Spec : Prop :=
  ∀ n, P589882606374851398.a n = (A080039 n : ℚ)

end A080039

/-! ## A080039.P11100244136565770277

`2*A001333(n)-A056594(n)²`
-/

namespace A080039.P11100244136565770277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 n - A056594 n ^ 2

end

end A080039.P11100244136565770277

namespace A080039

/-- `2*A001333(n)-A056594(n)²` -/
def P11100244136565770277.Spec : Prop :=
  ∀ n, P11100244136565770277.a n = A080039 n

end A080039

/-! ## A080039.P9746467587599252626

`2*A002965(2*n+1)-A003815(2*n+1)`
-/

namespace A080039.P9746467587599252626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002965 (2 * n + 1) - A003815 (2 * n + 1)

end

end A080039.P9746467587599252626

namespace A080039

/-- `2*A002965(2*n+1)-A003815(2*n+1)` -/
def P9746467587599252626.Spec : Prop :=
  ∀ n, P9746467587599252626.a n = A080039 n

end A080039

/-!
# A080040: a(n) = 2*a(n-1) + 2*a(n-2) for n > 1; a(0)=2, a(1)=2.

The programs for A080040, the canonical program `A080040.P13554563392356567984` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080040 has offset 0).

The definition of A080040 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2*a(n-2)` (program `A080040.P13554563392356567984`, by `A080040.P13554563392356567984.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080040.P17025714397435794572

`ogf((2-2x)/(1-2x-2x^2))`
-/

namespace A080040.P17025714397435794572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2] [1, -2, -2] n

end

end A080040.P17025714397435794572

namespace A080040

/-- `ogf((2-2x)/(1-2x-2x^2))` -/
def P17025714397435794572.Spec : Prop :=
  ∀ n, P17025714397435794572.a n = A080040 n

/-- Found by the tactic `generating_function`. -/
theorem P17025714397435794572.correct : P17025714397435794572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080040, Nat.add_sub_cancel, A080040.P17025714397435794572.a, A080040.P13554563392356567984.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080040

/-! ## A080040.P13554563392356567984

`2*a(n-1)+2*a(n-2)` with `a(0)=2, a(1)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080040

/-- `2*a(n-1)+2*a(n-2)` -/
def P13554563392356567984.Spec : Prop :=
  ∀ n, (P13554563392356567984.a n : ℤ) = A080040 n

theorem P13554563392356567984.correct : P13554563392356567984.Spec := by
  intro n
  simp only [A080040]

end A080040

/-! ## A080040.P8830346661368973750

`2*A026150(n)`
-/

namespace A080040.P8830346661368973750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026150 n

end

end A080040.P8830346661368973750

namespace A080040

/-- `2*A026150(n)` -/
def P8830346661368973750.Spec : Prop :=
  ∀ n, P8830346661368973750.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8830346661368973750.correct : P8830346661368973750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P8830346661368973750.a, A080040.P13554563392356567984.a] [A026150, A026150.P9924932656140297593.a]

end A080040

/-! ## A080040.P6246981734242103439

`2*2^floor(n/2)*A002531(n)`
-/

namespace A080040.P6246981734242103439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (A002531 n : ℚ)

end

end A080040.P6246981734242103439

namespace A080040

/-- `2*2^floor(n/2)*A002531(n)` -/
def P6246981734242103439.Spec : Prop :=
  ∀ n, P6246981734242103439.a n = (A080040 n : ℚ)

end A080040

/-! ## A080040.P9093818232368735500

`2*(a(n-1)+a(n-2))` with `a(0)=2, a(1)=2`
-/

namespace A080040.P9093818232368735500
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A080040.P9093818232368735500

namespace A080040

/-- `2*(a(n-1)+a(n-2))` -/
def P9093818232368735500.Spec : Prop :=
  ∀ n, (P9093818232368735500.a n : ℤ) = A080040 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9093818232368735500.correct : P9093818232368735500.Spec := by
  intro n
  simp only [A080040, Nat.add_sub_cancel, A080040.P9093818232368735500.a, A080040.P13554563392356567984.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A080040

/-! ## A080040.P11728356736277472651

`(1+sqrt(3))^n+(1-sqrt(3))^n`
-/

namespace A080040.P11728356736277472651
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + Real.sqrt (3 : ℝ)) ^ n + (1 - Real.sqrt (3 : ℝ)) ^ n

end

end A080040.P11728356736277472651

namespace A080040

/-- `(1+sqrt(3))^n+(1-sqrt(3))^n` -/
def P11728356736277472651.Spec : Prop :=
  ∀ n, P11728356736277472651.a n = (A080040 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11728356736277472651.correct : P11728356736277472651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A080040, Nat.add_sub_cancel, A080040.P11728356736277472651.a, A080040.P13554563392356567984.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A080040, Nat.add_sub_cancel, A080040.P11728356736277472651.a, A080040.P13554563392356567984.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A080040

/-! ## A080040.P13546730900314104413

`2*(a(n-1)-floor(-a(n-2)))` with `a(0)=2, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A080040.P13546730900314104413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A080040.P13546730900314104413

namespace A080040

/-- `2*(a(n-1)-floor(-a(n-2)))` -/
def P13546730900314104413.Spec : Prop :=
  ∀ n, P13546730900314104413.a n = A080040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13546730900314104413.correct : P13546730900314104413.Spec := by
  sequence_tactic Tactics.keepers_merged [A080040] [A080040.P13546730900314104413.a, A080040.P13554563392356567984.a] []

end A080040

/-! ## A080040.P1380891723190150877

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=2, a(1)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A080040.P1380891723190150877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A080040.P1380891723190150877

namespace A080040

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P1380891723190150877.Spec : Prop :=
  ∀ n, P1380891723190150877.a n = A080040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1380891723190150877.correct : P1380891723190150877.Spec := by
  sequence_tactic Tactics.keepers_merged [A080040] [A080040.P1380891723190150877.a, A080040.P13554563392356567984.a] []

end A080040

/-! ## A080040.P15101310971106846817

`2*(a(n-1)-round(-a(n-2)))` with `a(0)=2, a(1)=2`

`round` is left out, it is the identity on integers.
-/

namespace A080040.P15101310971106846817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A080040.P15101310971106846817

namespace A080040

/-- `2*(a(n-1)-round(-a(n-2)))` -/
def P15101310971106846817.Spec : Prop :=
  ∀ n, P15101310971106846817.a n = A080040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15101310971106846817.correct : P15101310971106846817.Spec := by
  sequence_tactic Tactics.keepers_merged [A080040] [A080040.P15101310971106846817.a, A080040.P13554563392356567984.a] []

end A080040

/-! ## A080040.P9214346823589105430

`∑{#}[floor(n/2), C(n, 2*#)*3^#*2]`
-/

namespace A080040.P9214346823589105430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n (2 * k) * 3 ^ k * 2

end

end A080040.P9214346823589105430

namespace A080040

/-- `∑{#}[floor(n/2), C(n, 2*#)*3^#*2]` -/
def P9214346823589105430.Spec : Prop :=
  ∀ n, (P9214346823589105430.a n : ℤ) = A080040 n

end A080040

/-! ## A080040.P4505126672324030167

`(a(n-1)+a(n-2))/(1-1/2)` with `a(0)=2, a(1)=2`
-/

namespace A080040.P4505126672324030167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 2] fun n a =>
  (a (n - 1) + a (n - 2)) / (1 - (1 : ℚ) / 2)

end

end A080040.P4505126672324030167

namespace A080040

/-- `(a(n-1)+a(n-2))/(1-1/2)` -/
def P4505126672324030167.Spec : Prop :=
  ∀ n, P4505126672324030167.a n = (A080040 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4505126672324030167.correct : P4505126672324030167.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080040] [A080040.P4505126672324030167.a, A080040.P13554563392356567984.a] []

end A080040

/-! ## A080040.P17166907304523868153

`a(n-2)+a(n-1)+a(n-2)+a(n-1)` with `a(0)=2, a(1)=2`
-/

namespace A080040.P17166907304523868153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 2) + a (n - 1) + (a (n - 2) + a (n - 1))

end

end A080040.P17166907304523868153

namespace A080040

/-- `a(n-2)+a(n-1)+a(n-2)+a(n-1)` -/
def P17166907304523868153.Spec : Prop :=
  ∀ n, (P17166907304523868153.a n : ℤ) = A080040 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17166907304523868153.correct : P17166907304523868153.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080040] [A080040.P17166907304523868153.a, A080040.P13554563392356567984.a] []

end A080040

/-! ## A080040.P12751331490069789524

`2*Δ[A002605(n)]`
-/

namespace A080040.P12751331490069789524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A080040.P12751331490069789524

namespace A080040

/-- `2*Δ[A002605(n)]` -/
def P12751331490069789524.Spec : Prop :=
  ∀ n, P12751331490069789524.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12751331490069789524.correct : P12751331490069789524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P12751331490069789524.f1, A080040.P12751331490069789524.a, A080040.P13554563392356567984.a] [A002605, A002605.P4908228614026404610.a]

end A080040

/-! ## A080040.P6368011762516236645

`2*A160572(Δ[n²])`
-/

namespace A080040.P6368011762516236645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160572 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A080040.P6368011762516236645

namespace A080040

/-- `2*A160572(Δ[n²])` -/
def P6368011762516236645.Spec : Prop :=
  ∀ n, P6368011762516236645.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6368011762516236645.correct : P6368011762516236645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P6368011762516236645.f1, A080040.P6368011762516236645.a, A080040.P13554563392356567984.a] [A160572, A160572.P1110752825214206468.a]

end A080040

/-! ## A080040.P8795344233274158484

`2*round(A080041(n)/2)`
-/

namespace A080040.P8795344233274158484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway ((A080041 n : ℚ) / 2)

end

end A080040.P8795344233274158484

namespace A080040

/-- `2*round(A080041(n)/2)` -/
def P8795344233274158484.Spec : Prop :=
  ∀ n, P8795344233274158484.a n = A080040 n

end A080040

/-! ## A080040.P12075561489320767028

`2*A160444(2*(n+1))`
-/

namespace A080040.P12075561489320767028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160444 (2 * (n + 1))

end

end A080040.P12075561489320767028

namespace A080040

/-- `2*A160444(2*(n+1))` -/
def P12075561489320767028.Spec : Prop :=
  ∀ n, P12075561489320767028.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12075561489320767028.correct : P12075561489320767028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P12075561489320767028.a, A080040.P13554563392356567984.a] [A160444, A160444.P2044926504439289589.a]

end A080040

/-! ## A080040.P8484939057652251829

`A002531(n)*A016116(n+2)`
-/

namespace A080040.P8484939057652251829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 n * A016116 (n + 2)

end

end A080040.P8484939057652251829

namespace A080040

/-- `A002531(n)*A016116(n+2)` -/
def P8484939057652251829.Spec : Prop :=
  ∀ n, P8484939057652251829.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8484939057652251829.correct : P8484939057652251829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P8484939057652251829.a, A080040.P13554563392356567984.a] [A002531, A002531.P4762918667796212619.a, A016116, A016116.P661627231399665482.a]

end A080040

/-! ## A080040.P9091080009246172719

`2*(A005666(n)-A108898(n))`
-/

namespace A080040.P9091080009246172719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005666 n - A108898 n)

end

end A080040.P9091080009246172719

namespace A080040

/-- `2*(A005666(n)-A108898(n))` -/
def P9091080009246172719.Spec : Prop :=
  ∀ n, P9091080009246172719.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9091080009246172719.correct : P9091080009246172719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P9091080009246172719.a, A080040.P13554563392356567984.a] [A005666, A005666.P9289590962323084017.a, A108898, A108898.P15159264365950637402.a]

end A080040

/-! ## A080040.P7417423311514195678

`2*A002531(n)*A016116(n)`
-/

namespace A080040.P7417423311514195678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002531 n * A016116 n)

end

end A080040.P7417423311514195678

namespace A080040

/-- `2*A002531(n)*A016116(n)` -/
def P7417423311514195678.Spec : Prop :=
  ∀ n, P7417423311514195678.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7417423311514195678.correct : P7417423311514195678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P7417423311514195678.a, A080040.P13554563392356567984.a] [A002531, A002531.P4762918667796212619.a, A016116, A016116.P661627231399665482.a]

end A080040

/-! ## A080040.P8933879679651838817

`2*(A002605(n+1)-A002605(n))`
-/

namespace A080040.P8933879679651838817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002605 (n + 1) - A002605 n)

end

end A080040.P8933879679651838817

namespace A080040

/-- `2*(A002605(n+1)-A002605(n))` -/
def P8933879679651838817.Spec : Prop :=
  ∀ n, P8933879679651838817.a n = A080040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8933879679651838817.correct : P8933879679651838817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080040] [A080040.P8933879679651838817.a, A080040.P13554563392356567984.a] [A002605, A002605.P4908228614026404610.a]

end A080040

/-!
# A080041: a(n) = floor((1+sqrt(3))^n).

The programs for A080041, the canonical program `A080041.P13302301843660589265` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080041 has offset 0).

The definition of A080041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080041.P13302301843660589265

`A080040(n)-(1+(-1)^n)/2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080041

/-- `A080040(n)-(1+(-1)^n)/2` -/
def P13302301843660589265.Spec : Prop :=
  ∀ n, P13302301843660589265.a n = (A080041 n : ℚ)

end A080041

/-! ## A080041.P9064612030409053037

`ogf((1+2x^3)/(1-2x-3x^2+2x^3+2x^4))`
-/

namespace A080041.P9064612030409053037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2] [1, -2, -3, 2, 2] n

end

end A080041.P9064612030409053037

namespace A080041

/-- `ogf((1+2x^3)/(1-2x-3x^2+2x^3+2x^4))` -/
def P9064612030409053037.Spec : Prop :=
  ∀ n, P9064612030409053037.a n = A080041 n

end A080041

/-! ## A080041.P17164826835070899391

`or(n, 2*(a(n-1)+a(n-2)))+1` with `a(0)=1, a(1)=2`
-/

namespace A080041.P17164826835070899391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lor n (2 * (a (n - 1) + a (n - 2))) + 1

end

end A080041.P17164826835070899391

namespace A080041

/-- `or(n, 2*(a(n-1)+a(n-2)))+1` -/
def P17164826835070899391.Spec : Prop :=
  ∀ n, (P17164826835070899391.a n : ℤ) = A080041 n

end A080041

/-! ## A080041.P13873325197027610794

`a(n%2)+2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A080041.P13873325197027610794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n % 2) + 2 * (a (n - 1) + a (n - 2))

end

end A080041.P13873325197027610794

namespace A080041

/-- `a(n%2)+2*(a(n-1)+a(n-2))` -/
def P13873325197027610794.Spec : Prop :=
  ∀ n, (P13873325197027610794.a n : ℤ) = A080041 n

end A080041

/-! ## A080041.P16122695527303807904

`a(and(1, n))+2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A080041.P16122695527303807904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Nat.land 1 n) + 2 * (a (n - 1) + a (n - 2))

end

end A080041.P16122695527303807904

namespace A080041

/-- `a(and(1, n))+2*(a(n-1)+a(n-2))` -/
def P16122695527303807904.Spec : Prop :=
  ∀ n, (P16122695527303807904.a n : ℤ) = A080041 n

end A080041

/-! ## A080041.P3110286492007822509

`gcd(2, n+1)+2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A080041.P3110286492007822509
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.gcd 2 (n + 1) + 2 * (a (n - 1) + a (n - 2))

end

end A080041.P3110286492007822509

namespace A080041

/-- `gcd(2, n+1)+2*(a(n-1)+a(n-2))` -/
def P3110286492007822509.Spec : Prop :=
  ∀ n, (P3110286492007822509.a n : ℤ) = A080041 n

end A080041

/-! ## A080041.P4932967502141653000

`A287594(n)-A052531(n)`
-/

namespace A080041.P4932967502141653000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287594 n - A052531 n

end

end A080041.P4932967502141653000

namespace A080041

/-- `A287594(n)-A052531(n)` -/
def P4932967502141653000.Spec : Prop :=
  ∀ n, P4932967502141653000.a n = A080041 n

end A080041

/-! ## A080041.P3921601950393156427

`A000035(n)+A080040(n)-1`
-/

namespace A080041.P3921601950393156427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (A080040 n - 1)

end

end A080041.P3921601950393156427

namespace A080041

/-- `A000035(n)+A080040(n)-1` -/
def P3921601950393156427.Spec : Prop :=
  ∀ n, P3921601950393156427.a n = A080041 n

end A080041

/-! ## A080041.P11000272834429250991

`A000034(n)+A080040(n)-2`
-/

namespace A080041.P11000272834429250991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (A080040 n - 2)

end

end A080041.P11000272834429250991

namespace A080041

/-- `A000034(n)+A080040(n)-2` -/
def P11000272834429250991.Spec : Prop :=
  ∀ n, P11000272834429250991.a n = A080041 n

end A080041

/-! ## A080041.P36772262952526793

`A080040(n)-A176895(2*(n+1))+1`
-/

namespace A080041.P36772262952526793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n - A176895 (2 * (n + 1)) + 1

end

end A080041.P36772262952526793

namespace A080041

/-- `A080040(n)-A176895(2*(n+1))+1` -/
def P36772262952526793.Spec : Prop :=
  ∀ n, P36772262952526793.a n = A080041 n

end A080041

/-! ## A080041.P13286303966208258859

`Δ[Δ[A052948(n)]]-A059841(n)`
-/

namespace A080041.P13286303966208258859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A059841 n

end

end A080041.P13286303966208258859

namespace A080041

/-- `Δ[Δ[A052948(n)]]-A059841(n)` -/
def P13286303966208258859.Spec : Prop :=
  ∀ n, P13286303966208258859.a n = A080041 n

end A080041

/-! ## A080041.P13833039418032869799

`floor(sqrt(A080040(2*n)))`
-/

namespace A080041.P13833039418032869799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A080040 (2 * n))

end

end A080041.P13833039418032869799

namespace A080041

/-- `floor(sqrt(A080040(2*n)))` -/
def P13833039418032869799.Spec : Prop :=
  ∀ n, P13833039418032869799.a n = A080041 n

end A080041

/-! ## A080041.P15725172737180108281

`floor(A028859(2*n)/A028859(n))`
-/

namespace A080041.P15725172737180108281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028859 (2 * n) : ℚ) / (A028859 n : ℚ)⌋

end

end A080041.P15725172737180108281

namespace A080041

/-- `floor(A028859(2*n)/A028859(n))` -/
def P15725172737180108281.Spec : Prop :=
  ∀ n, P15725172737180108281.a n = A080041 n

end A080041

/-! ## A080041.P3647515041567112577

`floor(A052945(2*n)/A052945(n))`
-/

namespace A080041.P3647515041567112577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A052945 (2 * n) : ℚ) / (A052945 n : ℚ)⌋

end

end A080041.P3647515041567112577

namespace A080041

/-- `floor(A052945(2*n)/A052945(n))` -/
def P3647515041567112577.Spec : Prop :=
  ∀ n, P3647515041567112577.a n = A080041 n

end A080041

/-! ## A080041.P11010004978192735977

`floor(A026150(2*n+1)/A026150(n+1))`
-/

namespace A080041.P11010004978192735977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026150 (2 * n + 1) : ℚ) / (A026150 (n + 1) : ℚ)⌋

end

end A080041.P11010004978192735977

namespace A080041

/-- `floor(A026150(2*n+1)/A026150(n+1))` -/
def P11010004978192735977.Spec : Prop :=
  ∀ n, P11010004978192735977.a n = A080041 n

end A080041

/-! ## A080041.P10901367705782629605

`floor(A080040(2*n+1)/A080040(n+1))`
-/

namespace A080041.P10901367705782629605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080040 (2 * n + 1) : ℚ) / (A080040 (n + 1) : ℚ)⌋

end

end A080041.P10901367705782629605

namespace A080041

/-- `floor(A080040(2*n+1)/A080040(n+1))` -/
def P10901367705782629605.Spec : Prop :=
  ∀ n, P10901367705782629605.a n = A080041 n

end A080041

/-! ## A080041.P219174453483504453

`floor(A155020(2*n+1)/A155020(n+1))`
-/

namespace A080041.P219174453483504453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155020 (2 * n + 1) : ℚ) / (A155020 (n + 1) : ℚ)⌋

end

end A080041.P219174453483504453

namespace A080041

/-- `floor(A155020(2*n+1)/A155020(n+1))` -/
def P219174453483504453.Spec : Prop :=
  ∀ n, P219174453483504453.a n = A080041 n

end A080041

/-! ## A080041.P5805934168430793747

`floor(A162562(2*n+1)/A162562(n+1))`
-/

namespace A080041.P5805934168430793747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A162562 (2 * n + 1) : ℚ) / (A162562 (n + 1) : ℚ)⌋

end

end A080041.P5805934168430793747

namespace A080041

/-- `floor(A162562(2*n+1)/A162562(n+1))` -/
def P5805934168430793747.Spec : Prop :=
  ∀ n, P5805934168430793747.a n = A080041 n

end A080041

/-! ## A080041.P9614712745541397969

`floor(A239171(2*(n+1))/A239171(n+2))`
-/

namespace A080041.P9614712745541397969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A239171 (2 * (n + 1)) : ℚ) / (A239171 (n + 2) : ℚ)⌋

end

end A080041.P9614712745541397969

namespace A080041

/-- `floor(A239171(2*(n+1))/A239171(n+2))` -/
def P9614712745541397969.Spec : Prop :=
  ∀ n, P9614712745541397969.a n = A080041 n

end A080041

/-!
# A080042: a(n) = 4*a(n-1)+3*a(n-2) for n>1, a(0)=2, a(1)=4.

The programs for A080042, the canonical program `A080042.P11704590359031019841` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080042 has offset 0).

The definition of A080042 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)` (program `A080042.P11704590359031019841`, by `A080042.P11704590359031019841.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080042.P6301537466537160412

`ogf((2-4x)/(1-4x-3x^2))`
-/

namespace A080042.P6301537466537160412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4] [1, -4, -3] n

end

end A080042.P6301537466537160412

namespace A080042

/-- `ogf((2-4x)/(1-4x-3x^2))` -/
def P6301537466537160412.Spec : Prop :=
  ∀ n, P6301537466537160412.a n = A080042 n

/-- Found by the tactic `generating_function`. -/
theorem P6301537466537160412.correct : P6301537466537160412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080042, Nat.add_sub_cancel, A080042.P6301537466537160412.a, A080042.P11704590359031019841.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080042

/-! ## A080042.P11704590359031019841

`4*a(n-1)+3*a(n-2)` with `a(0)=2, a(1)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080042

/-- `4*a(n-1)+3*a(n-2)` -/
def P11704590359031019841.Spec : Prop :=
  ∀ n, (P11704590359031019841.a n : ℤ) = A080042 n

theorem P11704590359031019841.correct : P11704590359031019841.Spec := by
  intro n
  simp only [A080042]

end A080042

/-! ## A080042.P4292024870011322587

`(2+sqrt(7))^n+(2-sqrt(7))^n`
-/

namespace A080042.P4292024870011322587
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 + Real.sqrt (7 : ℝ)) ^ n + (2 - Real.sqrt (7 : ℝ)) ^ n

end

end A080042.P4292024870011322587

namespace A080042

/-- `(2+sqrt(7))^n+(2-sqrt(7))^n` -/
def P4292024870011322587.Spec : Prop :=
  ∀ n, P4292024870011322587.a n = (A080042 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4292024870011322587.correct : P4292024870011322587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A080042, Nat.add_sub_cancel, A080042.P4292024870011322587.a, A080042.P11704590359031019841.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A080042, Nat.add_sub_cancel, A080042.P4292024870011322587.a, A080042.P11704590359031019841.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A080042

/-! ## A080042.P16537704272617903496

`2*A108851(n)`
-/

namespace A080042.P16537704272617903496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108851 n

end

end A080042.P16537704272617903496

namespace A080042

/-- `2*A108851(n)` -/
def P16537704272617903496.Spec : Prop :=
  ∀ n, P16537704272617903496.a n = A080042 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16537704272617903496.correct : P16537704272617903496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080042] [A080042.P16537704272617903496.a, A080042.P11704590359031019841.a] [A108851, A108851.P7866226238778174926.a]

end A080042

/-! ## A080042.P8514037980746685883

`∑{#}[n, C(n, #)*A127226(#)]`
-/

namespace A080042.P8514037980746685883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A127226 k

end

end A080042.P8514037980746685883

namespace A080042

/-- `∑{#}[n, C(n, #)*A127226(#)]` -/
def P8514037980746685883.Spec : Prop :=
  ∀ n, P8514037980746685883.a n = A080042 n

end A080042

/-! ## A080042.P2173175004097460861

`lcm(A010694(n), A108851(n))`
-/

namespace A080042.P2173175004097460861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010694 n) (A108851 n)

end

end A080042.P2173175004097460861

namespace A080042

/-- `lcm(A010694(n), A108851(n))` -/
def P2173175004097460861.Spec : Prop :=
  ∀ n, (P2173175004097460861.a n : ℤ) = A080042 n

end A080042

/-! ## A080042.P1107292023791819779

`2*(A122558(n)-A015530(n))`
-/

namespace A080042.P1107292023791819779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A122558 n - A015530 n)

end

end A080042.P1107292023791819779

namespace A080042

/-- `2*(A122558(n)-A015530(n))` -/
def P1107292023791819779.Spec : Prop :=
  ∀ n, P1107292023791819779.a n = A080042 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1107292023791819779.correct : P1107292023791819779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080042] [A080042.P1107292023791819779.a, A080042.P11704590359031019841.a] [A015530, A015530.P11160955813405680773.a, A122558, A122558.P17538861966145011951.a]

end A080042

/-! ## A080042.P1213660434496430511

`2*(A126473(n)-A106570(n))`
-/

namespace A080042.P1213660434496430511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126473 n - A106570 n)

end

end A080042.P1213660434496430511

namespace A080042

/-- `2*(A126473(n)-A106570(n))` -/
def P1213660434496430511.Spec : Prop :=
  ∀ n, P1213660434496430511.a n = A080042 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1213660434496430511.correct : P1213660434496430511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080042] [A080042.P1213660434496430511.a, A080042.P11704590359031019841.a] [A106570, A106570.P11024944614505999392.a, A126473, A126473.P14569683567544178466.a]

end A080042

/-! ## A080042.P15518508999426762278

`2*(A086901(n+1)+A015530(n))`
-/

namespace A080042.P15518508999426762278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A086901 (n + 1) + A015530 n)

end

end A080042.P15518508999426762278

namespace A080042

/-- `2*(A086901(n+1)+A015530(n))` -/
def P15518508999426762278.Spec : Prop :=
  ∀ n, P15518508999426762278.a n = A080042 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15518508999426762278.correct : P15518508999426762278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080042] [A080042.P15518508999426762278.a, A080042.P11704590359031019841.a] [A015530, A015530.P11160955813405680773.a, A086901, A086901.P11386476425234754782.a]

end A080042

/-!
# A080043: a(n)=floor((2+sqrt(7))^n).

The programs for A080043, the canonical program `A080043.P3858413600148906277` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080043 has offset 0).

The definition of A080043 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080043.P3858413600148906277

`4*a(n-1)+4*a(n-2)-4*a(n-3)-3*a(n-4)` with `a(0)=1, a(1)=4, a(2)=21, a(3)=100`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080043

/-- `4*a(n-1)+4*a(n-2)-4*a(n-3)-3*a(n-4)` -/
def P3858413600148906277.Spec : Prop :=
  ∀ n, P3858413600148906277.a n = A080043 n

theorem P3858413600148906277.correct : P3858413600148906277.Spec := by
  intro n
  simp only [A080043]

end A080043

/-! ## A080043.P6690340171102988928

`A080042(n)-(1+(-1)^n)/2`
-/

namespace A080043.P6690340171102988928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080042 n : ℚ) - (1 + (-1) ^ n : ℚ) / 2

end

end A080043.P6690340171102988928

namespace A080043

/-- `A080042(n)-(1+(-1)^n)/2` -/
def P6690340171102988928.Spec : Prop :=
  ∀ n, P6690340171102988928.a n = (A080043 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6690340171102988928.correct : P6690340171102988928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080043] [A080043.P6690340171102988928.a, A080043.P3858413600148906277.a] [A080042, A080042.P11704590359031019841.a]

end A080043

/-! ## A080043.P16016435958514836325

`ogf((1+x^2+4x^3)/(1-4x-4x^2+4x^3+3x^4))`
-/

namespace A080043.P16016435958514836325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 4] [1, -4, -4, 4, 3] n

end

end A080043.P16016435958514836325

namespace A080043

/-- `ogf((1+x^2+4x^3)/(1-4x-4x^2+4x^3+3x^4))` -/
def P16016435958514836325.Spec : Prop :=
  ∀ n, P16016435958514836325.a n = A080043 n

/-- Found by the tactic `generating_function`. -/
theorem P16016435958514836325.correct : P16016435958514836325.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080043, Nat.add_sub_cancel, A080043.P16016435958514836325.a, A080043.P3858413600148906277.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080043

/-! ## A080043.P5439762731011461538

`A000034(n)+A080042(n)-2`
-/

namespace A080043.P5439762731011461538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + (A080042 n - 2)

end

end A080043.P5439762731011461538

namespace A080043

/-- `A000034(n)+A080042(n)-2` -/
def P5439762731011461538.Spec : Prop :=
  ∀ n, P5439762731011461538.a n = A080043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5439762731011461538.correct : P5439762731011461538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080043] [A080043.P5439762731011461538.a, A080043.P3858413600148906277.a] [A000034, A000034.P10773112074177680709.a, A080042, A080042.P11704590359031019841.a]

end A080043

/-! ## A080043.P2735400823732178796

`xor(A010702(n)%4, A080042(n))`
-/

namespace A080043.P2735400823732178796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A010702 n) 4) (A080042 n)

end

end A080043.P2735400823732178796

namespace A080043

/-- `xor(A010702(n)%4, A080042(n))` -/
def P2735400823732178796.Spec : Prop :=
  ∀ n, P2735400823732178796.a n = A080043 n

end A080043

/-! ## A080043.P7898563279182285646

`A080041(n)+A080042(n)-A080040(n)`
-/

namespace A080043.P7898563279182285646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080041 n + (A080042 n - A080040 n)

end

end A080043.P7898563279182285646

namespace A080043

/-- `A080041(n)+A080042(n)-A080040(n)` -/
def P7898563279182285646.Spec : Prop :=
  ∀ n, P7898563279182285646.a n = A080043 n

end A080043

/-! ## A080043.P3401621678540440459

`floor(sqrt(A080042(2*n)))`
-/

namespace A080043.P3401621678540440459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A080042 (2 * n))

end

end A080043.P3401621678540440459

namespace A080043

/-- `floor(sqrt(A080042(2*n)))` -/
def P3401621678540440459.Spec : Prop :=
  ∀ n, P3401621678540440459.a n = A080043 n

end A080043

/-! ## A080043.P9091745436955594392

`floor(sqrt(A124999(2*n)))`
-/

namespace A080043.P9091745436955594392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A124999 (2 * n))

end

end A080043.P9091745436955594392

namespace A080043

/-- `floor(sqrt(A124999(2*n)))` -/
def P9091745436955594392.Spec : Prop :=
  ∀ n, P9091745436955594392.a n = A080043 n

end A080043

/-! ## A080043.P16361585999539165941

`floor(A126473(2*n)/A126473(n))`
-/

namespace A080043.P16361585999539165941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A126473 (2 * n) : ℚ) / (A126473 n : ℚ)⌋

end

end A080043.P16361585999539165941

namespace A080043

/-- `floor(A126473(2*n)/A126473(n))` -/
def P16361585999539165941.Spec : Prop :=
  ∀ n, P16361585999539165941.a n = A080043 n

end A080043

/-! ## A080043.P5165908466498950047

`floor(A080042(2*n+1)/A080042(n+1))`
-/

namespace A080043.P5165908466498950047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080042 (2 * n + 1) : ℚ) / (A080042 (n + 1) : ℚ)⌋

end

end A080043.P5165908466498950047

namespace A080043

/-- `floor(A080042(2*n+1)/A080042(n+1))` -/
def P5165908466498950047.Spec : Prop :=
  ∀ n, P5165908466498950047.a n = A080043 n

end A080043

/-!
# A080044: Numerators of triangular array: T(n,1)=T(n,n)=1/n and T(n,k)=T(n-1,k-1)+T(n-1,k), 1<k<n.

The programs for A080044, there is no canonical definition to state claims against.
-/

/-! ## A080044.P1071330706542312628

`A318573(A317644(n))`
-/

namespace A080044.P1071330706542312628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318573 (A317644 n).toNat

end

end A080044.P1071330706542312628

/-!
# A080045: Denominators of triangular array: T(n,1)=T(n,n)=1/n and T(n,k)=T(n-1,k-1)+t(n-1,k), 1<k<n.

The programs for A080045, there is no canonical definition to state claims against.
-/

/-! ## A080045.P10158011781061109029

`A318574(A317644(n))`
-/

namespace A080045.P10158011781061109029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318574 (A317644 n).toNat

end

end A080045.P10158011781061109029

/-! ## A080045.P15870434257785177847

`A003056(n)-A104041(A008300(n))`
-/

namespace A080045.P15870434257785177847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n - A104041 (A008300 n).toNat

end

end A080045.P15870434257785177847

/-! ## A080045.P14175106759697484538

`lcm(A316827(A298508(n+1)), A331886(n))`
-/

namespace A080045.P14175106759697484538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A316827 (A298508 (n + 1)).toNat) (A331886 n)

end

end A080045.P14175106759697484538

/-! ## A080045.P16570055954062680432

`A091965(A185284(3*n+1))*A331886(n)`
-/

namespace A080045.P16570055954062680432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091965 (A185284 (3 * n + 1)).toNat * A331886 n

end

end A080045.P16570055954062680432

/-! ## A080045.P381089531996241643

`A371103(A360202(n+1))`
-/

namespace A080045.P381089531996241643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371103 (A360202 (n + 1)).toNat

end

end A080045.P381089531996241643

/-!
# A080046: Multiplicative Pascal triangle, read by rows: T(n,1)=T(n,n)=n and T(n,k) = T(n-1,k-1) * T(n-1,k).

The programs for A080046, there is no canonical definition to state claims against.
-/

/-! ## A080046.P14756788441830220458

`A066121(n+1)*A066121(∑[char[∑[n]]]²-n)`
-/

namespace A080046.P14756788441830220458
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066121 (n + 1) * A066121 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A080046.P14756788441830220458

/-! ## A080046.P2493665124183802954

`A066121(n+1)*∏{digits}[A213057(n), #]`
-/

namespace A080046.P2493665124183802954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066121 (n + 1) * ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod : ℕ) : ℤ)

end

end A080046.P2493665124183802954

/-! ## A080046.P1321354042312511147

`A003963(A317644(n))`
-/

namespace A080046.P1321354042312511147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A317644 n).toNat

end

end A080046.P1321354042312511147

/-!
# A080047: Operation count to create all permutations of n distinct elements using Algorithm L (lexicographic permutation generation) from Knuth's The Art of Computer Programming, Vol. 4, chapter 7.2.1.2. Sequence gives number of times l has to be repeatedly decreased in step L3.

The programs for A080047, the canonical program `A080047.P2863748378075240159` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080047 has offset 2).

The definition of A080047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080047.P2863748378075240159

`(n+2)*a(n-1)+(n+1)*n/2` with `a(0)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080047

/-- `(n+2)*a(n-1)+(n+1)*n/2` -/
def P2863748378075240159.Spec : Prop :=
  ∀ n, P2863748378075240159.a n = (A080047 (n + 2) : ℚ)

end A080047

/-! ## A080047.P9150599314256315072

`∑[n]+(2+n)*a(n-1)` with `a(0)=0`
-/

namespace A080047.P9150599314256315072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 + n) * a (n - 1)

end

end A080047.P9150599314256315072

namespace A080047

/-- `∑[n]+(2+n)*a(n-1)` -/
def P9150599314256315072.Spec : Prop :=
  ∀ n, (P9150599314256315072.a n : ℤ) = A080047 (n + 2)

end A080047

/-! ## A080047.P5642792533918359341

`(n+2)*a(n-1)+C(n+1, 2)` with `a(0)=0`
-/

namespace A080047.P5642792533918359341
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n + 2) * a (n - 1) + Nat.choose (n + 1) 2

end

end A080047.P5642792533918359341

namespace A080047

/-- `(n+2)*a(n-1)+C(n+1, 2)` -/
def P5642792533918359341.Spec : Prop :=
  ∀ n, (P5642792533918359341.a n : ℤ) = A080047 (n + 2)

end A080047

/-! ## A080047.P17693943605434991129

`n²+(n+1)*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A080047.P17693943605434991129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  n ^ 2 + (n + 1) * (a (n - 1) + a (n - 2))

end

end A080047.P17693943605434991129

namespace A080047

/-- `n²+(n+1)*(a(n-1)+a(n-2))` -/
def P17693943605434991129.Spec : Prop :=
  ∀ n, (P17693943605434991129.a n : ℤ) = A080047 (n + 2)

end A080047

/-! ## A080047.P14450523648421397386

`(A224869(n+2)-n)/2`
-/

namespace A080047.P14450523648421397386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224869 (n + 2) - (n : ℤ) : ℚ) / 2

end

end A080047.P14450523648421397386

namespace A080047

/-- `(A224869(n+2)-n)/2` -/
def P14450523648421397386.Spec : Prop :=
  ∀ n, P14450523648421397386.a n = (A080047 (n + 2) : ℚ)

end A080047

/-! ## A080047.P5162394718062027553

`∑[floor(Δ[A056542(n+1)/2])]`
-/

namespace A080047.P5162394718062027553
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056542 (n + 1) : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f2 (n + 1) - f2 n⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080047.P5162394718062027553

namespace A080047

/-- `∑[floor(Δ[A056542(n+1)/2])]` -/
def P5162394718062027553.Spec : Prop :=
  ∀ n, P5162394718062027553.a n = A080047 (n + 2)

end A080047

/-! ## A080047.P17419547461636859281

`A001489(n+2)-(A038155(n+2)-A002627(n+2))`
-/

namespace A080047.P17419547461636859281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 2) - (A038155 (n + 2) - A002627 (n + 2))

end

end A080047.P17419547461636859281

namespace A080047

/-- `A001489(n+2)-(A038155(n+2)-A002627(n+2))` -/
def P17419547461636859281.Spec : Prop :=
  ∀ n, P17419547461636859281.a n = A080047 (n + 2)

end A080047

/-!
# A080048: Operation count to create all permutations of n distinct elements using Algorithm L (lexicographic permutation generation) from Knuth's The Art of Computer Programming, Vol. 4, chapter 7.2.1.2. Sequence gives number of loop repetitions in reversal step.

The programs for A080048, the canonical program `A080048.P4168946499302083207` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080048 has offset 2).

The definition of A080048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080048.P4168946499302083207

`(n+2)*a(n-1)+(n+1)*floor((n+3)/2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080048

/-- `(n+2)*a(n-1)+(n+1)*floor((n+3)/2)` -/
def P4168946499302083207.Spec : Prop :=
  ∀ n, P4168946499302083207.a n = A080048 (n + 2)

theorem P4168946499302083207.correct : P4168946499302083207.Spec := by
  intro n
  simp only [A080048, Nat.add_sub_cancel]

end A080048

/-! ## A080048.P11856623105171350805

`A001540(n+2)-A008619(n)`
-/

namespace A080048.P11856623105171350805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001540 (n + 2) - A008619 n

end

end A080048.P11856623105171350805

namespace A080048

/-- `A001540(n+2)-A008619(n)` -/
def P11856623105171350805.Spec : Prop :=
  ∀ n, P11856623105171350805.a n = A080048 (n + 2)

end A080048

/-! ## A080048.P15863806175695028694

`A001540(2+n)-(A004526(n)+1)`
-/

namespace A080048.P15863806175695028694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001540 (2 + n) - (A004526 n + 1)

end

end A080048.P15863806175695028694

namespace A080048

/-- `A001540(2+n)-(A004526(n)+1)` -/
def P15863806175695028694.Spec : Prop :=
  ∀ n, P15863806175695028694.a n = A080048 (n + 2)

end A080048

/-! ## A080048.P4449780328982384840

`A001540(n+2)-A110654(n+1)`
-/

namespace A080048.P4449780328982384840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001540 (n + 2) - A110654 (n + 1)

end

end A080048.P4449780328982384840

namespace A080048

/-- `A001540(n+2)-A110654(n+1)` -/
def P4449780328982384840.Spec : Prop :=
  ∀ n, P4449780328982384840.a n = A080048 (n + 2)

end A080048

/-! ## A080048.P4203313449526518926

`A001540(n+2)-∑[A000035(n+1)]`
-/

namespace A080048.P4203313449526518926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001540 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080048.P4203313449526518926

namespace A080048

/-- `A001540(n+2)-∑[A000035(n+1)]` -/
def P4203313449526518926.Spec : Prop :=
  ∀ n, P4203313449526518926.a n = A080048 (n + 2)

end A080048

/-! ## A080048.P11870726207585455599

`A080049(n+2)+A000142(n+2)-1`
-/

namespace A080048.P11870726207585455599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080049 (n + 2) + (A000142 (n + 2) - 1)

end

end A080048.P11870726207585455599

namespace A080048

/-- `A080049(n+2)+A000142(n+2)-1` -/
def P11870726207585455599.Spec : Prop :=
  ∀ n, P11870726207585455599.a n = A080048 (n + 2)

end A080048

/-!
# A080049: Operation count to create all permutations of n distinct elements using Algorithm L (lexicographic permutation generation) from Knuth's The Art of Computer Programming, Vol. 4, chapter 7.2.1.2. Sequence gives number of interchange operations in step L4.

The programs for A080049, the canonical program `A080049.P8524461409902005510` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080049 has offset 2).

The definition of A080049 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080049.P8524461409902005510

`(n+2)*a(n-1)+(n+1)*floor((n+1)/2)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080049

/-- `(n+2)*a(n-1)+(n+1)*floor((n+1)/2)` -/
def P8524461409902005510.Spec : Prop :=
  ∀ n, P8524461409902005510.a n = A080049 (n + 2)

theorem P8524461409902005510.correct : P8524461409902005510.Spec := by
  intro n
  simp only [A080049, Nat.add_sub_cancel]

end A080049

/-! ## A080049.P7724184863386392457

`∑[(1+n)*A080227(n+1)]`
-/

namespace A080049.P7724184863386392457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A080227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080049.P7724184863386392457

namespace A080049

/-- `∑[(1+n)*A080227(n+1)]` -/
def P7724184863386392457.Spec : Prop :=
  ∀ n, P7724184863386392457.a n = A080049 (n + 2)

end A080049

/-! ## A080049.P16992762080286476216

`A080227(2+n)-A008619(n)`
-/

namespace A080049.P16992762080286476216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080227 (2 + n) - A008619 n

end

end A080049.P16992762080286476216

namespace A080049

/-- `A080227(2+n)-A008619(n)` -/
def P16992762080286476216.Spec : Prop :=
  ∀ n, P16992762080286476216.a n = A080049 (n + 2)

end A080049

/-! ## A080049.P2964475988544129557

`A080227(n+2)-A000005(abs(A320770(n)))`
-/

namespace A080049.P2964475988544129557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080227 (n + 2) - A000005 |A320770 n|.toNat

end

end A080049.P2964475988544129557

namespace A080049

/-- `A080227(n+2)-A000005(abs(A320770(n)))` -/
def P2964475988544129557.Spec : Prop :=
  ∀ n, P2964475988544129557.a n = A080049 (n + 2)

end A080049

/-!
# A080050: Primes p such that 2^p-1 and the p-th Fibonacci number have a common factor. Prime terms of A074776.

The programs for A080050, there is no canonical definition to state claims against.
-/

/-! ## A080050.P14092805205136625897

`p?[∪[A079506(n+1), A079547(n+1)]]`
-/

namespace A080050.P14092805205136625897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079506 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079547 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A080050.P14092805205136625897

/-! ## A080050.P16054320175673484293

`p?[A079506(n+1)%A079505(2*n+3)]`
-/

namespace A080050.P16054320175673484293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079506 (n + 1)) (A079505 (2 * n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080050.P16054320175673484293

/-!
# A080053: Exp(n) is further from an integer than any previous exp(k) for 1 <= k < n.

The programs for A080053, there is no canonical definition to state claims against.
-/

/-! ## A080053.P15897984826632083102

`eq[A093101(n), A139352(A102432(n+1))]`
-/

namespace A080053.P15897984826632083102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093101 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A102432 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080053.P15897984826632083102

/-!
# A080054: G.f.: Product_{n >= 0} (1+x^(2n+1))/(1-x^(2n+1)).

The programs for A080054, there is no canonical definition to state claims against.
-/

/-! ## A080054.P11239940321780810113

`(-1)^n*A108494(n)`
-/

namespace A080054.P11239940321780810113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A108494 n

end

end A080054.P11239940321780810113

/-! ## A080054.P13952431366469690843

`(-1)^floor(n/2)*A080015(n)`
-/

namespace A080054.P13952431366469690843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (A080015 n : ℚ)

end

end A080054.P13952431366469690843

/-! ## A080054.P10620093720118458622

`abs(A080015(n))`
-/

namespace A080054.P10620093720118458622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A080015 n|

end

end A080054.P10620093720118458622

/-! ## A080054.P9402716869886058396

`abs(A108494(n))`
-/

namespace A080054.P9402716869886058396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108494 n|

end

end A080054.P9402716869886058396

/-! ## A080054.P6209755734645973614

`abs(A210030(n))`
-/

namespace A080054.P6209755734645973614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A210030 n|

end

end A080054.P6209755734645973614

/-! ## A080054.P7844418089180182183

`A040000(n)*A115671(n)`
-/

namespace A080054.P7844418089180182183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A115671 n

end

end A080054.P7844418089180182183

/-! ## A080054.P13573546311475372923

`A087960(n)*A210030(n)`
-/

namespace A080054.P13573546311475372923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n * A210030 n

end

end A080054.P13573546311475372923

/-! ## A080054.P8334261428087431789

`gcd(A000038(n), A080015(n))`
-/

namespace A080054.P8334261428087431789
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A080015 n)

end

end A080054.P8334261428087431789

/-! ## A080054.P14345572602878168108

`gcd(A130706(n), A210030(n))`
-/

namespace A080054.P14345572602878168108
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A130706 n) (A210030 n)

end

end A080054.P14345572602878168108

/-! ## A080054.P12820050906031967333

`lcm(A000034(n), A080015(n))`
-/

namespace A080054.P12820050906031967333
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A080015 n)

end

end A080054.P12820050906031967333

/-! ## A080054.P6415938241487357183

`lcm(A001285(n), A108494(n))`
-/

namespace A080054.P6415938241487357183
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001285 n) (A108494 n)

end

end A080054.P6415938241487357183

/-! ## A080054.P2789516944824734516

`lcm(A001468(n), A210030(n))`
-/

namespace A080054.P2789516944824734516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001468 n) (A210030 n)

end

end A080054.P2789516944824734516

/-! ## A080054.P13435398971567161751

`(2-A000007(n))*A115671(n)`
-/

namespace A080054.P13435398971567161751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A115671 n

end

end A080054.P13435398971567161751

/-! ## A080054.P410054782340745194

`abs(A020639(A001316(n))*A245432(n))`
-/

namespace A080054.P410054782340745194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A020639 (A001316 n).toNat * A245432 n|

end

end A080054.P410054782340745194

/-! ## A080054.P923540909147409405

`A108494(n)/A057077(A057077(n)+n)`
-/

namespace A080054.P923540909147409405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108494 n : ℚ) / (A057077 (A057077 n + (n : ℤ)).toNat : ℚ)

end

end A080054.P923540909147409405

/-! ## A080054.P12912325039404181505

`A057077(n+1)*A210030(n)`
-/

namespace A080054.P12912325039404181505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (n + 1) * A210030 n

end

end A080054.P12912325039404181505

/-! ## A080054.P6314305472780056674

`A115671(n)/A185083(n)*A208850(n)`
-/

namespace A080054.P6314305472780056674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115671 n : ℚ) / (A185083 n : ℚ) * (A208850 n : ℚ)

end

end A080054.P6314305472780056674

/-! ## A080054.P3484201075074866733

`A115671(n)*A280560(2*n)`
-/

namespace A080054.P3484201075074866733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115671 n * A280560 (2 * n)

end

end A080054.P3484201075074866733

/-! ## A080054.P10485320291818708180

`A108494(n)/A057077(2*n)`
-/

namespace A080054.P10485320291818708180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108494 n : ℚ) / (A057077 (2 * n) : ℚ)

end

end A080054.P10485320291818708180

/-! ## A080054.P7841424625396170923

`A004402(n)*A108494(n)/A015128(n)`
-/

namespace A080054.P7841424625396170923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004402 n * A108494 n : ℚ) / (A015128 n : ℚ)

end

end A080054.P7841424625396170923

/-!
# A080055: Greedy powers of log(2): Sum_{n>=1} (log(2))^a(n) = 1.

The programs for A080055, there is no canonical definition to state claims against.
-/

/-! ## A080055.P12731916333438774655

`record[A260195(n)]+Δ[n²]`
-/

namespace A080055.P12731916333438774655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A080055.P12731916333438774655

/-! ## A080055.P14167573731336442931

`A005408(n)+record[A260195(n)]`
-/

namespace A080055.P14167573731336442931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080055.P14167573731336442931

/-! ## A080055.P16923656175646705258

`record[A099375(n)]+record[A260195(n)]`
-/

namespace A080055.P16923656175646705258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A080055.P16923656175646705258

/-! ## A080055.P13077641360304069508

`A014261(n+1)+record[A260195(n)]`
-/

namespace A080055.P13077641360304069508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014261 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080055.P13077641360304069508

/-! ## A080055.P6849879432567261019

`A160939(n+1)+record[A260195(n)]`
-/

namespace A080055.P6849879432567261019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160939 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080055.P6849879432567261019

/-!
# A080056: Greedy powers of (2/Pi): Sum_{n=1..inf} (2/Pi)^a(n) = 1.

The programs for A080056, there is no canonical definition to state claims against.
-/

/-! ## A080056.P1140329569338939503

`record[A265183(∑[A034867(n)])]`
-/

namespace A080056.P1140329569338939503
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034867 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265183 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080056.P1140329569338939503

/-!
# A080057: Greedy powers of exp(-gamma): Sum_{n>=1} exp(-gamma)^a(n) = 1, where exp(-gamma) = exp(-.57721566490153286...) = .561459483566885169...

The programs for A080057, there is no canonical definition to state claims against.
-/

/-! ## A080057.P12584053818576326054

`∑[A241856(A147857(n+1)+A004506(3*(n+1)))]`
-/

namespace A080057.P12584053818576326054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241856 (A147857 (n + 1) + A004506 (3 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080057.P12584053818576326054

/-!
# A080061: Triangle of coefficients of polynomials P(n; x) = Permanent(M), where M=[m(i,j)] is n X n matrix defined by m(i,j)=x if 0<=i-j<=2 else m(i,j)=1.

The programs for A080061, there is no canonical definition to state claims against.
-/

/-! ## A080061.P2745035552524724674

`gcd(A135814(A132623(n)), A221542(n+1))`
-/

namespace A080061.P2745035552524724674
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135814 (A132623 n).toNat) (A221542 (n + 1))

end

end A080061.P2745035552524724674

/-! ## A080061.P681431084927926127

`A325392(∑{d}[A337217(n+1), #])`
-/

namespace A080061.P681431084927926127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325392 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A080061.P681431084927926127

/-! ## A080061.P11199798076289455971

`A215771(n)+A055641(A041008(n))`
-/

namespace A080061.P11199798076289455971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215771 n + A055641 (A041008 n).toNat

end

end A080061.P11199798076289455971

/-! ## A080061.P5450918784166842345

`and(A228141(3*n+2), A353698(A153363(n+1)))`
-/

namespace A080061.P5450918784166842345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A228141 (3 * n + 2)) (A353698 (A153363 (n + 1)).toNat)

end

end A080061.P5450918784166842345

/-! ## A080061.P2885726068963524654

`A327517(A082473(n+1))`
-/

namespace A080061.P2885726068963524654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327517 (A082473 (n + 1)).toNat

end

end A080061.P2885726068963524654

/-!
# A080062: Composite numbers n such that for all primes p dividing n, p-1 divides n-1.

The programs for A080062, there is no canonical definition to state claims against.
-/

/-! ## A080062.P14575453198302522579

`∪[2^(n+2), A225498(n+1)]`
-/

namespace A080062.P14575453198302522579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P14575453198302522579

/-! ## A080062.P7378077142251222023

`∪[A087442(1+n), A246547(n+1)]`
-/

namespace A080062.P7378077142251222023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087442 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P7378077142251222023

/-! ## A080062.P5096396828077448497

`∪[A225498(n+1), A246067(n+1)]`
-/

namespace A080062.P5096396828077448497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246067 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P5096396828077448497

/-! ## A080062.P5365972050333444951

`∪[A225498(n+1), A246547(n+1)]`
-/

namespace A080062.P5365972050333444951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P5365972050333444951

/-! ## A080062.P16088158122632443834

`∪[A225498(n+1), A257278(n+1)]`
-/

namespace A080062.P16088158122632443834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257278 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P16088158122632443834

/-! ## A080062.P13270321158427200509

`∪[A087442(n+1), A025475(n+2)]`
-/

namespace A080062.P13270321158427200509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P13270321158427200509

/-! ## A080062.P17368228223555154497

`∪[A225498(n+1), A340093(n+1)]`
-/

namespace A080062.P17368228223555154497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P17368228223555154497

/-! ## A080062.P18053599841237380151

`filter[A087441(n+1), A066247(#)]`
-/

namespace A080062.P18053599841237380151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087441 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A080062.P18053599841237380151

/-! ## A080062.P6058617739128676900

`filter[A087441(n+2), A005171(#)]`
-/

namespace A080062.P6058617739128676900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087441 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A080062.P6058617739128676900

/-! ## A080062.P16422925702791060392

`eq[A066247(n+1), A324290(n+1)]+1`
-/

namespace A080062.P16422925702791060392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A080062.P16422925702791060392

/-! ## A080062.P10908463685908380243

`filter[A048098(n+2), A324290(#)]`
-/

namespace A080062.P10908463685908380243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048098 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P10908463685908380243

/-! ## A080062.P922905062901289304

`filter[A387941(n+2), A324290(#)]`
-/

namespace A080062.P922905062901289304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387941 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P922905062901289304

/-! ## A080062.P16592355385049518784

`filter[A002808(n+1), A324290(#)]`
-/

namespace A080062.P16592355385049518784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P16592355385049518784

/-! ## A080062.P10181574851897461208

`filter[A018252(n+2), A324290(#)]`
-/

namespace A080062.P10181574851897461208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P10181574851897461208

/-! ## A080062.P10124414499944052729

`filter[A141468(n+3), A324290(#)]`
-/

namespace A080062.P10124414499944052729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P10124414499944052729

/-! ## A080062.P5142413326331645200

`∩[A002808(n+1), A087441(n+1)]`
-/

namespace A080062.P5142413326331645200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087441 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P5142413326331645200

/-! ## A080062.P9937065772324374983

`filter[A379271(n+1), A324290(#)]`
-/

namespace A080062.P9937065772324374983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A080062.P9937065772324374983

/-! ## A080062.P2640094659978069693

`∩[A087441(n+1), A379271(n+1)]`
-/

namespace A080062.P2640094659978069693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087441 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379271 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080062.P2640094659978069693

/-!
# A080063: a(n) = n mod (lpf(n)+1), where lpf(n) is the least prime dividing n (A020639).

The programs for A080063, the canonical program `A080063.P2380010562219951782` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080063 has offset 1).

The definition of A080063 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)%(A020639(n+1)+1)` (program `A080063.P2380010562219951782`, by `A080063.P2380010562219951782.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080063.P2380010562219951782

`(n+1)%(A020639(n+1)+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080063

/-- `(n+1)%(A020639(n+1)+1)` -/
def P2380010562219951782.Spec : Prop :=
  ∀ n, P2380010562219951782.a n = A080063 (n + 1)

theorem P2380010562219951782.correct : P2380010562219951782.Spec := by
  intro n
  simp only [A080063, Nat.add_sub_cancel]

end A080063

/-! ## A080063.P11215293809881474054

`(1+n)%(A074828(n+1)+1)`
-/

namespace A080063.P11215293809881474054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + n : ℤ) (A074828 (n + 1) + 1)

end

end A080063.P11215293809881474054

namespace A080063

/-- `(1+n)%(A074828(n+1)+1)` -/
def P11215293809881474054.Spec : Prop :=
  ∀ n, P11215293809881474054.a n = A080063 (n + 1)

end A080063

/-! ## A080063.P12177251648319925683

`abs(xor(n, -1))%(A057237(n+1)+2)`
-/

namespace A080063.P12177251648319925683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |Int.xor (n : ℤ) (-1)| (A057237 (n + 1) + 2)

end

end A080063.P12177251648319925683

namespace A080063

/-- `abs(xor(n, -1))%(A057237(n+1)+2)` -/
def P12177251648319925683.Spec : Prop :=
  ∀ n, P12177251648319925683.a n = A080063 (n + 1)

end A080063

/-! ## A080063.P8624345045552762813

`C(n+1, n)%(sqrt(A088377(n+1))+1)`
-/

namespace A080063.P8624345045552762813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.choose (n + 1) n : ℤ) (SequenceMachineLib.roundAway (Real.sqrt (A088377 (n + 1) : ℝ) + 1))

end

end A080063.P8624345045552762813

namespace A080063

/-- `C(n+1, n)%(sqrt(A088377(n+1))+1)` -/
def P8624345045552762813.Spec : Prop :=
  ∀ n, P8624345045552762813.a n = A080063 (n + 1)

end A080063

/-! ## A080063.P2733437544306472274

`(n+1)%A028815(A055396(n+1))`
-/

namespace A080063.P2733437544306472274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A028815 (A055396 (n + 1)).toNat)

end

end A080063.P2733437544306472274

namespace A080063

/-- `(n+1)%A028815(A055396(n+1))` -/
def P2733437544306472274.Spec : Prop :=
  ∀ n, P2733437544306472274.a n = A080063 (n + 1)

end A080063

/-!
# A080064: Numbers k such that k == 1 modulo (lpf(k)+1), where lpf(k) is the least prime dividing k (A020639).

The programs for A080064, the canonical program `A080064.P2727321595701716016` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080064 has offset 1).

The definition of A080064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080064.P7395803106956969833

`eq[0, n%(A020639(n+1)+1)]+1`
-/

namespace A080064.P7395803106956969833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A020639 (n + 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080064.P7395803106956969833

namespace A080064

/-- `eq[0, n%(A020639(n+1)+1)]+1` -/
def P7395803106956969833.Spec : Prop :=
  ∀ n, (P7395803106956969833.a n : ℤ) = A080064 (n + 1)

end A080064

/-! ## A080064.P2727321595701716016

`eq[1, (n+1)%(A074828(n+1)+1)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080064

/-- `eq[1, (n+1)%(A074828(n+1)+1)]+1` -/
def P2727321595701716016.Spec : Prop :=
  ∀ n, (P2727321595701716016.a n : ℤ) = A080064 (n + 1)

theorem P2727321595701716016.correct : P2727321595701716016.Spec := by
  intro n
  simp only [A080064, Nat.add_sub_cancel]

end A080064

/-! ## A080064.P14690188090248914137

`eq[1, A080063(1+n)]+1`
-/

namespace A080064.P14690188090248914137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080063 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080064.P14690188090248914137

namespace A080064

/-- `eq[1, A080063(1+n)]+1` -/
def P14690188090248914137.Spec : Prop :=
  ∀ n, (P14690188090248914137.a n : ℤ) = A080064 (n + 1)

end A080064

/-! ## A080064.P9624809241663408468

`record[gcd(n+2, A083218(n+1))]`
-/

namespace A080064.P9624809241663408468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A083218 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080064.P9624809241663408468

namespace A080064

/-- `record[gcd(n+2, A083218(n+1))]` -/
def P9624809241663408468.Spec : Prop :=
  ∀ n, (P9624809241663408468.a n : ℤ) = A080064 (n + 1)

end A080064

/-! ## A080064.P12169460965513650099

`record[(n+1)²%(A032742(n+1)+n+1)]`
-/

namespace A080064.P12169460965513650099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1) ^ 2 : ℤ) (A032742 (n + 1) + (n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080064.P12169460965513650099

namespace A080064

/-- `record[(n+1)²%(A032742(n+1)+n+1)]` -/
def P12169460965513650099.Spec : Prop :=
  ∀ n, P12169460965513650099.a n = A080064 (n + 1)

end A080064

/-! ## A080064.P654897451614111918

`eq[1, n%(A063918(A028310(n))+1)]`
-/

namespace A080064.P654897451614111918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A063918 (A028310 n).toNat + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080064.P654897451614111918

namespace A080064

/-- `eq[1, n%(A063918(A028310(n))+1)]` -/
def P654897451614111918.Spec : Prop :=
  ∀ n, (P654897451614111918.a n : ℤ) = A080064 (n + 1)

end A080064

/-! ## A080064.P1540401818299921718

`record[A136181(n+2)²%A136195(n+2)]`
-/

namespace A080064.P1540401818299921718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136181 (n + 2) ^ 2) (A136195 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080064.P1540401818299921718

namespace A080064

/-- `record[A136181(n+2)²%A136195(n+2)]` -/
def P1540401818299921718.Spec : Prop :=
  ∀ n, P1540401818299921718.a n = A080064 (n + 1)

end A080064

/-!
# A080065: Numbers k such that k == 3 modulo (lpf(k)+1), where lpf(k) is the least prime dividing k (A020639).

The programs for A080065, the canonical program `A080065.P15569613867185268763` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080065 has offset 1).

The definition of A080065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4890 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080065.P15569613867185268763

`eq[3, (n+1)%(A020639(n+1)+1)]+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080065

/-- `eq[3, (n+1)%(A020639(n+1)+1)]+1` -/
def P15569613867185268763.Spec : Prop :=
  ∀ n, (P15569613867185268763.a n : ℤ) = A080065 (n + 1)

theorem P15569613867185268763.correct : P15569613867185268763.Spec := by
  intro n
  simp only [A080065, Nat.add_sub_cancel]

end A080065

/-! ## A080065.P17380031609930510107

`eq[3, A080063(n+1)]+1`
-/

namespace A080065.P17380031609930510107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080063 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080065.P17380031609930510107

namespace A080065

/-- `eq[3, A080063(n+1)]+1` -/
def P17380031609930510107.Spec : Prop :=
  ∀ n, (P17380031609930510107.a n : ℤ) = A080065 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17380031609930510107.correct : P17380031609930510107.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080065] [A080065.P17380031609930510107.f1, A080065.P17380031609930510107.f2, A080065.P17380031609930510107.a, A080065.P15569613867185268763.f1, A080065.P15569613867185268763.f2, A080065.P15569613867185268763.a] []

end A080065

/-! ## A080065.P15310273116723011137

`A109613(eq[3, A080063(n+1)])`
-/

namespace A080065.P15310273116723011137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A080065.P15310273116723011137

namespace A080065

/-- `A109613(eq[3, A080063(n+1)])` -/
def P15310273116723011137.Spec : Prop :=
  ∀ n, P15310273116723011137.a n = A080065 (n + 1)

end A080065

/-! ## A080065.P12884013372093822574

`eq[A083218(n+1), A102457(n+2)]+2`
-/

namespace A080065.P12884013372093822574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102457 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A080065.P12884013372093822574

namespace A080065

/-- `eq[A083218(n+1), A102457(n+2)]+2` -/
def P12884013372093822574.Spec : Prop :=
  ∀ n, (P12884013372093822574.a n : ℤ) = A080065 (n + 1)

end A080065

/-! ## A080065.P17514294505703309987

`eq[1, 4-n%(A074828(A028310(n))+1)]`
-/

namespace A080065.P17514294505703309987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - Int.tmod (n : ℤ) (A074828 (A028310 n).toNat + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080065.P17514294505703309987

namespace A080065

/-- `eq[1, 4-n%(A074828(A028310(n))+1)]` -/
def P17514294505703309987.Spec : Prop :=
  ∀ n, (P17514294505703309987.a n : ℤ) = A080065 (n + 1)

end A080065

/-!
# A080066: First differences of A000966 (number of zeros that n! will never end in).

The programs for A080066, the canonical program `A080066.P16360937105414831017` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080066 has offset 1).

The definition of A080066 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000966, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A080066.P16360937105414831017

`A000966(n+2)-A000966(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080066

/-- `A000966(n+2)-A000966(n+1)` -/
def P16360937105414831017.Spec : Prop :=
  ∀ n, P16360937105414831017.a n = A080066 (n + 1)

theorem P16360937105414831017.correct : P16360937105414831017.Spec := by
  intro n
  simp only [A080066, Nat.add_sub_cancel]

end A080066

/-! ## A080066.P12082726607144449891

`Δ[comp[a(floor(n/5))+n]]` with `a(0)=0`
-/

namespace A080066.P12082726607144449891
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 5⌋.toNat + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080066.P12082726607144449891

namespace A080066

/-- `Δ[comp[a(floor(n/5))+n]]` -/
def P12082726607144449891.Spec : Prop :=
  ∀ n, P12082726607144449891.a n = A080066 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12082726607144449891.correct : P12082726607144449891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080066] [A080066.P12082726607144449891.f2, A080066.P12082726607144449891.f1, A080066.P12082726607144449891.a, A080066.P16360937105414831017.a] [A000966, A000966.P7614560313930047324.f1, A000966.P7614560313930047324.a]

end A080066

/-! ## A080066.P1871538971119451828

`Δ[A000966(1+n)]`
-/

namespace A080066.P1871538971119451828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000966 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080066.P1871538971119451828

namespace A080066

/-- `Δ[A000966(1+n)]` -/
def P1871538971119451828.Spec : Prop :=
  ∀ n, P1871538971119451828.a n = A080066 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1871538971119451828.correct : P1871538971119451828.Spec := by
  intro n
  simp only [A080066, Nat.add_sub_cancel, A080066.P1871538971119451828.f1, A080066.P1871538971119451828.a, A080066.P16360937105414831017.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A080066

/-! ## A080066.P15962875234766251316

`gcd(6, A093958(n+2))`
-/

namespace A080066.P15962875234766251316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A093958 (n + 2))

end

end A080066.P15962875234766251316

namespace A080066

/-- `gcd(6, A093958(n+2))` -/
def P15962875234766251316.Spec : Prop :=
  ∀ n, (P15962875234766251316.a n : ℤ) = A080066 (n + 1)

end A080066

/-! ## A080066.P5990271132569550191

`Δ[A007845(n+1)]+1`
-/

namespace A080066.P5990271132569550191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007845 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A080066.P5990271132569550191

namespace A080066

/-- `Δ[A007845(n+1)]+1` -/
def P5990271132569550191.Spec : Prop :=
  ∀ n, P5990271132569550191.a n = A080066 (n + 1)

end A080066

/-! ## A080066.P11132877133150352992

`A008726(Δ[A007845(n+1)])`
-/

namespace A080066.P11132877133150352992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007845 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008726 (f1 (n + 1) - f1 n).toNat

end

end A080066.P11132877133150352992

namespace A080066

/-- `A008726(Δ[A007845(n+1)])` -/
def P11132877133150352992.Spec : Prop :=
  ∀ n, P11132877133150352992.a n = A080066 (n + 1)

end A080066

/-! ## A080066.P503080591043230148

`Δ[comp[A191610(n+1)]]`
-/

namespace A080066.P503080591043230148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191610 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080066.P503080591043230148

namespace A080066

/-- `Δ[comp[A191610(n+1)]]` -/
def P503080591043230148.Spec : Prop :=
  ∀ n, P503080591043230148.a n = A080066 (n + 1)

end A080066

/-! ## A080066.P10946394351195432629

`Δ[comp[A027868(3*n)]]`
-/

namespace A080066.P10946394351195432629
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 (3 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080066.P10946394351195432629

namespace A080066

/-- `Δ[comp[A027868(3*n)]]` -/
def P10946394351195432629.Spec : Prop :=
  ∀ n, P10946394351195432629.a n = A080066 (n + 1)

end A080066

/-! ## A080066.P4053036880609836805

`A063808(A181579(n+1))`
-/

namespace A080066.P4053036880609836805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063808 (A181579 (n + 1)).toNat

end

end A080066.P4053036880609836805

namespace A080066

/-- `A063808(A181579(n+1))` -/
def P4053036880609836805.Spec : Prop :=
  ∀ n, P4053036880609836805.a n = A080066 (n + 1)

end A080066

/-!
# A080067: a(n) = A057163(A057548(A057164(n))).

The programs for A080067, there is no canonical definition to state claims against.
-/

/-! ## A080067.P10776269607965843661

`A057163(A057548(A057164(n)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080067.P10776269607965843661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A057548 (A057164 n).toNat).toNat

end

end A080067.P10776269607965843661

/-! ## A080067.P8387125339880291924

`A057506(A057548(n))`
-/

namespace A080067.P8387125339880291924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A057548 n).toNat

end

end A080067.P8387125339880291924

/-! ## A080067.P15805994645329883169

`A072795(A057506(n))`
-/

namespace A080067.P15805994645329883169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072795 (A057506 n).toNat

end

end A080067.P15805994645329883169

/-! ## A080067.P4244216203468410519

`A082331(A085223(n))`
-/

namespace A080067.P4244216203468410519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082331 (A085223 n).toNat

end

end A080067.P4244216203468410519

/-!
# A080068: Iterates of A080067.

The programs for A080068, there is no canonical definition to state claims against.
-/

/-! ## A080068.P5791083535289103825

`A080067(a(n-1))` with `a(0)=0`
-/

namespace A080068.P5791083535289103825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A080067 (a (n - 1)).toNat

end

end A080068.P5791083535289103825

/-! ## A080068.P13168513630212636558

`record[A080067(T(n-1,k-1))]` with `a(0)=0, a(1)=1`
-/

namespace A080068.P13168513630212636558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A080067 (SequenceMachineLib.triUpLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080068.P13168513630212636558

/-! ## A080068.P4304217667091454685

`A057506(A057548(a(n-1)))` with `a(0)=0`
-/

namespace A080068.P4304217667091454685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A057506 (A057548 (a (n - 1)).toNat).toNat

end

end A080068.P4304217667091454685

/-! ## A080068.P9092523794118366472

`A072795(A057506(a(n-1)))` with `a(0)=0, a(1)=1`
-/

namespace A080068.P9092523794118366472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A072795 (A057506 (a (n - 1)).toNat).toNat

end

end A080068.P9092523794118366472

/-!
# A080069: a(n) = A014486(A080068(n)).

The programs for A080069, there is no canonical definition to state claims against.
-/

/-! ## A080069.P16813595846315210607

`A014486(A080068(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080069.P16813595846315210607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 (A080068 n).toNat

end

end A080069.P16813595846315210607

/-! ## A080069.P15236760768206239946

`A040000(n)*A057520(A080068(n))`
-/

namespace A080069.P15236760768206239946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A057520 (A080068 n).toNat

end

end A080069.P15236760768206239946

/-! ## A080069.P12355920690828147041

`A040001(2*(n+1))*A057520(A080068(n))`
-/

namespace A080069.P12355920690828147041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (2 * (n + 1)) * A057520 (A080068 n).toNat

end

end A080069.P12355920690828147041

/-! ## A080069.P3268045594273294959

`A194045(A080068(n))/A020639(2*(n+1))`
-/

namespace A080069.P3268045594273294959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A194045 (A080068 n).toNat : ℚ) / (A020639 (2 * (n + 1)) : ℚ)

end

end A080069.P3268045594273294959

/-! ## A080069.P3080500752162367480

`A057520(A080068(n))*A273915(A273915(n))`
-/

namespace A080069.P3080500752162367480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057520 (A080068 n).toNat * A273915 (A273915 n).toNat

end

end A080069.P3080500752162367480

/-!
# A080070: Decimal encoding of parenthesizations produced by simple iteration starting from empty parentheses and where each successive parenthesization is obtained from the previous by reflecting it as a general tree/parenthesization, then adding an extra stem below the root and then reflecting the underlying binary tree.

The programs for A080070, there is no canonical definition to state claims against.
-/

/-! ## A080070.P2143425436815948322

`A063171(A080068(n))`
-/

namespace A080070.P2143425436815948322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063171 (A080068 n).toNat

end

end A080070.P2143425436815948322

/-! ## A080070.P6323981565727359399

`A007088(A080069(n))`
-/

namespace A080070.P6323981565727359399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A080069 n).toNat

end

end A080070.P6323981565727359399

/-! ## A080070.P10714979605612959595

`A099820(A080069(n)/2)`
-/

namespace A080070.P10714979605612959595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099820 (SequenceMachineLib.roundAway ((A080069 n : ℚ) / 2)).toNat

end

end A080070.P10714979605612959595

/-!
# A080071: Top-level length of each parenthesization/root degree of general trees encoded in A080070.

The programs for A080071, there is no canonical definition to state claims against.
-/

/-! ## A080071.P9350819895778651008

`A340862(A321291(A044962(n+1)))`
-/

namespace A080071.P9350819895778651008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340862 (A321291 (A044962 (n + 1)).toNat).toNat

end

end A080071.P9350819895778651008

/-! ## A080071.P12638907815667862247

`A001221(lcm(A053035(n+1), A181332(3*n+1)))`
-/

namespace A080071.P12638907815667862247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lcm (A053035 (n + 1)) (A181332 (3 * n + 1)))

end

end A080071.P12638907815667862247

/-! ## A080071.P10020697263478725277

`A340862(n+1)-A290531(A290534(n))`
-/

namespace A080071.P10020697263478725277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340862 (n + 1) - A290531 (A290534 n).toNat

end

end A080071.P10020697263478725277

/-! ## A080071.P4974582736802589284

`xor(A185816(n+1), A289239(A010021(n)))`
-/

namespace A080071.P4974582736802589284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185816 (n + 1)) (A289239 (A010021 n).toNat)

end

end A080071.P4974582736802589284

/-! ## A080071.P15578783844935079492

`A001221(A001318(record[A286335(n+15)]))`
-/

namespace A080071.P15578783844935079492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286335 (n + 15)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A001318 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A080071.P15578783844935079492

/-!
# A080074: a(n) = round(126*phi^n).

The programs for A080074, there is no canonical definition to state claims against.
-/

/-! ## A080074.P11456688957833560987

`A000045(n)-A110654(A004697(n))`
-/

namespace A080074.P11456688957833560987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - A110654 (A004697 n).toNat

end

end A080074.P11456688957833560987

/-! ## A080074.P9610969175600307023

`A000045(n)-A004526(A293552(n))`
-/

namespace A080074.P9610969175600307023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - A004526 (A293552 n).toNat

end

end A080074.P9610969175600307023

/-! ## A080074.P5178402512670408361

`A001611(n)-A008619(A293552(n))`
-/

namespace A080074.P5178402512670408361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - A008619 (A293552 n).toNat

end

end A080074.P5178402512670408361

/-!
# A080075: Proth numbers: of the form k*2^m + 1 for k odd, m >= 1 and 2^m > k.

The programs for A080075, the canonical program `A080075.P5494454134783611628` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080075 has offset 1).

The definition of A080075 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A116882, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A080075.P4252468163158732351

`A157892(n+1)*2^A157893(n+1)+1`
-/

namespace A080075.P4252468163158732351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157892 (n + 1) : ℚ) * (2 : ℚ) ^ (A157893 (n + 1) : ℤ) + 1

end

end A080075.P4252468163158732351

namespace A080075

/-- `A157892(n+1)*2^A157893(n+1)+1` -/
def P4252468163158732351.Spec : Prop :=
  ∀ n, P4252468163158732351.a n = (A080075 (n + 1) : ℚ)

end A080075

/-! ## A080075.P5494454134783611628

`A116882(n+2)+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080075

/-- `A116882(n+2)+1` -/
def P5494454134783611628.Spec : Prop :=
  ∀ n, P5494454134783611628.a n = A080075 (n + 1)

theorem P5494454134783611628.correct : P5494454134783611628.Spec := by
  intro n
  simp only [A080075, Nat.add_sub_cancel]

end A080075

/-! ## A080075.P11150066320453008432

`∑[round((n+1)/a(n-1))*a(n-1)]` with `a(0)=3, a(1)=2`
-/

namespace A080075.P11150066320453008432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / (f1 (n - 1) : ℚ)) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080075.P11150066320453008432

namespace A080075

/-- `∑[round((n+1)/a(n-1))*a(n-1)]` -/
def P11150066320453008432.Spec : Prop :=
  ∀ n, P11150066320453008432.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P11845183609233359718

`A112714(1+n)+2`
-/

namespace A080075.P11845183609233359718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112714 (1 + n) + 2

end

end A080075.P11845183609233359718

namespace A080075

/-- `A112714(1+n)+2` -/
def P11845183609233359718.Spec : Prop :=
  ∀ n, P11845183609233359718.a n = A080075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11845183609233359718.correct : P11845183609233359718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080075] [A080075.P11845183609233359718.a, A080075.P5494454134783611628.a] [A112714, A112714.P4485868673494609304.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a]

end A080075

/-! ## A080075.P2678582726779596213

`1+2*A082662(1+n)`
-/

namespace A080075.P2678582726779596213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A082662 (1 + n)

end

end A080075.P2678582726779596213

namespace A080075

/-- `1+2*A082662(1+n)` -/
def P2678582726779596213.Spec : Prop :=
  ∀ n, P2678582726779596213.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P1730494159438690283

`∑[A003817(A006165(n+1))+1]+1`
-/

namespace A080075.P1730494159438690283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 (A006165 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080075.P1730494159438690283

namespace A080075

/-- `∑[A003817(A006165(n+1))+1]+1` -/
def P1730494159438690283.Spec : Prop :=
  ∀ n, P1730494159438690283.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P12303517677486519758

`A082662(n+1)+A082662(n+1)+1`
-/

namespace A080075.P12303517677486519758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082662 (n + 1) + (A082662 (n + 1) + 1)

end

end A080075.P12303517677486519758

namespace A080075

/-- `A082662(n+1)+A082662(n+1)+1` -/
def P12303517677486519758.Spec : Prop :=
  ∀ n, P12303517677486519758.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P11528353549021427638

`∑[A062383(A004523(n+1))]+2`
-/

namespace A080075.P11528353549021427638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062383 (A004523 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A080075.P11528353549021427638

namespace A080075

/-- `∑[A062383(A004523(n+1))]+2` -/
def P11528353549021427638.Spec : Prop :=
  ∀ n, P11528353549021427638.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P11960666296233911645

`∑[A053644(A078881(2*n+1))]+2`
-/

namespace A080075.P11960666296233911645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A078881 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A080075.P11960666296233911645

namespace A080075

/-- `∑[A053644(A078881(2*n+1))]+2` -/
def P11960666296233911645.Spec : Prop :=
  ∀ n, P11960666296233911645.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P5936030738719497557

`∑[A053644(A230709(n+2))]+1`
-/

namespace A080075.P5936030738719497557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A230709 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080075.P5936030738719497557

namespace A080075

/-- `∑[A053644(A230709(n+2))]+1` -/
def P5936030738719497557.Spec : Prop :=
  ∀ n, P5936030738719497557.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P13867704746390283089

`A082662(A080637(n+1))+1`
-/

namespace A080075.P13867704746390283089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082662 (A080637 (n + 1)).toNat + 1

end

end A080075.P13867704746390283089

namespace A080075

/-- `A082662(A080637(n+1))+1` -/
def P13867704746390283089.Spec : Prop :=
  ∀ n, P13867704746390283089.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P12040910847072022757

`∑[A053644(A006165(2*(n+1)))]+2`
-/

namespace A080075.P12040910847072022757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A006165 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A080075.P12040910847072022757

namespace A080075

/-- `∑[A053644(A006165(2*(n+1)))]+2` -/
def P12040910847072022757.Spec : Prop :=
  ∀ n, P12040910847072022757.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P4458817722977845184

`A082662(A144396(n+1))/2+1`
-/

namespace A080075.P4458817722977845184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082662 (A144396 (n + 1)).toNat : ℚ) / 2 + 1

end

end A080075.P4458817722977845184

namespace A080075

/-- `A082662(A144396(n+1))/2+1` -/
def P4458817722977845184.Spec : Prop :=
  ∀ n, P4458817722977845184.a n = (A080075 (n + 1) : ℚ)

end A080075

/-! ## A080075.P11200808256564855430

`A303534(A044051(2*(n+1)))+A044051(2*(n+1))`
-/

namespace A080075.P11200808256564855430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303534 (A044051 (2 * (n + 1))).toNat + A044051 (2 * (n + 1))

end

end A080075.P11200808256564855430

namespace A080075

/-- `A303534(A044051(2*(n+1)))+A044051(2*(n+1))` -/
def P11200808256564855430.Spec : Prop :=
  ∀ n, P11200808256564855430.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P13435943774656776894

`lt[A000265(n+1)², n+1]+2`
-/

namespace A080075.P13435943774656776894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A080075.P13435943774656776894

namespace A080075

/-- `lt[A000265(n+1)², n+1]+2` -/
def P13435943774656776894.Spec : Prop :=
  ∀ n, (P13435943774656776894.a n : ℤ) = A080075 (n + 1)

end A080075

/-! ## A080075.P6328164513809574698

`A005408(A082662(n+1))`
-/

namespace A080075.P6328164513809574698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A082662 (n + 1)).toNat

end

end A080075.P6328164513809574698

namespace A080075

/-- `A005408(A082662(n+1))` -/
def P6328164513809574698.Spec : Prop :=
  ∀ n, P6328164513809574698.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P247584825599232519

`A004273(A082662(n+1)+1)`
-/

namespace A080075.P247584825599232519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A082662 (n + 1) + 1).toNat

end

end A080075.P247584825599232519

namespace A080075

/-- `A004273(A082662(n+1)+1)` -/
def P247584825599232519.Spec : Prop :=
  ∀ n, P247584825599232519.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P6248142453750357247

`A005843(A082662(n+1)+1)-1`
-/

namespace A080075.P6248142453750357247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A082662 (n + 1) + 1).toNat - 1

end

end A080075.P6248142453750357247

namespace A080075

/-- `A005843(A082662(n+1)+1)-1` -/
def P6248142453750357247.Spec : Prop :=
  ∀ n, P6248142453750357247.a n = A080075 (n + 1)

end A080075

/-! ## A080075.P2457796338280150558

`∩[A214329(n+1), A338129(n+1)]`
-/

namespace A080075.P2457796338280150558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080075.P2457796338280150558

namespace A080075

/-- `∩[A214329(n+1), A338129(n+1)]` -/
def P2457796338280150558.Spec : Prop :=
  ∀ n, (P2457796338280150558.a n : ℤ) = A080075 (n + 1)

end A080075

/-! ## A080075.P709632003187728988

`∩[A267312(n+1), A338129(n+1)]`
-/

namespace A080075.P709632003187728988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080075.P709632003187728988

namespace A080075

/-- `∩[A267312(n+1), A338129(n+1)]` -/
def P709632003187728988.Spec : Prop :=
  ∀ n, (P709632003187728988.a n : ℤ) = A080075 (n + 1)

end A080075

/-!
# A080076: Proth primes: primes of the form k*2^m + 1 with odd k < 2^m, m >= 1.

The programs for A080076, the canonical program `A080076.P7647134114525430828` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080076 has offset 1).

The definition of A080076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080076.P7647134114525430828

`p?[A080075(n+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080076

/-- `p?[A080075(n+1)]` -/
def P7647134114525430828.Spec : Prop :=
  ∀ n, P7647134114525430828.a n = A080076 (n + 1)

theorem P7647134114525430828.correct : P7647134114525430828.Spec := by
  intro n
  simp only [A080076, Nat.add_sub_cancel]

end A080076

/-! ## A080076.P17495914050002641883

`p?[A112714(n+1)+2]`
-/

namespace A080076.P17495914050002641883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112714 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080076.P17495914050002641883

namespace A080076

/-- `p?[A112714(n+1)+2]` -/
def P17495914050002641883.Spec : Prop :=
  ∀ n, P17495914050002641883.a n = A080076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17495914050002641883.correct : P17495914050002641883.Spec := by
  intro n
  simp only [A080076, Nat.add_sub_cancel, A080076.P17495914050002641883.f1, A080076.P17495914050002641883.a, A080076.P7647134114525430828.f1, A080076.P7647134114525430828.a, A080075, A080075.P5494454134783611628.a, A112714, A112714.P4485868673494609304.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080076

/-! ## A080076.P10832688758013995323

`p?[A116882(n+2)+1]`
-/

namespace A080076.P10832688758013995323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116882 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080076.P10832688758013995323

namespace A080076

/-- `p?[A116882(n+2)+1]` -/
def P10832688758013995323.Spec : Prop :=
  ∀ n, P10832688758013995323.a n = A080076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10832688758013995323.correct : P10832688758013995323.Spec := by
  intro n
  simp only [A080076, Nat.add_sub_cancel, A080076.P10832688758013995323.f1, A080076.P10832688758013995323.a, A080076.P7647134114525430828.f1, A080076.P7647134114525430828.a, A080075, A080075.P5494454134783611628.a, A116882, A116882.P9368181764103357170.f1, A116882.P9368181764103357170.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080076

/-! ## A080076.P10347757655245907455

`p?[2*A082662(n+1)+1]`
-/

namespace A080076.P10347757655245907455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082662 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080076.P10347757655245907455

namespace A080076

/-- `p?[2*A082662(n+1)+1]` -/
def P10347757655245907455.Spec : Prop :=
  ∀ n, P10347757655245907455.a n = A080076 (n + 1)

end A080076

/-! ## A080076.P10183481203268081253

`p?[A082662(A080637(n+1))+1]`
-/

namespace A080076.P10183481203268081253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082662 (A080637 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080076.P10183481203268081253

namespace A080076

/-- `p?[A082662(A080637(n+1))+1]` -/
def P10183481203268081253.Spec : Prop :=
  ∀ n, P10183481203268081253.a n = A080076 (n + 1)

end A080076

/-! ## A080076.P6188761614438872988

`∩[A080075(n+1), A095315(n+1)]`
-/

namespace A080076.P6188761614438872988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P6188761614438872988

namespace A080076

/-- `∩[A080075(n+1), A095315(n+1)]` -/
def P6188761614438872988.Spec : Prop :=
  ∀ n, (P6188761614438872988.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P15073595657697819018

`∩[A095315(n+1), A338129(n+1)]`
-/

namespace A080076.P15073595657697819018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P15073595657697819018

namespace A080076

/-- `∩[A095315(n+1), A338129(n+1)]` -/
def P15073595657697819018.Spec : Prop :=
  ∀ n, (P15073595657697819018.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P4686901830750285835

`∩[A080075(n+1), A380468(n+1)]`
-/

namespace A080076.P4686901830750285835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P4686901830750285835

namespace A080076

/-- `∩[A080075(n+1), A380468(n+1)]` -/
def P4686901830750285835.Spec : Prop :=
  ∀ n, (P4686901830750285835.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P6049719041032218268

`∩[A080075(n+1), A095319(n+1)]`
-/

namespace A080076.P6049719041032218268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P6049719041032218268

namespace A080076

/-- `∩[A080075(n+1), A095319(n+1)]` -/
def P6049719041032218268.Spec : Prop :=
  ∀ n, (P6049719041032218268.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P15946890337664588502

`∩[A080075(n+1), A396082(n+1)]`
-/

namespace A080076.P15946890337664588502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P15946890337664588502

namespace A080076

/-- `∩[A080075(n+1), A396082(n+1)]` -/
def P15946890337664588502.Spec : Prop :=
  ∀ n, (P15946890337664588502.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P1802161307354716442

`∩[A042998(n+1), A080075(n+1)]`
-/

namespace A080076.P1802161307354716442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P1802161307354716442

namespace A080076

/-- `∩[A042998(n+1), A080075(n+1)]` -/
def P1802161307354716442.Spec : Prop :=
  ∀ n, (P1802161307354716442.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P18263425751343777796

`∩[A045403(n+1), A080075(n+1)]`
-/

namespace A080076.P18263425751343777796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P18263425751343777796

namespace A080076

/-- `∩[A045403(n+1), A080075(n+1)]` -/
def P18263425751343777796.Spec : Prop :=
  ∀ n, (P18263425751343777796.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P6692751103199286904

`∩[A042998(n+1), A338129(n+1)]`
-/

namespace A080076.P6692751103199286904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P6692751103199286904

namespace A080076

/-- `∩[A042998(n+1), A338129(n+1)]` -/
def P6692751103199286904.Spec : Prop :=
  ∀ n, (P6692751103199286904.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P10851666688857780894

`∩[A045403(n+1), A338129(n+1)]`
-/

namespace A080076.P10851666688857780894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P10851666688857780894

namespace A080076

/-- `∩[A045403(n+1), A338129(n+1)]` -/
def P10851666688857780894.Spec : Prop :=
  ∀ n, (P10851666688857780894.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P713575491205283537

`∩[A080075(n+1), A325143(n+1)]`
-/

namespace A080076.P713575491205283537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P713575491205283537

namespace A080076

/-- `∩[A080075(n+1), A325143(n+1)]` -/
def P713575491205283537.Spec : Prop :=
  ∀ n, (P713575491205283537.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P789062241282851926

`∩[A080075(n+1), A095323(n+1)]`
-/

namespace A080076.P789062241282851926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095323 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P789062241282851926

namespace A080076

/-- `∩[A080075(n+1), A095323(n+1)]` -/
def P789062241282851926.Spec : Prop :=
  ∀ n, (P789062241282851926.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P11514898690115613338

`∩[A080075(n+1), A090190(n+1)]`
-/

namespace A080076.P11514898690115613338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P11514898690115613338

namespace A080076

/-- `∩[A080075(n+1), A090190(n+1)]` -/
def P11514898690115613338.Spec : Prop :=
  ∀ n, (P11514898690115613338.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P4442753510785345756

`∩[A080075(n+1), A095285(n+1)]`
-/

namespace A080076.P4442753510785345756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P4442753510785345756

namespace A080076

/-- `∩[A080075(n+1), A095285(n+1)]` -/
def P4442753510785345756.Spec : Prop :=
  ∀ n, (P4442753510785345756.a n : ℤ) = A080076 (n + 1)

end A080076

/-! ## A080076.P8484275407992355839

`∩[A080075(n+1), A339879(n+1)]`
-/

namespace A080076.P8484275407992355839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080076.P8484275407992355839

namespace A080076

/-- `∩[A080075(n+1), A339879(n+1)]` -/
def P8484275407992355839.Spec : Prop :=
  ∀ n, (P8484275407992355839.a n : ℤ) = A080076 (n + 1)

end A080076

/-!
# A080077: Smallest prime p such that between p and the next prime for every k = 1, ..., n there is a number m_k whose smallest prime factor is prime(k).

The programs for A080077, there is no canonical definition to state claims against.
-/

/-! ## A080077.P15337831776134020014

`A104138(A250410(2*(n+1))%A250973(n+1))`
-/

namespace A080077.P15337831776134020014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104138 (Int.tmod (A250410 (2 * (n + 1))) (A250973 (n + 1))).toNat

end

end A080077.P15337831776134020014

/-! ## A080077.P3027961197665214232

`A100964(A377272(n+1))`
-/

namespace A080077.P3027961197665214232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100964 (A377272 (n + 1)).toNat

end

end A080077.P3027961197665214232

/-!
# A080078: Union of A080105 and A080106.

The programs for A080078, there is no canonical definition to state claims against.
-/

/-! ## A080078.P11707055604828019640

`record[Δ[A073188(A293642(n))]]`
-/

namespace A080078.P11707055604828019640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073188 (A293642 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080078.P11707055604828019640

/-! ## A080078.P10014090322576762885

`A175427(∑[A005378(A174709(n))])`
-/

namespace A080078.P10014090322576762885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (A174709 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175427 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080078.P10014090322576762885

/-! ## A080078.P13809183054147404971

`record[A111660(A245564(n))]`
-/

namespace A080078.P13809183054147404971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (A245564 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080078.P13809183054147404971

/-! ## A080078.P17308978111037439304

`record[A273190(A293643(n))]`
-/

namespace A080078.P17308978111037439304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (A293643 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080078.P17308978111037439304

/-!
# A080079: Least number causing the longest carry sequence when adding numbers <= n to n in binary representation.

The programs for A080079, the canonical program `A080079.P157048171739867416` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080079 has offset 1).

The definition of A080079 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080079.P5846952736001740071

`n+2-A006257(n+1)`
-/

namespace A080079.P5846952736001740071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A006257 (n + 1)

end

end A080079.P5846952736001740071

namespace A080079

/-- `n+2-A006257(n+1)` -/
def P5846952736001740071.Spec : Prop :=
  ∀ n, P5846952736001740071.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P6735389805342863650

`A004755(n+1)-2*(n+1)`
-/

namespace A080079.P6735389805342863650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004755 (n + 1) - (2 * (n + 1) : ℤ)

end

end A080079.P6735389805342863650

namespace A080079

/-- `A004755(n+1)-2*(n+1)` -/
def P6735389805342863650.Spec : Prop :=
  ∀ n, P6735389805342863650.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P157048171739867416

`A062383(n+1)-(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080079

/-- `A062383(n+1)-(n+1)` -/
def P157048171739867416.Spec : Prop :=
  ∀ n, P157048171739867416.a n = A080079 (n + 1)

theorem P157048171739867416.correct : P157048171739867416.Spec := by
  intro n
  simp only [A080079, Nat.add_sub_cancel]

end A080079

/-! ## A080079.P6521214169686854580

`A240769(C(n+1, 2)+1)`
-/

namespace A080079.P6521214169686854580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240769 (Nat.choose (n + 1) 2 + 1)

end

end A080079.P6521214169686854580

namespace A080079

/-- `A240769(C(n+1, 2)+1)` -/
def P6521214169686854580.Spec : Prop :=
  ∀ n, P6521214169686854580.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P10506413951255580710

`fp[and(n, -(n+2))]-n`
-/

namespace A080079.P10506413951255580710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n + 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - (n : ℤ)

end

end A080079.P10506413951255580710

namespace A080079

/-- `fp[and(n, -(n+2))]-n` -/
def P10506413951255580710.Spec : Prop :=
  ∀ n, P10506413951255580710.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P11335063357141315669

`fp[n-and(n, n+1)]-n`
-/

namespace A080079.P11335063357141315669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land n (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - (n : ℤ)

end

end A080079.P11335063357141315669

namespace A080079

/-- `fp[n-and(n, n+1)]-n` -/
def P11335063357141315669.Spec : Prop :=
  ∀ n, P11335063357141315669.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P2426857490880964434

`fp[-or(n+1, -n)]-n`
-/

namespace A080079.P2426857490880964434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (n + 1 : ℤ) (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - (n : ℤ)

end

end A080079.P2426857490880964434

namespace A080079

/-- `fp[-or(n+1, -n)]-n` -/
def P2426857490880964434.Spec : Prop :=
  ∀ n, P2426857490880964434.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P9250281640001321272

`2^ceil(log2(n+2))-1-n`
-/

namespace A080079.P9250281640001321272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈Real.logb 2 (n + 2 : ℝ)⌉ : ℤ) - 1 - (n : ℚ)

end

end A080079.P9250281640001321272

namespace A080079

/-- `2^ceil(log2(n+2))-1-n` -/
def P9250281640001321272.Spec : Prop :=
  ∀ n, P9250281640001321272.a n = (A080079 (n + 1) : ℚ)

end A080079

/-! ## A080079.P2858886226108163229

`abs(or(n+1, 1-a(n-1)))` with `a(0)=1`
-/

namespace A080079.P2858886226108163229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |Int.lor (n + 1 : ℤ) (1 - a (n - 1))|

end

end A080079.P2858886226108163229

namespace A080079

/-- `abs(or(n+1, 1-a(n-1)))` -/
def P2858886226108163229.Spec : Prop :=
  ∀ n, P2858886226108163229.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P916907872208236879

`-or(n+1, -(a(n-1)+n))` with `a(0)=1`
-/

namespace A080079.P916907872208236879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -Int.lor (n + 1 : ℤ) (-(a (n - 1) + (n : ℤ)))

end

end A080079.P916907872208236879

namespace A080079

/-- `-or(n+1, -(a(n-1)+n))` -/
def P916907872208236879.Spec : Prop :=
  ∀ n, P916907872208236879.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P12798031108423217708

`(a(n-1)+n-1)%(n+1)+1` with `a(0)=1`
-/

namespace A080079.P12798031108423217708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (a (n - 1) + (n : ℤ) - 1) (n + 1 : ℤ) + 1

end

end A080079.P12798031108423217708

namespace A080079

/-- `(a(n-1)+n-1)%(n+1)+1` -/
def P12798031108423217708.Spec : Prop :=
  ∀ n, P12798031108423217708.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P15402516142801417075

`or(n+1, a(n-1)+n-1)-n` with `a(0)=1`
-/

namespace A080079.P15402516142801417075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (n + 1 : ℤ) (a (n - 1) + ((n : ℤ) - 1)) - (n : ℤ)

end

end A080079.P15402516142801417075

namespace A080079

/-- `or(n+1, a(n-1)+n-1)-n` -/
def P15402516142801417075.Spec : Prop :=
  ∀ n, P15402516142801417075.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P2812009613759361515

`a(n-1)+(n+1)*floor(1/a(n-1))-1` with `a(0)=1`
-/

namespace A080079.P2812009613759361515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1 : ℤ) * ⌊1 / (a (n - 1) : ℚ)⌋ - 1

end

end A080079.P2812009613759361515

namespace A080079

/-- `a(n-1)+(n+1)*floor(1/a(n-1))-1` -/
def P2812009613759361515.Spec : Prop :=
  ∀ n, P2812009613759361515.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P6872675883078778624

`A076877(n+1)%(n+2)`
-/

namespace A080079.P6872675883078778624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076877 (n + 1)) (n + 2 : ℤ)

end

end A080079.P6872675883078778624

namespace A080079

/-- `A076877(n+1)%(n+2)` -/
def P6872675883078778624.Spec : Prop :=
  ∀ n, P6872675883078778624.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P10440609989658263822

`gcd(A035327(n), A099894(n))`
-/

namespace A080079.P10440609989658263822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035327 n) (A099894 n)

end

end A080079.P10440609989658263822

namespace A080079

/-- `gcd(A035327(n), A099894(n))` -/
def P10440609989658263822.Spec : Prop :=
  ∀ n, (P10440609989658263822.a n : ℤ) = A080079 (n + 1)

end A080079

/-! ## A080079.P2327625629728343224

`xor(A086799(n+1), A142151(n))`
-/

namespace A080079.P2327625629728343224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A086799 (n + 1)) (A142151 n)

end

end A080079.P2327625629728343224

namespace A080079

/-- `xor(A086799(n+1), A142151(n))` -/
def P2327625629728343224.Spec : Prop :=
  ∀ n, P2327625629728343224.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P18019755537968084534

`A004757(n+1)%A004754(n+1)`
-/

namespace A080079.P18019755537968084534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004757 (n + 1)) (A004754 (n + 1))

end

end A080079.P18019755537968084534

namespace A080079

/-- `A004757(n+1)%A004754(n+1)` -/
def P18019755537968084534.Spec : Prop :=
  ∀ n, P18019755537968084534.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P14245710421531857155

`A004759(n+1)%A004755(n+1)`
-/

namespace A080079.P14245710421531857155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004759 (n + 1)) (A004755 (n + 1))

end

end A080079.P14245710421531857155

namespace A080079

/-- `A004759(n+1)%A004755(n+1)` -/
def P14245710421531857155.Spec : Prop :=
  ∀ n, P14245710421531857155.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P14239100379321381163

`A277351(n+1)%A073870(n+1)`
-/

namespace A080079.P14239100379321381163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277351 (n + 1)) (A073870 (n + 1))

end

end A080079.P14239100379321381163

namespace A080079

/-- `A277351(n+1)%A073870(n+1)` -/
def P14239100379321381163.Spec : Prop :=
  ∀ n, P14239100379321381163.a n = A080079 (n + 1)

end A080079

/-! ## A080079.P13955585447511250111

`A262617(n+1)/6`
-/

namespace A080079.P13955585447511250111
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262617 (n + 1) : ℚ) / 6

end

end A080079.P13955585447511250111

namespace A080079

/-- `A262617(n+1)/6` -/
def P13955585447511250111.Spec : Prop :=
  ∀ n, P13955585447511250111.a n = (A080079 (n + 1) : ℚ)

end A080079

/-!
# A080080: T(n,k) = length of longest carry sequence when adding k to n in binary representation, 1 <= k <= n (triangular array).

The programs for A080080, there is no canonical definition to state claims against.
-/

/-! ## A080080.P10936552618424768741

`A050602(A245300(comp[∑[n]]))`
-/

namespace A080080.P10936552618424768741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050602 (A245300 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A080080.P10936552618424768741

/-! ## A080080.P17955889249857619388

`and(A058394(n), A260450(A230739(n+1)))`
-/

namespace A080080.P17955889249857619388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A058394 n) (A260450 (A230739 (n + 1)).toNat)

end

end A080080.P17955889249857619388

/-! ## A080080.P9635427016628566939

`and(p?[A097324(n+1)], A058394(n))`
-/

namespace A080080.P9635427016628566939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097324 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A058394 n)

end

end A080080.P9635427016628566939

/-! ## A080080.P1249735690131463531

`and(A004273(A022115(n)), A058394(n))`
-/

namespace A080080.P1249735690131463531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004273 (A022115 n).toNat) (A058394 n)

end

end A080080.P1249735690131463531

/-! ## A080080.P13591496596408268267

`and(A058394(n), A061345(A003598(n+1)))`
-/

namespace A080080.P13591496596408268267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A058394 n) (A061345 (A003598 (n + 1)).toNat)

end

end A080080.P13591496596408268267

/-!
# A080081: Beatty sequence for (3+sqrt(13))/2.

The programs for A080081, the canonical program `A080081.P2894289496035499761` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080081 has offset 1).

The definition of A080081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080081.P2894289496035499761

`floor((n+1)*(3+sqrt(13))/2)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080081

/-- `floor((n+1)*(3+sqrt(13))/2)` -/
def P2894289496035499761.Spec : Prop :=
  ∀ n, P2894289496035499761.a n = A080081 (n + 1)

theorem P2894289496035499761.correct : P2894289496035499761.Spec := by
  intro n
  simp only [A080081, Nat.add_sub_cancel]

end A080081

/-! ## A080081.P6192022494257968031

`A080600(1+n)-1`
-/

namespace A080081.P6192022494257968031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080600 (1 + n) - 1

end

end A080081.P6192022494257968031

namespace A080081

/-- `A080600(1+n)-1` -/
def P6192022494257968031.Spec : Prop :=
  ∀ n, P6192022494257968031.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P17242345962529178722

`A001956(1+n)-(n+1)`
-/

namespace A080081.P17242345962529178722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001956 (1 + n) - (n + 1 : ℤ)

end

end A080081.P17242345962529178722

namespace A080081

/-- `A001956(1+n)-(n+1)` -/
def P17242345962529178722.Spec : Prop :=
  ∀ n, P17242345962529178722.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P16632714268067493250

`A188590(n)+a(n-1)` with `a(0)=3`
-/

namespace A080081.P16632714268067493250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A188590 n + a (n - 1)

end

end A080081.P16632714268067493250

namespace A080081

/-- `A188590(n)+a(n-1)` -/
def P16632714268067493250.Spec : Prop :=
  ∀ n, P16632714268067493250.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P2067716353030219296

`A184480(n+1)+2*(n+1)`
-/

namespace A080081.P2067716353030219296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184480 (n + 1) + (2 * (n + 1) : ℤ)

end

end A080081.P2067716353030219296

namespace A080081

/-- `A184480(n+1)+2*(n+1)` -/
def P2067716353030219296.Spec : Prop :=
  ∀ n, P2067716353030219296.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P1772490335754163473

`A080667(n+1)+A184480(n+1)-A184482(n+1)`
-/

namespace A080081.P1772490335754163473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080667 (n + 1) + (A184480 (n + 1) - A184482 (n + 1))

end

end A080081.P1772490335754163473

namespace A080081

/-- `A080667(n+1)+A184480(n+1)-A184482(n+1)` -/
def P1772490335754163473.Spec : Prop :=
  ∀ n, P1772490335754163473.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P3545477035053711403

`A284675(n+2)-(n+3)`
-/

namespace A080081.P3545477035053711403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284675 (n + 2) - (n + 3 : ℤ)

end

end A080081.P3545477035053711403

namespace A080081

/-- `A284675(n+2)-(n+3)` -/
def P3545477035053711403.Spec : Prop :=
  ∀ n, P3545477035053711403.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P8725576755288186301

`A284676(n+2)+2*n`
-/

namespace A080081.P8725576755288186301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284676 (n + 2) + (2 * n : ℤ)

end

end A080081.P8725576755288186301

namespace A080081

/-- `A284676(n+2)+2*n` -/
def P8725576755288186301.Spec : Prop :=
  ∀ n, P8725576755288186301.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P11258163203369463994

`A284678(n+2)-(n+3)`
-/

namespace A080081.P11258163203369463994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284678 (n + 2) - (n + 3 : ℤ)

end

end A080081.P11258163203369463994

namespace A080081

/-- `A284678(n+2)-(n+3)` -/
def P11258163203369463994.Spec : Prop :=
  ∀ n, P11258163203369463994.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P11522310851799304650

`A284679(n+2)+2*n`
-/

namespace A080081.P11522310851799304650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284679 (n + 2) + (2 * n : ℤ)

end

end A080081.P11522310851799304650

namespace A080081

/-- `A284679(n+2)+2*n` -/
def P11522310851799304650.Spec : Prop :=
  ∀ n, P11522310851799304650.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P8324349204844710713

`∑[Δ[A284676(n+1)]+2]`
-/

namespace A080081.P8324349204844710713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284676 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080081.P8324349204844710713

namespace A080081

/-- `∑[Δ[A284676(n+1)]+2]` -/
def P8324349204844710713.Spec : Prop :=
  ∀ n, P8324349204844710713.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P15037640988878632639

`∑[A103093(Δ[A284676(n+1)])]`
-/

namespace A080081.P15037640988878632639
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284676 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103093 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080081.P15037640988878632639

namespace A080081

/-- `∑[A103093(Δ[A284676(n+1)])]` -/
def P15037640988878632639.Spec : Prop :=
  ∀ n, P15037640988878632639.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P28951902295233271

`∑[A336112(Δ[A284678(n+1)])]`
-/

namespace A080081.P28951902295233271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284678 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336112 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080081.P28951902295233271

namespace A080081

/-- `∑[A336112(Δ[A284678(n+1)])]` -/
def P28951902295233271.Spec : Prop :=
  ∀ n, P28951902295233271.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P17033030283017237529

`comp[A155902(n)]`
-/

namespace A080081.P17033030283017237529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155902 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080081.P17033030283017237529

namespace A080081

/-- `comp[A155902(n)]` -/
def P17033030283017237529.Spec : Prop :=
  ∀ n, (P17033030283017237529.a n : ℤ) = A080081 (n + 1)

end A080081

/-! ## A080081.P17486056002276281029

`comp[A276397(n)+n]+1`
-/

namespace A080081.P17486056002276281029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276397 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A080081.P17486056002276281029

namespace A080081

/-- `comp[A276397(n)+n]+1` -/
def P17486056002276281029.Spec : Prop :=
  ∀ n, (P17486056002276281029.a n : ℤ) = A080081 (n + 1)

end A080081

/-! ## A080081.P7325263450760241369

`A155902(3*(n+1))-(n+1)`
-/

namespace A080081.P7325263450760241369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155902 (3 * (n + 1)) - (n + 1 : ℤ)

end

end A080081.P7325263450760241369

namespace A080081

/-- `A155902(3*(n+1))-(n+1)` -/
def P7325263450760241369.Spec : Prop :=
  ∀ n, P7325263450760241369.a n = A080081 (n + 1)

end A080081

/-! ## A080081.P1313302623492899655

`A023443(A080600(n+1))`
-/

namespace A080081.P1313302623492899655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A080600 (n + 1)).toNat

end

end A080081.P1313302623492899655

namespace A080081

/-- `A023443(A080600(n+1))` -/
def P1313302623492899655.Spec : Prop :=
  ∀ n, P1313302623492899655.a n = A080081 (n + 1)

end A080081

/-!
# A080082: Smallest prime p such that there is a gap of exactly 2*prime(n) between p and the next prime.

The programs for A080082, there is no canonical definition to state claims against.
-/

/-! ## A080082.P4340853130927111780

`A000230(A000040(n+1))`
-/

namespace A080082.P4340853130927111780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 (A000040 (n + 1)).toNat

end

end A080082.P4340853130927111780

/-! ## A080082.P18129875857614917904

`A080083(n+1)-2*A000040(n+1)`
-/

namespace A080082.P18129875857614917904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080083 (n + 1) - 2 * A000040 (n + 1)

end

end A080082.P18129875857614917904

/-! ## A080082.P17499980748770581098

`A000230(p?[comp[n²]])`
-/

namespace A080082.P17499980748770581098
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080082.P17499980748770581098

/-! ## A080082.P17334587064188322593

`A045881(p?[xor(1, n)+1])-1`
-/

namespace A080082.P17334587064188322593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045881 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) - 1

end

end A080082.P17334587064188322593

/-! ## A080082.P4306876470306344432

`A080083(n+1)-A100484(n+1)`
-/

namespace A080082.P4306876470306344432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080083 (n + 1) - A100484 (n + 1)

end

end A080082.P4306876470306344432

/-!
# A080083: Smallest prime p such that there is a gap of 2*prime(n) between p and previous prime.

The programs for A080083, there is no canonical definition to state claims against.
-/

/-! ## A080083.P11090292950926969978

`A001632(A000040(n+1))`
-/

namespace A080083.P11090292950926969978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001632 (A000040 (n + 1)).toNat

end

end A080083.P11090292950926969978

/-! ## A080083.P8020726398203354120

`A080082(n+1)+2*A000040(n+1)`
-/

namespace A080083.P8020726398203354120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080082 (n + 1) + 2 * A000040 (n + 1)

end

end A080083.P8020726398203354120

/-! ## A080083.P1332701967455350410

`A001632(p?[comp[n²]])`
-/

namespace A080083.P1332701967455350410
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001632 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080083.P1332701967455350410

/-! ## A080083.P5254210093729090405

`A100484(n+1)+A080082(n+1)`
-/

namespace A080083.P5254210093729090405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) + A080082 (n + 1)

end

end A080083.P5254210093729090405

/-! ## A080083.P13848623569912497918

`A179234(A069675(n+1))`
-/

namespace A080083.P13848623569912497918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179234 (A069675 (n + 1)).toNat

end

end A080083.P13848623569912497918

/-!
# A080084: Number of prime factors in the factorial of the n-th prime, counted with multiplicity.

The programs for A080084, the canonical program `A080084.P16003782271719023560` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080084 has offset 1).

The definition of A080084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080084.P16003782271719023560

`A022559(Δ[A007504(n)])`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080084

/-- `A022559(Δ[A007504(n)])` -/
def P16003782271719023560.Spec : Prop :=
  ∀ n, P16003782271719023560.a n = A080084 (n + 1)

theorem P16003782271719023560.correct : P16003782271719023560.Spec := by
  intro n
  simp only [A080084, Nat.add_sub_cancel]

end A080084

/-! ## A080084.P3285528412595586449

`A022559(A006093(n+1))+1`
-/

namespace A080084.P3285528412595586449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A006093 (n + 1)).toNat + 1

end

end A080084.P3285528412595586449

namespace A080084

/-- `A022559(A006093(n+1))+1` -/
def P3285528412595586449.Spec : Prop :=
  ∀ n, P3285528412595586449.a n = A080084 (n + 1)

end A080084

/-! ## A080084.P6502694934339437446

`fp[A265146(n+1)]+1`
-/

namespace A080084.P6502694934339437446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265146 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P6502694934339437446

namespace A080084

/-- `fp[A265146(n+1)]+1` -/
def P6502694934339437446.Spec : Prop :=
  ∀ n, (P6502694934339437446.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P14807822579696843251

`A022559(eq[1, ∏{e}[n, #+1]-1])`
-/

namespace A080084.P14807822579696843251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A080084.P14807822579696843251

namespace A080084

/-- `A022559(eq[1, ∏{e}[n, #+1]-1])` -/
def P14807822579696843251.Spec : Prop :=
  ∀ n, P14807822579696843251.a n = A080084 (n + 1)

end A080084

/-! ## A080084.P1064286987673403478

`fp[A287352(n+1)]`
-/

namespace A080084.P1064286987673403478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287352 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A080084.P1064286987673403478

namespace A080084

/-- `fp[A287352(n+1)]` -/
def P1064286987673403478.Spec : Prop :=
  ∀ n, (P1064286987673403478.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P16053033237733162304

`fp[A390308(n+2)]+1`
-/

namespace A080084.P16053033237733162304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390308 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P16053033237733162304

namespace A080084

/-- `fp[A390308(n+2)]+1` -/
def P16053033237733162304.Spec : Prop :=
  ∀ n, (P16053033237733162304.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P7454060380871440370

`fp[A391981(n+2)]+1`
-/

namespace A080084.P7454060380871440370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391981 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P7454060380871440370

namespace A080084

/-- `fp[A391981(n+2)]+1` -/
def P7454060380871440370.Spec : Prop :=
  ∀ n, (P7454060380871440370.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P17657039038314457242

`fp[A391982(n+2)]+1`
-/

namespace A080084.P17657039038314457242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P17657039038314457242

namespace A080084

/-- `fp[A391982(n+2)]+1` -/
def P17657039038314457242.Spec : Prop :=
  ∀ n, (P17657039038314457242.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P4247963389849588224

`fp[A296150(n+1)]+1`
-/

namespace A080084.P4247963389849588224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296150 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P4247963389849588224

namespace A080084

/-- `fp[A296150(n+1)]+1` -/
def P4247963389849588224.Spec : Prop :=
  ∀ n, (P4247963389849588224.a n : ℤ) = A080084 (n + 1)

end A080084

/-! ## A080084.P1833526783603443661

`fp[A112798(n+2)]+1`
-/

namespace A080084.P1833526783603443661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A080084.P1833526783603443661

namespace A080084

/-- `fp[A112798(n+2)]+1` -/
def P1833526783603443661.Spec : Prop :=
  ∀ n, (P1833526783603443661.a n : ℤ) = A080084 (n + 1)

end A080084

/-!
# A080085: Number of factors of 2 in the factorial of the n-th prime, counted with multiplicity.

The programs for A080085, the canonical program `A080085.P4216384539738297619` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080085 has offset 1).

The definition of A080085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080085.P4216384539738297619

`A000040(n+1)-A014499(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080085

/-- `A000040(n+1)-A014499(n+1)` -/
def P4216384539738297619.Spec : Prop :=
  ∀ n, P4216384539738297619.a n = A080085 (n + 1)

theorem P4216384539738297619.correct : P4216384539738297619.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel]

end A080085

/-! ## A080085.P13657877035246233887

`1+A294898(A000040(n+1))`
-/

namespace A080085.P13657877035246233887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A294898 (A000040 (n + 1)).toNat

end

end A080085.P13657877035246233887

namespace A080085

/-- `1+A294898(A000040(n+1))` -/
def P13657877035246233887.Spec : Prop :=
  ∀ n, P13657877035246233887.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P12023152146394393340

`A000040(n+1)-A000120(A000040(n+1))`
-/

namespace A080085.P12023152146394393340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A000120 (A000040 (n + 1)).toNat

end

end A080085.P12023152146394393340

namespace A080085

/-- `A000040(n+1)-A000120(A000040(n+1))` -/
def P12023152146394393340.Spec : Prop :=
  ∀ n, P12023152146394393340.a n = A080085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12023152146394393340.correct : P12023152146394393340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080085] [A080085.P12023152146394393340.a, A080085.P4216384539738297619.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A014499, A014499.P9770580101482900462.a, A005187, A005187.P3874015513960485494.a]

end A080085

/-! ## A080085.P11807090846729028705

`A276133(n)+a(n-1)` with `a(0)=1`
-/

namespace A080085.P11807090846729028705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A276133 n + a (n - 1)

end

end A080085.P11807090846729028705

namespace A080085

/-- `A276133(n)+a(n-1)` -/
def P11807090846729028705.Spec : Prop :=
  ∀ n, P11807090846729028705.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P7110520307611083423

`Δ[A007504(n)]-A014499(n+1)`
-/

namespace A080085.P7110520307611083423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014499 (n + 1)

end

end A080085.P7110520307611083423

namespace A080085

/-- `Δ[A007504(n)]-A014499(n+1)` -/
def P7110520307611083423.Spec : Prop :=
  ∀ n, P7110520307611083423.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P12364678253152467784

`A163293(n+1)+A035103(n+1)`
-/

namespace A080085.P12364678253152467784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163293 (n + 1) + A035103 (n + 1)

end

end A080085.P12364678253152467784

namespace A080085

/-- `A163293(n+1)+A035103(n+1)` -/
def P12364678253152467784.Spec : Prop :=
  ∀ n, P12364678253152467784.a n = A080085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12364678253152467784.correct : P12364678253152467784.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel, A080085.P12364678253152467784.a, A080085.P4216384539738297619.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A035103, A035103.P1324719609663575418.a, A163293, A163293.P4247609805888595491.a, A000120, A000120.P2816527436160941581.a, A035100, A035100.P16711503485959756516.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080085

/-! ## A080085.P2616412299420292377

`A084421(n+1)-A000040(n+1)`
-/

namespace A080085.P2616412299420292377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084421 (n + 1) - A000040 (n + 1)

end

end A080085.P2616412299420292377

namespace A080085

/-- `A084421(n+1)-A000040(n+1)` -/
def P2616412299420292377.Spec : Prop :=
  ∀ n, P2616412299420292377.a n = A080085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2616412299420292377.correct : P2616412299420292377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080085] [A080085.P2616412299420292377.a, A080085.P4216384539738297619.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A084421, A084421.P15852507782448595974.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A080085

/-! ## A080085.P13825933363309368930

`A177959(n+1)-A372516(n+1)`
-/

namespace A080085.P13825933363309368930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177959 (n + 1) - A372516 (n + 1)

end

end A080085.P13825933363309368930

namespace A080085

/-- `A177959(n+1)-A372516(n+1)` -/
def P13825933363309368930.Spec : Prop :=
  ∀ n, P13825933363309368930.a n = A080085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13825933363309368930.correct : P13825933363309368930.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel, A080085.P13825933363309368930.a, A080085.P4216384539738297619.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A177959, A177959.P3892879503494814762.a, A372516, A372516.P8084116944890719171.a, A000120, A000120.P2816527436160941581.a, A035103, A035103.P1324719609663575418.a, A005187, A005187.P3874015513960485494.a, A035100, A035100.P16711503485959756516.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080085

/-! ## A080085.P7879943946254526897

`A006093(n+1)+1-A014499(n+1)`
-/

namespace A080085.P7879943946254526897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (1 - A014499 (n + 1))

end

end A080085.P7879943946254526897

namespace A080085

/-- `A006093(n+1)+1-A014499(n+1)` -/
def P7879943946254526897.Spec : Prop :=
  ∀ n, P7879943946254526897.a n = A080085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7879943946254526897.correct : P7879943946254526897.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel, A080085.P7879943946254526897.a, A080085.P4216384539738297619.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A014499, A014499.P9770580101482900462.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080085

/-! ## A080085.P14595638248232700234

`A100484(n+1)/2-A014499(n+1)`
-/

namespace A080085.P14595638248232700234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100484 (n + 1) : ℚ) / 2 - (A014499 (n + 1) : ℚ)

end

end A080085.P14595638248232700234

namespace A080085

/-- `A100484(n+1)/2-A014499(n+1)` -/
def P14595638248232700234.Spec : Prop :=
  ∀ n, P14595638248232700234.a n = (A080085 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14595638248232700234.correct : P14595638248232700234.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel, A080085.P14595638248232700234.a, A080085.P4216384539738297619.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A100484, A100484.P9678625670825099636.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080085

/-! ## A080085.P15910477355666486425

`A084421(n+1)-A100484(n+1)/2`
-/

namespace A080085.P15910477355666486425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084421 (n + 1) : ℚ) - (A100484 (n + 1) : ℚ) / 2

end

end A080085.P15910477355666486425

namespace A080085

/-- `A084421(n+1)-A100484(n+1)/2` -/
def P15910477355666486425.Spec : Prop :=
  ∀ n, P15910477355666486425.a n = (A080085 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15910477355666486425.correct : P15910477355666486425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080085] [A080085.P15910477355666486425.a, A080085.P4216384539738297619.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A084421, A084421.P15852507782448595974.a, A100484, A100484.P9678625670825099636.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A080085

/-! ## A080085.P15170562331939007694

`A065073(n+1)-(A014499(n+1)+A007605(n+1))`
-/

namespace A080085.P15170562331939007694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065073 (n + 1) - (A014499 (n + 1) + A007605 (n + 1))

end

end A080085.P15170562331939007694

namespace A080085

/-- `A065073(n+1)-(A014499(n+1)+A007605(n+1))` -/
def P15170562331939007694.Spec : Prop :=
  ∀ n, P15170562331939007694.a n = A080085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15170562331939007694.correct : P15170562331939007694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080085] [A080085.P15170562331939007694.a, A080085.P4216384539738297619.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007605, A007605.P14521423581831153617.a, A014499, A014499.P9770580101482900462.a, A065073, A065073.P8599182111085404624.a, A000120, A000120.P2816527436160941581.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, A005187, A005187.P3874015513960485494.a]

end A080085

/-! ## A080085.P9909742507759852528

`A035103(n+1)+A177959(n+1)-A014499(n+1)`
-/

namespace A080085.P9909742507759852528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035103 (n + 1) + (A177959 (n + 1) - A014499 (n + 1))

end

end A080085.P9909742507759852528

namespace A080085

/-- `A035103(n+1)+A177959(n+1)-A014499(n+1)` -/
def P9909742507759852528.Spec : Prop :=
  ∀ n, P9909742507759852528.a n = A080085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9909742507759852528.correct : P9909742507759852528.Spec := by
  intro n
  simp only [A080085, Nat.add_sub_cancel, A080085.P9909742507759852528.a, A080085.P4216384539738297619.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014499, A014499.P9770580101482900462.a, A035103, A035103.P1324719609663575418.a, A177959, A177959.P3892879503494814762.a, A000120, A000120.P2816527436160941581.a, A035100, A035100.P16711503485959756516.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080085

/-! ## A080085.P4640566915477681968

`A008578(n+2)-A014499(n+1)`
-/

namespace A080085.P4640566915477681968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) - A014499 (n + 1)

end

end A080085.P4640566915477681968

namespace A080085

/-- `A008578(n+2)-A014499(n+1)` -/
def P4640566915477681968.Spec : Prop :=
  ∀ n, P4640566915477681968.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P15439016348635632040

`A085818(A085971(n+1))-A014499(n+1)`
-/

namespace A080085.P15439016348635632040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085818 (A085971 (n + 1)).toNat - A014499 (n + 1)

end

end A080085.P15439016348635632040

namespace A080085

/-- `A085818(A085971(n+1))-A014499(n+1)` -/
def P15439016348635632040.Spec : Prop :=
  ∀ n, P15439016348635632040.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P4753183428407940043

`A005187(A130290(n+1))`
-/

namespace A080085.P4753183428407940043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A130290 (n + 1)).toNat

end

end A080085.P4753183428407940043

namespace A080085

/-- `A005187(A130290(n+1))` -/
def P4753183428407940043.Spec : Prop :=
  ∀ n, P4753183428407940043.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P7677813535238946822

`A317844(2*A000040(n+1))+1`
-/

namespace A080085.P7677813535238946822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317844 (2 * A000040 (n + 1)).toNat + 1

end

end A080085.P7677813535238946822

namespace A080085

/-- `A317844(2*A000040(n+1))+1` -/
def P7677813535238946822.Spec : Prop :=
  ∀ n, P7677813535238946822.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P13377319056509890835

`A318447(2*A000040(n+1))+1`
-/

namespace A080085.P13377319056509890835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318447 (2 * A000040 (n + 1)).toNat + 1

end

end A080085.P13377319056509890835

namespace A080085

/-- `A318447(2*A000040(n+1))+1` -/
def P13377319056509890835.Spec : Prop :=
  ∀ n, P13377319056509890835.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P1623041297975530316

`A297117(record[A162753(n)])`
-/

namespace A080085.P1623041297975530316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297117 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A080085.P1623041297975530316

namespace A080085

/-- `A297117(record[A162753(n)])` -/
def P1623041297975530316.Spec : Prop :=
  ∀ n, P1623041297975530316.a n = A080085 (n + 1)

end A080085

/-! ## A080085.P7041104159990982307

`A078896(A006093(n+1))`
-/

namespace A080085.P7041104159990982307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078896 (A006093 (n + 1)).toNat

end

end A080085.P7041104159990982307

namespace A080085

/-- `A078896(A006093(n+1))` -/
def P7041104159990982307.Spec : Prop :=
  ∀ n, P7041104159990982307.a n = A080085 (n + 1)

end A080085

/-!
# A080086: Number of factors of 3 in the factorial of the n-th prime, counted with multiplicity.

The programs for A080086, the canonical program `A080086.P10803025907538498928` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080086 has offset 1).

The definition of A080086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080086.P10803025907538498928

`A276376(n)+a(n-1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080086

/-- `A276376(n)+a(n-1)` -/
def P10803025907538498928.Spec : Prop :=
  ∀ n, P10803025907538498928.a n = A080086 (n + 1)

theorem P10803025907538498928.correct : P10803025907538498928.Spec := by
  intro n
  simp only [A080086, Nat.add_sub_cancel]

end A080086

/-! ## A080086.P2217420804316826923

`A004128(A144769(n+1))`
-/

namespace A080086.P2217420804316826923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004128 (A144769 (n + 1)).toNat

end

end A080086.P2217420804316826923

namespace A080086

/-- `A004128(A144769(n+1))` -/
def P2217420804316826923.Spec : Prop :=
  ∀ n, P2217420804316826923.a n = A080086 (n + 1)

end A080086

/-! ## A080086.P7609103283536080913

`A054861(p?[comp[n²]])`
-/

namespace A080086.P7609103283536080913
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054861 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080086.P7609103283536080913

namespace A080086

/-- `A054861(p?[comp[n²]])` -/
def P7609103283536080913.Spec : Prop :=
  ∀ n, P7609103283536080913.a n = A080086 (n + 1)

end A080086

/-! ## A080086.P8739587020689503876

`∑{d}[p?[xor(1, n)+1], A054861(#)]`
-/

namespace A080086.P8739587020689503876
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054861 d

end

end A080086.P8739587020689503876

namespace A080086

/-- `∑{d}[p?[xor(1, n)+1], A054861(#)]` -/
def P8739587020689503876.Spec : Prop :=
  ∀ n, P8739587020689503876.a n = A080086 (n + 1)

end A080086

/-! ## A080086.P14209367157141279372

`A397801(A001749(n+1))`
-/

namespace A080086.P14209367157141279372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397801 (A001749 (n + 1)).toNat

end

end A080086.P14209367157141279372

namespace A080086

/-- `A397801(A001749(n+1))` -/
def P14209367157141279372.Spec : Prop :=
  ∀ n, P14209367157141279372.a n = A080086 (n + 1)

end A080086

/-!
# A080087: Number of factors of 5 in the factorial of the n-th prime, counted with multiplicity.

The programs for A080087, the canonical program `A080087.P17461455938318532576` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080087 has offset 1).

The definition of A080087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080087.P17461455938318532576

`A027868(p?[xor(1, n)])`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080087

/-- `A027868(p?[xor(1, n)])` -/
def P17461455938318532576.Spec : Prop :=
  ∀ n, P17461455938318532576.a n = A080087 (n + 1)

theorem P17461455938318532576.correct : P17461455938318532576.Spec := by
  intro n
  simp only [A080087, Nat.add_sub_cancel]

end A080087

/-! ## A080087.P2436592654832964909

`∑{p}[3*p?[round(8*n/7)], A027868(#)]`
-/

namespace A080087.P2436592654832964909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A027868 p

end

end A080087.P2436592654832964909

namespace A080087

/-- `∑{p}[3*p?[round(8*n/7)], A027868(#)]` -/
def P2436592654832964909.Spec : Prop :=
  ∀ n, P2436592654832964909.a n = A080087 (n + 1)

end A080087

/-!
# A080088: Let r+i*s be the sum of the first-quadrant Gaussian primes dividing prime(n); sequence gives r values.

The programs for A080088, there is no canonical definition to state claims against.
-/

/-! ## A080088.P8176756309380245737

`A078908(p?[comp[n²]])`
-/

namespace A080088.P8176756309380245737
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078908 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080088.P8176756309380245737

/-!
# A080089: Let r+i*s be the sum of the first-quadrant Gaussian primes dividing prime(n); sequence gives s values.

The programs for A080089, there is no canonical definition to state claims against.
-/

/-! ## A080089.P7958806188082257595

`A080088(n+1)*A098033(n+1)`
-/

namespace A080089.P7958806188082257595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080088 (n + 1) * A098033 (n + 1)

end

end A080089.P7958806188082257595

/-! ## A080089.P9944546846868911059

`A078909(p?[comp[n²]])`
-/

namespace A080089.P9944546846868911059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078909 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080089.P9944546846868911059

/-! ## A080089.P9053765191241015266

`A133388(A100484(n+1))`
-/

namespace A080089.P9053765191241015266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133388 (A100484 (n + 1)).toNat

end

end A080089.P9053765191241015266

/-! ## A080089.P14630353240017261065

`A080088(n+1)%A220861(n+1)`
-/

namespace A080089.P14630353240017261065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080088 (n + 1)) (A220861 (n + 1))

end

end A080089.P14630353240017261065

/-! ## A080089.P5739485455074861970

`A362961(A072900(n+1))`
-/

namespace A080089.P5739485455074861970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362961 (A072900 (n + 1)).toNat

end

end A080089.P5739485455074861970

/-! ## A080089.P9107491863271203760

`A099380(p?[comp[n²]])`
-/

namespace A080089.P9107491863271203760
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099380 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A080089.P9107491863271203760

/-!
# A080092: Irregular triangle read by rows, giving prime sequences (p-1|2n) appearing in the n-th von Staudt-Clausen sum.

The programs for A080092, the canonical program `A080092.P1141059548858687428` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080092 has offset 1).

The definition of A080092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 429 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080092.P1141059548858687428

`p?[A138239(abs(1-n))]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A080092

/-- `p?[A138239(abs(1-n))]` -/
def P1141059548858687428.Spec : Prop :=
  ∀ n, P1141059548858687428.a n = A080092 (n + 1)

theorem P1141059548858687428.correct : P1141059548858687428.Spec := by
  intro n
  simp only [A080092, Nat.add_sub_cancel]

end A080092

/-! ## A080092.P9555001790689593920

`p?[floor(A138239(n)+acot(n))]`
-/

namespace A080092.P9555001790689593920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A138239 n : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P9555001790689593920

namespace A080092

/-- `p?[floor(A138239(n)+acot(n))]` -/
def P9555001790689593920.Spec : Prop :=
  ∀ n, P9555001790689593920.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P1335766457488322375

`p?[A138239(n)+A000007(n)]`
-/

namespace A080092.P1335766457488322375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138239 n + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P1335766457488322375

namespace A080092

/-- `p?[A138239(n)+A000007(n)]` -/
def P1335766457488322375.Spec : Prop :=
  ∀ n, P1335766457488322375.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P15280329964406051423

`p?[A054977(n)*A138239(n)]`
-/

namespace A080092.P15280329964406051423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A138239 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P15280329964406051423

namespace A080092

/-- `p?[A054977(n)*A138239(n)]` -/
def P15280329964406051423.Spec : Prop :=
  ∀ n, P15280329964406051423.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P16089438959275035232

`p?[lcm(A138239(n), A141044(n))]`
-/

namespace A080092.P16089438959275035232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A138239 n) (A141044 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A080092.P16089438959275035232

namespace A080092

/-- `p?[lcm(A138239(n), A141044(n))]` -/
def P16089438959275035232.Spec : Prop :=
  ∀ n, (P16089438959275035232.a n : ℤ) = A080092 (n + 1)

end A080092

/-! ## A080092.P6205709057108937672

`p?[A138239(n)*A141044(n+1)]`
-/

namespace A080092.P6205709057108937672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138239 n * A141044 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P6205709057108937672

namespace A080092

/-- `p?[A138239(n)*A141044(n+1)]` -/
def P6205709057108937672.Spec : Prop :=
  ∀ n, P6205709057108937672.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P6019413345777561529

`p?[A000124(C(2, n+2))*A138239(n)]`
-/

namespace A080092.P6019413345777561529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (Nat.choose 2 (n + 2)) * A138239 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P6019413345777561529

namespace A080092

/-- `p?[A000124(C(2, n+2))*A138239(n)]` -/
def P6019413345777561529.Spec : Prop :=
  ∀ n, P6019413345777561529.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P11687958840967926868

`p?[A138243(n)]`
-/

namespace A080092.P11687958840967926868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080092.P11687958840967926868

namespace A080092

/-- `p?[A138243(n)]` -/
def P11687958840967926868.Spec : Prop :=
  ∀ n, P11687958840967926868.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P7000353629975317915

`A138239(lt[1, A138243(n)])`
-/

namespace A080092.P7000353629975317915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138239 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A080092.P7000353629975317915

namespace A080092

/-- `A138239(lt[1, A138243(n)])` -/
def P7000353629975317915.Spec : Prop :=
  ∀ n, P7000353629975317915.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P7089760449497047387

`A138243(lt[1, A138243(n)])`
-/

namespace A080092.P7089760449497047387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A080092.P7089760449497047387

namespace A080092

/-- `A138243(lt[1, A138243(n)])` -/
def P7089760449497047387.Spec : Prop :=
  ∀ n, P7089760449497047387.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P17151469707573550695

`filter[A138243(n), A010051(#)]`
-/

namespace A080092.P17151469707573550695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A080092.P17151469707573550695

namespace A080092

/-- `filter[A138243(n), A010051(#)]` -/
def P17151469707573550695.Spec : Prop :=
  ∀ n, P17151469707573550695.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P12558301850447901347

`filter[A138243(n), A014306(#)]`
-/

namespace A080092.P12558301850447901347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014306 (f1 j).toNat = 1) n)

end

end A080092.P12558301850447901347

namespace A080092

/-- `filter[A138243(n), A014306(#)]` -/
def P12558301850447901347.Spec : Prop :=
  ∀ n, P12558301850447901347.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P16060673208684579332

`filter[A138243(n), A049240(#)]`
-/

namespace A080092.P16060673208684579332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A080092.P16060673208684579332

namespace A080092

/-- `filter[A138243(n), A049240(#)]` -/
def P16060673208684579332.Spec : Prop :=
  ∀ n, P16060673208684579332.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P2705997340858012383

`filter[A138243(n), A053867(#)]`
-/

namespace A080092.P2705997340858012383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A080092.P2705997340858012383

namespace A080092

/-- `filter[A138243(n), A053867(#)]` -/
def P2705997340858012383.Spec : Prop :=
  ∀ n, P2705997340858012383.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P15410183927260912062

`filter[A138243(n), A066829(#)]`
-/

namespace A080092.P15410183927260912062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A080092.P15410183927260912062

namespace A080092

/-- `filter[A138243(n), A066829(#)]` -/
def P15410183927260912062.Spec : Prop :=
  ∀ n, P15410183927260912062.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P155092089589799258

`filter[A138243(n), A069513(#)]`
-/

namespace A080092.P155092089589799258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A080092.P155092089589799258

namespace A080092

/-- `filter[A138243(n), A069513(#)]` -/
def P155092089589799258.Spec : Prop :=
  ∀ n, P155092089589799258.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P9149334380546248163

`filter[A138243(n), A092248(#)]`
-/

namespace A080092.P9149334380546248163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A092248 (f1 j).toNat = 1) n)

end

end A080092.P9149334380546248163

namespace A080092

/-- `filter[A138243(n), A092248(#)]` -/
def P9149334380546248163.Spec : Prop :=
  ∀ n, P9149334380546248163.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P1136842021905901898

`filter[A138243(n), A099104(#)]`
-/

namespace A080092.P1136842021905901898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A099104 (f1 j).toNat = 1) n)

end

end A080092.P1136842021905901898

namespace A080092

/-- `filter[A138243(n), A099104(#)]` -/
def P1136842021905901898.Spec : Prop :=
  ∀ n, P1136842021905901898.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P1342313995530076683

`filter[A138243(n), A101040(#)]`
-/

namespace A080092.P1342313995530076683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A080092.P1342313995530076683

namespace A080092

/-- `filter[A138243(n), A101040(#)]` -/
def P1342313995530076683.Spec : Prop :=
  ∀ n, P1342313995530076683.a n = A080092 (n + 1)

end A080092

/-! ## A080092.P14462521653483330755

`filter[A138243(n), A144101(#)]`
-/

namespace A080092.P14462521653483330755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144101 (f1 j).toNat = 1) n)

end

end A080092.P14462521653483330755

namespace A080092

/-- `filter[A138243(n), A144101(#)]` -/
def P14462521653483330755.Spec : Prop :=
  ∀ n, P14462521653483330755.a n = A080092 (n + 1)

end A080092

/-!
# A080093: Let sum(k>=0, k^n/(2*k+1)!) = (x(n)*e + y(n)/e)/z(n), where x(n) and z(n) are >0, then a(n)=x(n).

The programs for A080093, there is no canonical definition to state claims against.
-/

/-! ## A080093.P5871762496570471484

`lcm(2, A000296(n+1))/2`
-/

namespace A080093.P5871762496570471484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A000296 (n + 1)) : ℚ) / 2

end

end A080093.P5871762496570471484

/-! ## A080093.P5771894729197342671

`A000296(n+1)/(A079978(n)+1)`
-/

namespace A080093.P5771894729197342671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000296 (n + 1) : ℚ) / (A079978 n + 1 : ℚ)

end

end A080093.P5771894729197342671

/-! ## A080093.P1854594730717204724

`A000296(n+1)/Δ[A042965(n+2)]`
-/

namespace A080093.P1854594730717204724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000296 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A080093.P1854594730717204724

/-! ## A080093.P8331595832583534304

`A000296(1+n)/A083039(2*n+3)`
-/

namespace A080093.P8331595832583534304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000296 (1 + n) : ℚ) / (A083039 (2 * n + 3) : ℚ)

end

end A080093.P8331595832583534304

/-! ## A080093.P2605610184969487078

`A000296(n+1)/gcd(2, A000296(2*n+1))`
-/

namespace A080093.P2605610184969487078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000296 (n + 1) : ℚ) / (Int.gcd 2 (A000296 (2 * n + 1)) : ℚ)

end

end A080093.P2605610184969487078

/-!
# A080095: Let sum(k>=0, k^n/(2*k+1)!) = (x(n)*e + y(n)/e)/z(n), where x(n) and z(n) are >0, then a(n)=z(n).

The programs for A080095, the canonical program `A080095.P15324101628598950293` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080095 has offset 1).

The definition of A080095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080095.P15324101628598950293

`8*a(n-3)` with `a(0)=2, a(1)=8, a(2)=16`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080095

/-- `8*a(n-3)` -/
def P15324101628598950293.Spec : Prop :=
  ∀ n, (P15324101628598950293.a n : ℤ) = A080095 (n + 1)

theorem P15324101628598950293.correct : P15324101628598950293.Spec := by
  intro n
  simp only [A080095, Nat.add_sub_cancel]

end A080095

/-! ## A080095.P806008562493245046

`(5-gcd(3, n))*2^n`
-/

namespace A080095.P806008562493245046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - (Nat.gcd 3 n : ℤ)) * (2 ^ n : ℤ)

end

end A080095.P806008562493245046

namespace A080095

/-- `(5-gcd(3, n))*2^n` -/
def P806008562493245046.Spec : Prop :=
  ∀ n, P806008562493245046.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P5656704995965709624

`2*∏[(4^dr(n))%7]`
-/

namespace A080095.P5656704995965709624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ SequenceMachineLib.digitalRoot (n : ℤ) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A080095.P5656704995965709624

namespace A080095

/-- `2*∏[(4^dr(n))%7]` -/
def P5656704995965709624.Spec : Prop :=
  ∀ n, (P5656704995965709624.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P3294439346301129099

`∏[abs(a(n-3))]` with `a(0)=2, a(1)=4, a(2)=2, a(3)=1`
-/

namespace A080095.P3294439346301129099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 2, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A080095.P3294439346301129099

namespace A080095

/-- `∏[abs(a(n-3))]` -/
def P3294439346301129099.Spec : Prop :=
  ∀ n, (P3294439346301129099.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P10029634002148718761

`∏[dr(a(n-3))]` with `a(0)=2, a(1)=4, a(2)=2, a(3)=1`
-/

namespace A080095.P10029634002148718761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 2, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A080095.P10029634002148718761

namespace A080095

/-- `∏[dr(a(n-3))]` -/
def P10029634002148718761.Spec : Prop :=
  ∀ n, (P10029634002148718761.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P10913036324180885520

`2^(∑[(2*n)%3]+1)`
-/

namespace A080095.P10913036324180885520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A080095.P10913036324180885520

namespace A080095

/-- `2^(∑[(2*n)%3]+1)` -/
def P10913036324180885520.Spec : Prop :=
  ∀ n, (P10913036324180885520.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P8274863358856501561

`2^(n²%3+n+1)`
-/

namespace A080095.P8274863358856501561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n ^ 2 % 3 + (n + 1))

end

end A080095.P8274863358856501561

namespace A080095

/-- `2^(n²%3+n+1)` -/
def P8274863358856501561.Spec : Prop :=
  ∀ n, (P8274863358856501561.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P12222765274965339333

`2^(n+2-char[3*n])`
-/

namespace A080095.P12222765274965339333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n + 2 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

end

end A080095.P12222765274965339333

namespace A080095

/-- `2^(n+2-char[3*n])` -/
def P12222765274965339333.Spec : Prop :=
  ∀ n, P12222765274965339333.a n = (A080095 (n + 1) : ℚ)

end A080095

/-! ## A080095.P12586632228558458386

`2^∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A080095.P12586632228558458386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 0] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080095.P12586632228558458386

namespace A080095

/-- `2^∑[floor(a(n-3))]` -/
def P12586632228558458386.Spec : Prop :=
  ∀ n, (P12586632228558458386.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P14903697939549962431

`2^(n+2)/runs[and(n, n+1)]`
-/

namespace A080095.P14903697939549962431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℚ) / ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℚ)

end

end A080095.P14903697939549962431

namespace A080095

/-- `2^(n+2)/runs[and(n, n+1)]` -/
def P14903697939549962431.Spec : Prop :=
  ∀ n, P14903697939549962431.a n = (A080095 (n + 1) : ℚ)

end A080095

/-! ## A080095.P17358420153602363015

`2^(n+2)/runs[or(n+1, n+2)]`
-/

namespace A080095.P17358420153602363015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n + 1) (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℚ) / ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℚ)

end

end A080095.P17358420153602363015

namespace A080095

/-- `2^(n+2)/runs[or(n+1, n+2)]` -/
def P17358420153602363015.Spec : Prop :=
  ∀ n, P17358420153602363015.a n = (A080095 (n + 1) : ℚ)

end A080095

/-! ## A080095.P8808721569649035460

`2^∑[a(n-3)^a(n-2)]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=0`
-/

namespace A080095.P8808721569649035460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 0] fun n f1 =>
  f1 (n - 3) ^ f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080095.P8808721569649035460

namespace A080095

/-- `2^∑[a(n-3)^a(n-2)]` -/
def P8808721569649035460.Spec : Prop :=
  ∀ n, (P8808721569649035460.a n : ℤ) = A080095 (n + 1)

end A080095

/-! ## A080095.P3357465915458899020

`a(n-1)*A153727(n)` with `a(0)=2`
-/

namespace A080095.P3357465915458899020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) * A153727 n

end

end A080095.P3357465915458899020

namespace A080095

/-- `a(n-1)*A153727(n)` -/
def P3357465915458899020.Spec : Prop :=
  ∀ n, P3357465915458899020.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P2084992144625909046

`A000079(A117571(n+1))`
-/

namespace A080095.P2084992144625909046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A117571 (n + 1)).toNat

end

end A080095.P2084992144625909046

namespace A080095

/-- `A000079(A117571(n+1))` -/
def P2084992144625909046.Spec : Prop :=
  ∀ n, P2084992144625909046.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P7082509594208176455

`A016116(A136289(n+1))`
-/

namespace A080095.P7082509594208176455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A136289 (n + 1)).toNat

end

end A080095.P7082509594208176455

namespace A080095

/-- `A016116(A136289(n+1))` -/
def P7082509594208176455.Spec : Prop :=
  ∀ n, P7082509594208176455.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P17545589021302741598

`A143095(A047254(n+1))`
-/

namespace A080095.P17545589021302741598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143095 (A047254 (n + 1)).toNat

end

end A080095.P17545589021302741598

namespace A080095

/-- `A143095(A047254(n+1))` -/
def P17545589021302741598.Spec : Prop :=
  ∀ n, P17545589021302741598.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P12464845466608813169

`A060546(A047268(n+2))`
-/

namespace A080095.P12464845466608813169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (A047268 (n + 2)).toNat

end

end A080095.P12464845466608813169

namespace A080095

/-- `A060546(A047268(n+2))` -/
def P12464845466608813169.Spec : Prop :=
  ∀ n, P12464845466608813169.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P17446559261618784922

`A135530(A047231(n+2))`
-/

namespace A080095.P17446559261618784922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 (A047231 (n + 2)).toNat

end

end A080095.P17446559261618784922

namespace A080095

/-- `A135530(A047231(n+2))` -/
def P17446559261618784922.Spec : Prop :=
  ∀ n, P17446559261618784922.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P13710230611213938370

`A200675(A263536(n+2))`
-/

namespace A080095.P13710230611213938370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200675 (A263536 (n + 2)).toNat

end

end A080095.P13710230611213938370

namespace A080095

/-- `A200675(A263536(n+2))` -/
def P13710230611213938370.Spec : Prop :=
  ∀ n, P13710230611213938370.a n = A080095 (n + 1)

end A080095

/-! ## A080095.P13461340028560108482

`A011782(A131719(2*n)+n+2)`
-/

namespace A080095.P13461340028560108482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A131719 (2 * n) + (n + 2 : ℤ)).toNat

end

end A080095.P13461340028560108482

namespace A080095

/-- `A011782(A131719(2*n)+n+2)` -/
def P13461340028560108482.Spec : Prop :=
  ∀ n, P13461340028560108482.a n = A080095 (n + 1)

end A080095

/-!
# A080096: a(1) = a(2) = 1, a(3) = 2, thereafter a(n) = abs(a(n-1) - a(n-2) - a(n-3)).

The programs for A080096, the canonical program `A080096.P5762593822025304860` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080096 has offset 1).

The definition of A080096 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `abs(a(n-1)-a(n-2)-a(n-3))` (program `A080096.P5762593822025304860`, by `A080096.P5762593822025304860.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080096.P5762593822025304860

`abs(a(n-1)-a(n-2)-a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080096

/-- `abs(a(n-1)-a(n-2)-a(n-3))` -/
def P5762593822025304860.Spec : Prop :=
  ∀ n, P5762593822025304860.a n = A080096 (n + 1)

theorem P5762593822025304860.correct : P5762593822025304860.Spec := by
  intro n
  simp only [A080096, Nat.add_sub_cancel]

end A080096

/-! ## A080096.P2874484876000910553

`abs(A256243(n+5)-A256244(n+5))`
-/

namespace A080096.P2874484876000910553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A256243 (n + 5) - A256244 (n + 5)|

end

end A080096.P2874484876000910553

namespace A080096

/-- `abs(A256243(n+5)-A256244(n+5))` -/
def P2874484876000910553.Spec : Prop :=
  ∀ n, P2874484876000910553.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P15243702149489943225

`A088226(7+n)`
-/

namespace A080096.P15243702149489943225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (7 + n)

end

end A080096.P15243702149489943225

namespace A080096

/-- `A088226(7+n)` -/
def P15243702149489943225.Spec : Prop :=
  ∀ n, P15243702149489943225.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P3978504516257515887

`A086520(n+6)-a(n-1)` with `a(0)=1`
-/

namespace A080096.P3978504516257515887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A086520 (n + 6) - a (n - 1)

end

end A080096.P3978504516257515887

namespace A080096

/-- `A086520(n+6)-a(n-1)` -/
def P3978504516257515887.Spec : Prop :=
  ∀ n, P3978504516257515887.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P5836874767626103093

`A053615(A256243(n+1)+n+3)`
-/

namespace A080096.P5836874767626103093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (A256243 (n + 1) + (n + 3 : ℤ)).toNat

end

end A080096.P5836874767626103093

namespace A080096

/-- `A053615(A256243(n+1)+n+3)` -/
def P5836874767626103093.Spec : Prop :=
  ∀ n, P5836874767626103093.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P15606215635121693447

`A090996(A078446(n+7)-1)`
-/

namespace A080096.P15606215635121693447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090996 (A078446 (n + 7) - 1).toNat

end

end A080096.P15606215635121693447

namespace A080096

/-- `A090996(A078446(n+7)-1)` -/
def P15606215635121693447.Spec : Prop :=
  ∀ n, P15606215635121693447.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P14168380635749607595

`A000120(A078446(n+7)-1)`
-/

namespace A080096.P14168380635749607595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A078446 (n + 7) - 1).toNat

end

end A080096.P14168380635749607595

namespace A080096

/-- `A000120(A078446(n+7)-1)` -/
def P14168380635749607595.Spec : Prop :=
  ∀ n, P14168380635749607595.a n = A080096 (n + 1)

end A080096

/-! ## A080096.P10137387761473952197

`A277700(A078446(n+7)-1)`
-/

namespace A080096.P10137387761473952197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277700 (A078446 (n + 7) - 1).toNat

end

end A080096.P10137387761473952197

namespace A080096

/-- `A277700(A078446(n+7)-1)` -/
def P10137387761473952197.Spec : Prop :=
  ∀ n, P10137387761473952197.a n = A080096 (n + 1)

end A080096

/-!
# A080097: a(n) = Fibonacci(n+2)^2 - 1.

The programs for A080097, the canonical program `A080097.P7305383874101975080` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080097 has offset 0).

The definition of A080097 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+2)²-1` (program `A080097.P7305383874101975080`, by `A080097.P7305383874101975080.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080097.P9310667713065443844

`ogf((3x-x^2)/(1-3x+3x^3-x^4))`
-/

namespace A080097.P9310667713065443844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -1] [1, -3, 0, 3, -1] n

end

end A080097.P9310667713065443844

namespace A080097

/-- `ogf((3x-x^2)/(1-3x+3x^3-x^4))` -/
def P9310667713065443844.Spec : Prop :=
  ∀ n, P9310667713065443844.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9310667713065443844.correct : P9310667713065443844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P9310667713065443844.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a]

end A080097

/-! ## A080097.P9347902963338176847

`3*a(n-1)-3*a(n-3)+a(n-4)` with `a(0)=0, a(1)=3, a(2)=8, a(3)=24`
-/

namespace A080097.P9347902963338176847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 8, 24] fun n a =>
  3 * a (n - 1) - 3 * a (n - 3) + a (n - 4)

end

end A080097.P9347902963338176847

namespace A080097

/-- `3*a(n-1)-3*a(n-3)+a(n-4)` -/
def P9347902963338176847.Spec : Prop :=
  ∀ n, P9347902963338176847.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9347902963338176847.correct : P9347902963338176847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P9347902963338176847.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a]

end A080097

/-! ## A080097.P7305383874101975080

`A000045(n+2)²-1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080097

/-- `A000045(n+2)²-1` -/
def P7305383874101975080.Spec : Prop :=
  ∀ n, P7305383874101975080.a n = A080097 n

theorem P7305383874101975080.correct : P7305383874101975080.Spec := by
  intro n
  simp only [A080097]

end A080097

/-! ## A080097.P9759215422776273460

`A027941(n)+2*A001654(n)`
-/

namespace A080097.P9759215422776273460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 n + 2 * A001654 n

end

end A080097.P9759215422776273460

namespace A080097

/-- `A027941(n)+2*A001654(n)` -/
def P9759215422776273460.Spec : Prop :=
  ∀ n, P9759215422776273460.a n = A080097 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9759215422776273460.correct : P9759215422776273460.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080097] [A080097.P9759215422776273460.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A001654, A001654.P2587154079132953885.a, A027941, A027941.P8226647174057246379.a]

end A080097

/-! ## A080097.P487668171244824296

`(A000032(2*n+4)-2*(-1)^n-5)/5`
-/

namespace A080097.P487668171244824296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n + 4) - 2 * (-1) ^ n - 5 : ℚ) / 5

end

end A080097.P487668171244824296

namespace A080097

/-- `(A000032(2*n+4)-2*(-1)^n-5)/5` -/
def P487668171244824296.Spec : Prop :=
  ∀ n, P487668171244824296.a n = (A080097 n : ℚ)

end A080097

/-! ## A080097.P3092734854346576746

`Δ[a(n-2)-a(n-1)]²-1` with `a(0)=0, a(1)=1`
-/

namespace A080097.P3092734854346576746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P3092734854346576746

namespace A080097

/-- `Δ[a(n-2)-a(n-1)]²-1` -/
def P3092734854346576746.Spec : Prop :=
  ∀ n, P3092734854346576746.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3092734854346576746.correct : P3092734854346576746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P3092734854346576746.f1, A080097.P3092734854346576746.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a]

end A080097

/-! ## A080097.P12177235762338141963

`∑[a(n-1)+a(n-2)]²-1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A080097.P12177235762338141963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 1

end

end A080097.P12177235762338141963

namespace A080097

/-- `∑[a(n-1)+a(n-2)]²-1` -/
def P12177235762338141963.Spec : Prop :=
  ∀ n, P12177235762338141963.a n = A080097 n

end A080097

/-! ## A080097.P7109815746043270970

`∑[A226205(n+2)]`
-/

namespace A080097.P7109815746043270970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226205 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080097.P7109815746043270970

namespace A080097

/-- `∑[A226205(n+2)]` -/
def P7109815746043270970.Spec : Prop :=
  ∀ n, P7109815746043270970.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7109815746043270970.correct : P7109815746043270970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P7109815746043270970.f1, A080097.P7109815746043270970.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A226205, A226205.P5545349201664832376.a]

end A080097

/-! ## A080097.P3347286411788627389

`∑[A195971(2*n)]`
-/

namespace A080097.P3347286411788627389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195971 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080097.P3347286411788627389

namespace A080097

/-- `∑[A195971(2*n)]` -/
def P3347286411788627389.Spec : Prop :=
  ∀ n, P3347286411788627389.a n = A080097 n

end A080097

/-! ## A080097.P4052820534993338049

`A007598(n+2)-1`
-/

namespace A080097.P4052820534993338049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (n + 2) - 1

end

end A080097.P4052820534993338049

namespace A080097

/-- `A007598(n+2)-1` -/
def P4052820534993338049.Spec : Prop :=
  ∀ n, P4052820534993338049.a n = A080097 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4052820534993338049.correct : P4052820534993338049.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080097] [A080097.P4052820534993338049.a, A080097.P7305383874101975080.a] []

end A080097

/-! ## A080097.P14525884417355255609

`A245306(n+2)-2`
-/

namespace A080097.P14525884417355255609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245306 (n + 2) - 2

end

end A080097.P14525884417355255609

namespace A080097

/-- `A245306(n+2)-2` -/
def P14525884417355255609.Spec : Prop :=
  ∀ n, P14525884417355255609.a n = A080097 n

/-- Found by the tactic `unfold_references`. -/
theorem P14525884417355255609.correct : P14525884417355255609.Spec := by
  intro n
  simp only [A080097, Nat.add_sub_cancel, A080097.P14525884417355255609.a, A080097.P7305383874101975080.a, A000045, A000045.P11838749114346432762.a, A245306, A245306.P10470454293037442129.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080097

/-! ## A080097.P1714930988246736013

`∑[abs(A121646(n+2))]`
-/

namespace A080097.P1714930988246736013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A121646 (n + 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080097.P1714930988246736013

namespace A080097

/-- `∑[abs(A121646(n+2))]` -/
def P1714930988246736013.Spec : Prop :=
  ∀ n, P1714930988246736013.a n = A080097 n

end A080097

/-! ## A080097.P17623556282759801300

`Δ[A001911(n)]²-1`
-/

namespace A080097.P17623556282759801300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P17623556282759801300

namespace A080097

/-- `Δ[A001911(n)]²-1` -/
def P17623556282759801300.Spec : Prop :=
  ∀ n, P17623556282759801300.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17623556282759801300.correct : P17623556282759801300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P17623556282759801300.f1, A080097.P17623556282759801300.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A001911, A001911.P2299546665043418976.a]

end A080097

/-! ## A080097.P10583619669492169925

`Δ[A018910(n)]²-1`
-/

namespace A080097.P10583619669492169925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P10583619669492169925

namespace A080097

/-- `Δ[A018910(n)]²-1` -/
def P10583619669492169925.Spec : Prop :=
  ∀ n, P10583619669492169925.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10583619669492169925.correct : P10583619669492169925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P10583619669492169925.f1, A080097.P10583619669492169925.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A018910, A018910.P6801859677616987351.a]

end A080097

/-! ## A080097.P4143624528302900994

`Δ[A020695(n)]²-1`
-/

namespace A080097.P4143624528302900994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P4143624528302900994

namespace A080097

/-- `Δ[A020695(n)]²-1` -/
def P4143624528302900994.Spec : Prop :=
  ∀ n, P4143624528302900994.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4143624528302900994.correct : P4143624528302900994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P4143624528302900994.f1, A080097.P4143624528302900994.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a]

end A080097

/-! ## A080097.P3656522042803992296

`Δ[A048577(n)]²-1`
-/

namespace A080097.P3656522042803992296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P3656522042803992296

namespace A080097

/-- `Δ[A048577(n)]²-1` -/
def P3656522042803992296.Spec : Prop :=
  ∀ n, P3656522042803992296.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3656522042803992296.correct : P3656522042803992296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P3656522042803992296.f1, A080097.P3656522042803992296.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A048577, A048577.P13834030148595370685.a]

end A080097

/-! ## A080097.P6729218424913345637

`Δ[A355020(n)]²-1`
-/

namespace A080097.P6729218424913345637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A080097.P6729218424913345637

namespace A080097

/-- `Δ[A355020(n)]²-1` -/
def P6729218424913345637.Spec : Prop :=
  ∀ n, P6729218424913345637.a n = A080097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6729218424913345637.correct : P6729218424913345637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080097] [A080097.P6729218424913345637.f1, A080097.P6729218424913345637.a, A080097.P7305383874101975080.a] [A000045, A000045.P11838749114346432762.a, A355020, A355020.P11655395210472108157.a]

end A080097

/-! ## A080097.P15681624067358751716

`record[A079977(n)²-1]`
-/

namespace A080097.P15681624067358751716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 n ^ 2 - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080097.P15681624067358751716

namespace A080097

/-- `record[A079977(n)²-1]` -/
def P15681624067358751716.Spec : Prop :=
  ∀ n, P15681624067358751716.a n = A080097 n

end A080097

/-! ## A080097.P9251295355341668049

`record[A097575(n)²-1]`
-/

namespace A080097.P9251295355341668049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097575 n ^ 2 - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080097.P9251295355341668049

namespace A080097

/-- `record[A097575(n)²-1]` -/
def P9251295355341668049.Spec : Prop :=
  ∀ n, P9251295355341668049.a n = A080097 n

end A080097

/-!
# A080098: Triangle T(n,k) = n OR k, 0 <= k <= n, bitwise logical OR, read by rows.

The programs for A080098, the canonical program `A080098.P7543541268193481793` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080098 has offset 0).

The definition of A080098 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080098.P17283877208662785276

`or(col(n), row(n))`
-/

namespace A080098.P17283877208662785276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)

end

end A080098.P17283877208662785276

namespace A080098

/-- `or(col(n), row(n))` -/
def P17283877208662785276.Spec : Prop :=
  ∀ n, (P17283877208662785276.a n : ℤ) = A080098 n

end A080098

/-! ## A080098.P7709278009152068712

`or(∑[abs(T(n-1,k))], col(n))` with `a(0)=0, a(1)=1`
-/

namespace A080098.P7709278009152068712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triCol n)

end

end A080098.P7709278009152068712

namespace A080098

/-- `or(∑[abs(T(n-1,k))], col(n))` -/
def P7709278009152068712.Spec : Prop :=
  ∀ n, (P7709278009152068712.a n : ℤ) = A080098 n

end A080098

/-! ## A080098.P17012932569458554337

`or(n%or(1, row(n)), row(n))`
-/

namespace A080098.P17012932569458554337
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n % Nat.lor 1 (SequenceMachineLib.triRow n)) (SequenceMachineLib.triRow n)

end

end A080098.P17012932569458554337

namespace A080098

/-- `or(n%or(1, row(n)), row(n))` -/
def P17012932569458554337.Spec : Prop :=
  ∀ n, (P17012932569458554337.a n : ℤ) = A080098 n

end A080098

/-! ## A080098.P136078617373094133

`row(n)+and(-(row(n)+1), col(n))`
-/

namespace A080098.P136078617373094133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) + Int.land (-(SequenceMachineLib.triRow n + 1 : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A080098.P136078617373094133

namespace A080098

/-- `row(n)+and(-(row(n)+1), col(n))` -/
def P136078617373094133.Spec : Prop :=
  ∀ n, P136078617373094133.a n = A080098 n

end A080098

/-! ## A080098.P1305419059142703900

`row(n)+col(n)-and(col(n), row(n))`
-/

namespace A080098.P1305419059142703900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - (Nat.land (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ)

end

end A080098.P1305419059142703900

namespace A080098

/-- `row(n)+col(n)-and(col(n), row(n))` -/
def P1305419059142703900.Spec : Prop :=
  ∀ n, P1305419059142703900.a n = A080098 n

end A080098

/-! ## A080098.P13499694209780814190

`or(comp[∑[n-1]-1]-n, col(n))`
-/

namespace A080098.P13499694209780814190
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A080098.P13499694209780814190

namespace A080098

/-- `or(comp[∑[n-1]-1]-n, col(n))` -/
def P13499694209780814190.Spec : Prop :=
  ∀ n, P13499694209780814190.a n = A080098 n

end A080098

/-! ## A080098.P18080058438094653639

`or(col(n), A003056(n))`
-/

namespace A080098.P18080058438094653639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.triCol n : ℤ) (A003056 n)

end

end A080098.P18080058438094653639

namespace A080098

/-- `or(col(n), A003056(n))` -/
def P18080058438094653639.Spec : Prop :=
  ∀ n, P18080058438094653639.a n = A080098 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18080058438094653639.correct : P18080058438094653639.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080098] [A080098.P18080058438094653639.a, A080098.P7543541268193481793.a] []

end A080098

/-! ## A080098.P6597368891261638664

`or(row(n), A002262(n))`
-/

namespace A080098.P6597368891261638664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.triRow n : ℤ) (A002262 n)

end

end A080098.P6597368891261638664

namespace A080098

/-- `or(row(n), A002262(n))` -/
def P6597368891261638664.Spec : Prop :=
  ∀ n, P6597368891261638664.a n = A080098 n

end A080098

/-! ## A080098.P9760262669222025199

`or(A002260(n+1)-1, comp[∑[n]]%(n+2))`
-/

namespace A080098.P9760262669222025199
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002260 (n + 1) - 1) ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 2) : ℕ) : ℤ)

end

end A080098.P9760262669222025199

namespace A080098

/-- `or(A002260(n+1)-1, comp[∑[n]]%(n+2))` -/
def P9760262669222025199.Spec : Prop :=
  ∀ n, P9760262669222025199.a n = A080098 n

end A080098

/-! ## A080098.P15606579471444931979

`A080099(n)+A051933(n)`
-/

namespace A080098.P15606579471444931979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080099 n + A051933 n

end

end A080098.P15606579471444931979

namespace A080098

/-- `A080099(n)+A051933(n)` -/
def P15606579471444931979.Spec : Prop :=
  ∀ n, P15606579471444931979.a n = A080098 n

end A080098

/-! ## A080098.P6629319900528997401

`A051162(n-A080099(n))`
-/

namespace A080098.P6629319900528997401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 ((n : ℤ) - A080099 n).toNat

end

end A080098.P6629319900528997401

namespace A080098

/-- `A051162(n-A080099(n))` -/
def P6629319900528997401.Spec : Prop :=
  ∀ n, P6629319900528997401.a n = A080098 n

end A080098

/-! ## A080098.P6907348017090971602

`A051933(n-A080099(n))`
-/

namespace A080098.P6907348017090971602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051933 ((n : ℤ) - A080099 n).toNat

end

end A080098.P6907348017090971602

namespace A080098

/-- `A051933(n-A080099(n))` -/
def P6907348017090971602.Spec : Prop :=
  ∀ n, P6907348017090971602.a n = A080098 n

end A080098

/-! ## A080098.P7543541268193481793

`or(A002262(n), A003056(n))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080098

/-- `or(A002262(n), A003056(n))` -/
def P7543541268193481793.Spec : Prop :=
  ∀ n, P7543541268193481793.a n = A080098 n

theorem P7543541268193481793.correct : P7543541268193481793.Spec := by
  intro n
  simp only [A080098]

end A080098

/-! ## A080098.P12183482753808049285

`or(A002262(n), A051933(n))`
-/

namespace A080098.P12183482753808049285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002262 n) (A051933 n)

end

end A080098.P12183482753808049285

namespace A080098

/-- `or(A002262(n), A051933(n))` -/
def P12183482753808049285.Spec : Prop :=
  ∀ n, P12183482753808049285.a n = A080098 n

end A080098

/-! ## A080098.P16254676109712927491

`(A051933(n)+A051162(n))/2`
-/

namespace A080098.P16254676109712927491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051933 n + A051162 n : ℚ) / 2

end

end A080098.P16254676109712927491

namespace A080098

/-- `(A051933(n)+A051162(n))/2` -/
def P16254676109712927491.Spec : Prop :=
  ∀ n, P16254676109712927491.a n = (A080098 n : ℚ)

end A080098

/-! ## A080098.P4768777230039109707

`or(A002260(n+1)-1, A003056(n))`
-/

namespace A080098.P4768777230039109707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002260 (n + 1) - 1) (A003056 n)

end

end A080098.P4768777230039109707

namespace A080098

/-- `or(A002260(n+1)-1, A003056(n))` -/
def P4768777230039109707.Spec : Prop :=
  ∀ n, P4768777230039109707.a n = A080098 n

/-- Found by the tactic `unfold_references`. -/
theorem P4768777230039109707.correct : P4768777230039109707.Spec := by
  intro n
  simp only [A080098, Nat.add_sub_cancel, A080098.P4768777230039109707.a, A080098.P7543541268193481793.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A080098

/-! ## A080098.P7333356267672655455

`or(A003056(n), A057554(2*n+1))`
-/

namespace A080098.P7333356267672655455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003056 n) (A057554 (2 * n + 1))

end

end A080098.P7333356267672655455

namespace A080098

/-- `or(A003056(n), A057554(2*n+1))` -/
def P7333356267672655455.Spec : Prop :=
  ∀ n, P7333356267672655455.a n = A080098 n

end A080098

/-! ## A080098.P11338114258561429477

`or(A002262(n), A163530(A163334(n)))`
-/

namespace A080098.P11338114258561429477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002262 n) (A163530 (A163334 n).toNat)

end

end A080098.P11338114258561429477

namespace A080098

/-- `or(A002262(n), A163530(A163334(n)))` -/
def P11338114258561429477.Spec : Prop :=
  ∀ n, P11338114258561429477.a n = A080098 n

end A080098

/-! ## A080098.P16565076915331570451

`or(A003056(n), A023443(A002260(n+1)))`
-/

namespace A080098.P16565076915331570451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003056 n) (A023443 (A002260 (n + 1)).toNat)

end

end A080098.P16565076915331570451

namespace A080098

/-- `or(A003056(n), A023443(A002260(n+1)))` -/
def P16565076915331570451.Spec : Prop :=
  ∀ n, P16565076915331570451.a n = A080098 n

end A080098

/-! ## A080098.P12181280359911041726

`or(A025581(n)+A002262(n), A002262(n))`
-/

namespace A080098.P12181280359911041726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025581 n + A002262 n) (A002262 n)

end

end A080098.P12181280359911041726

namespace A080098

/-- `or(A025581(n)+A002262(n), A002262(n))` -/
def P12181280359911041726.Spec : Prop :=
  ∀ n, P12181280359911041726.a n = A080098 n

end A080098

/-!
# A080099: Triangle T(n,k) = n AND k, 0<=k<=n, bitwise logical AND, read by rows.

The programs for A080099, the canonical program `A080099.P15784613007183456214` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080099 has offset 0).

The definition of A080099 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080099.P14647054303996245597

`and(col(n), row(n))`
-/

namespace A080099.P14647054303996245597
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)

end

end A080099.P14647054303996245597

namespace A080099

/-- `and(col(n), row(n))` -/
def P14647054303996245597.Spec : Prop :=
  ∀ n, (P14647054303996245597.a n : ℤ) = A080099 n

end A080099

/-! ## A080099.P13325847966812079780

`and(∑[abs(T(n-1,k))], col(n))` with `a(0)=0, a(1)=1`
-/

namespace A080099.P13325847966812079780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triCol n)

end

end A080099.P13325847966812079780

namespace A080099

/-- `and(∑[abs(T(n-1,k))], col(n))` -/
def P13325847966812079780.Spec : Prop :=
  ∀ n, (P13325847966812079780.a n : ℤ) = A080099 n

end A080099

/-! ## A080099.P10278068436490866820

`and(comp[∑[n+2]]-n, col(n))`
-/

namespace A080099.P10278068436490866820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A080099.P10278068436490866820

namespace A080099

/-- `and(comp[∑[n+2]]-n, col(n))` -/
def P10278068436490866820.Spec : Prop :=
  ∀ n, P10278068436490866820.a n = A080099 n

end A080099

/-! ## A080099.P5051706218022791597

`row(n)+col(n)-or(col(n), row(n))`
-/

namespace A080099.P5051706218022791597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - (Nat.lor (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ)

end

end A080099.P5051706218022791597

namespace A080099

/-- `row(n)+col(n)-or(col(n), row(n))` -/
def P5051706218022791597.Spec : Prop :=
  ∀ n, P5051706218022791597.a n = A080099 n

end A080099

/-! ## A080099.P6183944469731440395

`and(col(n), A003056(n))`
-/

namespace A080099.P6183944469731440395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.triCol n : ℤ) (A003056 n)

end

end A080099.P6183944469731440395

namespace A080099

/-- `and(col(n), A003056(n))` -/
def P6183944469731440395.Spec : Prop :=
  ∀ n, P6183944469731440395.a n = A080099 n

end A080099

/-! ## A080099.P8409788166845502220

`and(col(n), A265705(n))`
-/

namespace A080099.P8409788166845502220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.triCol n : ℤ) (A265705 n)

end

end A080099.P8409788166845502220

namespace A080099

/-- `and(col(n), A265705(n))` -/
def P8409788166845502220.Spec : Prop :=
  ∀ n, P8409788166845502220.a n = A080099 n

end A080099

/-! ## A080099.P14596643852722944045

`and(row(n), A002262(n))`
-/

namespace A080099.P14596643852722944045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.triRow n : ℤ) (A002262 n)

end

end A080099.P14596643852722944045

namespace A080099

/-- `and(row(n), A002262(n))` -/
def P14596643852722944045.Spec : Prop :=
  ∀ n, P14596643852722944045.a n = A080099 n

end A080099

/-! ## A080099.P14542397195207758247

`and(row(n), A057554(2*n+1))`
-/

namespace A080099.P14542397195207758247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.triRow n : ℤ) (A057554 (2 * n + 1))

end

end A080099.P14542397195207758247

namespace A080099

/-- `and(row(n), A057554(2*n+1))` -/
def P14542397195207758247.Spec : Prop :=
  ∀ n, P14542397195207758247.a n = A080099 n

end A080099

/-! ## A080099.P15784613007183456214

`A051162(n)-A080098(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080099

/-- `A051162(n)-A080098(n)` -/
def P15784613007183456214.Spec : Prop :=
  ∀ n, P15784613007183456214.a n = A080099 n

theorem P15784613007183456214.correct : P15784613007183456214.Spec := by
  intro n
  simp only [A080099]

end A080099

/-! ## A080099.P12639655984117115844

`A080098(n)-A051933(n)`
-/

namespace A080099.P12639655984117115844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 n - A051933 n

end

end A080099.P12639655984117115844

namespace A080099

/-- `A080098(n)-A051933(n)` -/
def P12639655984117115844.Spec : Prop :=
  ∀ n, P12639655984117115844.a n = A080099 n

end A080099

/-! ## A080099.P18430744221832273179

`and(A002262(n), A003056(n))`
-/

namespace A080099.P18430744221832273179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002262 n) (A003056 n)

end

end A080099.P18430744221832273179

namespace A080099

/-- `and(A002262(n), A003056(n))` -/
def P18430744221832273179.Spec : Prop :=
  ∀ n, P18430744221832273179.a n = A080099 n

end A080099

/-! ## A080099.P305711870678412431

`and(A002262(n), A265705(n))`
-/

namespace A080099.P305711870678412431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002262 n) (A265705 n)

end

end A080099.P305711870678412431

namespace A080099

/-- `and(A002262(n), A265705(n))` -/
def P305711870678412431.Spec : Prop :=
  ∀ n, P305711870678412431.a n = A080099 n

end A080099

/-! ## A080099.P1958631479912521908

`and(∑[A073424(n)], A002262(n))`
-/

namespace A080099.P1958631479912521908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A002262 n)

end

end A080099.P1958631479912521908

namespace A080099

/-- `and(∑[A073424(n)], A002262(n))` -/
def P1958631479912521908.Spec : Prop :=
  ∀ n, P1958631479912521908.a n = A080099 n

end A080099

/-! ## A080099.P13761895987912634619

`(A051162(n)-A051933(n))/2`
-/

namespace A080099.P13761895987912634619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051162 n - A051933 n : ℚ) / 2

end

end A080099.P13761895987912634619

namespace A080099

/-- `(A051162(n)-A051933(n))/2` -/
def P13761895987912634619.Spec : Prop :=
  ∀ n, P13761895987912634619.a n = (A080099 n : ℚ)

end A080099

/-! ## A080099.P2542890270734221451

`and(A003056(n), A057554(Δ[n²]))`
-/

namespace A080099.P2542890270734221451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003056 n) (A057554 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A080099.P2542890270734221451

namespace A080099

/-- `and(A003056(n), A057554(Δ[n²]))` -/
def P2542890270734221451.Spec : Prop :=
  ∀ n, P2542890270734221451.a n = A080099 n

end A080099

/-! ## A080099.P1442455750994957256

`and(A002260(n+1)-1, A003056(n))`
-/

namespace A080099.P1442455750994957256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002260 (n + 1) - 1) (A003056 n)

end

end A080099.P1442455750994957256

namespace A080099

/-- `and(A002260(n+1)-1, A003056(n))` -/
def P1442455750994957256.Spec : Prop :=
  ∀ n, P1442455750994957256.a n = A080099 n

end A080099

/-! ## A080099.P9462621833410103734

`and(A025581(n)+A002262(n), A002262(n))`
-/

namespace A080099.P9462621833410103734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025581 n + A002262 n) (A002262 n)

end

end A080099.P9462621833410103734

namespace A080099

/-- `and(A025581(n)+A002262(n), A002262(n))` -/
def P9462621833410103734.Spec : Prop :=
  ∀ n, P9462621833410103734.a n = A080099 n

end A080099

/-! ## A080099.P1612070880933203255

`and(A002262(n), A003984(n-A002262(n)))`
-/

namespace A080099.P1612070880933203255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002262 n) (A003984 ((n : ℤ) - A002262 n).toNat)

end

end A080099.P1612070880933203255

namespace A080099

/-- `and(A002262(n), A003984(n-A002262(n)))` -/
def P1612070880933203255.Spec : Prop :=
  ∀ n, P1612070880933203255.a n = A080099 n

end A080099

/-! ## A080099.P14485679510772955771

`and(A002262(n), A003987(n-A002262(n)))`
-/

namespace A080099.P14485679510772955771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002262 n) (A003987 ((n : ℤ) - A002262 n).toNat)

end

end A080099.P14485679510772955771

namespace A080099

/-- `and(A002262(n), A003987(n-A002262(n)))` -/
def P14485679510772955771.Spec : Prop :=
  ∀ n, P14485679510772955771.a n = A080099 n

end A080099

/-! ## A080099.P9119275295057359078

`and(A002262(n), A025581(n-A002262(n)))`
-/

namespace A080099.P9119275295057359078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002262 n) (A025581 ((n : ℤ) - A002262 n).toNat)

end

end A080099.P9119275295057359078

namespace A080099

/-- `and(A002262(n), A025581(n-A002262(n)))` -/
def P9119275295057359078.Spec : Prop :=
  ∀ n, P9119275295057359078.a n = A080099 n

end A080099

