import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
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
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A374000: a(n) = Product_{i=1..m} prime(k + T(n,i)) where k = pi(A186702(n)), T(n,i) is the i-th term in row n of A186634, and m = length of row n of A186634.

The programs for A374000, there is no canonical definition to state claims against.
-/

/-! ## A374000.P2294497106345110546

`A181836(eq[3, A103502(2*(n+2))])`
-/

namespace A374000.P2294497106345110546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103502 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181836 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A374000.P2294497106345110546

/-!
# A374001: a(n) is the number of elements z of Z_p[i] such that #{z^k, k >= 0} = p^2-1 (where p denotes A002145(n), the n-th prime number congruent to 3 modulo 4).

The programs for A374001, there is no canonical definition to state claims against.
-/

/-! ## A374001.P5942306285520075324

`2*A319210(A002145(n+1))`
-/

namespace A374001.P5942306285520075324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A319210 (A002145 (n + 1)).toNat

end

end A374001.P5942306285520075324

/-! ## A374001.P17472724041495477553

`A000010(record[A227334(n+3)])`
-/

namespace A374001.P17472724041495477553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227334 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A374001.P17472724041495477553

/-!
# A374004: a(n) = (1 + (n+3)^2 - (n-4)*(-1)^n)/2.

The programs for A374004, the canonical program `A374004.P1867741992155241888` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374004 has offset 1).

The definition of A374004 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+4)²-(n-3)*(-1)^(n+1))/2` (program `A374004.P17310505779286697129`, by `A374004.P17310505779286697129.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374004.P2521758581395185869

`ogf((7+7x-10x^2-7x^3+7x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374004.P2521758581395185869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 7, -10, -7, 7] [1, -1, -2, 2, 1, -1] n

end

end A374004.P2521758581395185869

namespace A374004

/-- `ogf((7+7x-10x^2-7x^3+7x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P2521758581395185869.Spec : Prop :=
  ∀ n, P2521758581395185869.a n = A374004 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2521758581395185869.correct : P2521758581395185869.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374004, Nat.add_sub_cancel, A374004.P2521758581395185869.a, A374004.P1867741992155241888.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374004

/-! ## A374004.P17310505779286697129

`(1+(n+4)²-(n-3)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374004.P17310505779286697129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 4) ^ 2 : ℤ) - ((n : ℤ) - 3) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374004.P17310505779286697129

namespace A374004

/-- `(1+(n+4)²-(n-3)*(-1)^(n+1))/2` -/
def P17310505779286697129.Spec : Prop :=
  ∀ n, P17310505779286697129.a n = (A374004 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17310505779286697129.correct : P17310505779286697129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374004, Nat.add_sub_cancel, A374004.P17310505779286697129.a, A374004.P1867741992155241888.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374004, Nat.add_sub_cancel, A374004.P17310505779286697129.a, A374004.P1867741992155241888.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374004

/-! ## A374004.P1867741992155241888

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=7, a(1)=14, a(2)=18, a(3)=25, a(4)=33`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374004

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P1867741992155241888.Spec : Prop :=
  ∀ n, P1867741992155241888.a n = A374004 (n + 1)

theorem P1867741992155241888.correct : P1867741992155241888.Spec := by
  intro n
  simp only [A374004, Nat.add_sub_cancel]

end A374004

/-! ## A374004.P2512199576390298395

`A373663(n+2)+(-1)^(n+1)`
-/

namespace A374004.P2512199576390298395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373663 (n + 2) + (-1) ^ (n + 1)

end

end A374004.P2512199576390298395

namespace A374004

/-- `A373663(n+2)+(-1)^(n+1)` -/
def P2512199576390298395.Spec : Prop :=
  ∀ n, P2512199576390298395.a n = A374004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2512199576390298395.correct : P2512199576390298395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374004] [A374004.P2512199576390298395.a, A374004.P1867741992155241888.a] [A373663, A373663.P7785247275653184876.a]

end A374004

/-! ## A374004.P14586068753574200855

`A373662(n+2)+A373663(n+2)-A373663(n+1)`
-/

namespace A374004.P14586068753574200855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 2) + (A373663 (n + 2) - A373663 (n + 1))

end

end A374004.P14586068753574200855

namespace A374004

/-- `A373662(n+2)+A373663(n+2)-A373663(n+1)` -/
def P14586068753574200855.Spec : Prop :=
  ∀ n, P14586068753574200855.a n = A374004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14586068753574200855.correct : P14586068753574200855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374004] [A374004.P14586068753574200855.a, A374004.P1867741992155241888.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a]

end A374004

/-! ## A374004.P18152055080982190424

`A374007(n+1)+A373663(n+2)-A374005(n+2)`
-/

namespace A374004.P18152055080982190424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 1) + (A373663 (n + 2) - A374005 (n + 2))

end

end A374004.P18152055080982190424

namespace A374004

/-- `A374007(n+1)+A373663(n+2)-A374005(n+2)` -/
def P18152055080982190424.Spec : Prop :=
  ∀ n, P18152055080982190424.a n = A374004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18152055080982190424.correct : P18152055080982190424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374004] [A374004.P18152055080982190424.a, A374004.P1867741992155241888.a] [A373663, A373663.P7785247275653184876.a, A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a]

end A374004

/-! ## A374004.P11173623061126199919

`A374007(n+2)+A373663(n+2)-A374008(n+1)`
-/

namespace A374004.P11173623061126199919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 2) + A373663 (n + 2) - A374008 (n + 1)

end

end A374004.P11173623061126199919

namespace A374004

/-- `A374007(n+2)+A373663(n+2)-A374008(n+1)` -/
def P11173623061126199919.Spec : Prop :=
  ∀ n, P11173623061126199919.a n = A374004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11173623061126199919.correct : P11173623061126199919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374004] [A374004.P11173623061126199919.a, A374004.P1867741992155241888.a] [A373663, A373663.P7785247275653184876.a, A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A374004

/-! ## A374004.P3249965343314184533

`A374011(n+1)+A373663(n+2)-A374010(n+2)`
-/

namespace A374004.P3249965343314184533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374011 (n + 1) + (A373663 (n + 2) - A374010 (n + 2))

end

end A374004.P3249965343314184533

namespace A374004

/-- `A374011(n+1)+A373663(n+2)-A374010(n+2)` -/
def P3249965343314184533.Spec : Prop :=
  ∀ n, P3249965343314184533.a n = A374004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3249965343314184533.correct : P3249965343314184533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374004] [A374004.P3249965343314184533.a, A374004.P1867741992155241888.a] [A373663, A373663.P7785247275653184876.a, A374010, A374010.P9945939520415928802.a, A374011, A374011.P11794561770369271717.a]

end A374004

/-! ## A374004.P10244759785528507214

`A296063(n+1)+A000384(A008619(n+3))`
-/

namespace A374004.P10244759785528507214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296063 (n + 1) + A000384 (A008619 (n + 3)).toNat

end

end A374004.P10244759785528507214

namespace A374004

/-- `A296063(n+1)+A000384(A008619(n+3))` -/
def P10244759785528507214.Spec : Prop :=
  ∀ n, P10244759785528507214.a n = A374004 (n + 1)

end A374004

/-! ## A374004.P3971155206368044916

`A316668(A000217(n+3)+n)`
-/

namespace A374004.P3971155206368044916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316668 (A000217 (n + 3) + (n : ℤ)).toNat

end

end A374004.P3971155206368044916

namespace A374004

/-- `A316668(A000217(n+3)+n)` -/
def P3971155206368044916.Spec : Prop :=
  ∀ n, P3971155206368044916.a n = A374004 (n + 1)

end A374004

/-! ## A374004.P8375805976124585027

`eq[7, A122506(n+1)]`
-/

namespace A374004.P8375805976124585027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122506 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374004.P8375805976124585027

namespace A374004

/-- `eq[7, A122506(n+1)]` -/
def P8375805976124585027.Spec : Prop :=
  ∀ n, (P8375805976124585027.a n : ℤ) = A374004 (n + 1)

end A374004

/-! ## A374004.P13004013765184702546

`A056011(A167614(n+2)+1)`
-/

namespace A374004.P13004013765184702546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056011 (A167614 (n + 2) + 1).toNat

end

end A374004.P13004013765184702546

namespace A374004

/-- `A056011(A167614(n+2)+1)` -/
def P13004013765184702546.Spec : Prop :=
  ∀ n, P13004013765184702546.a n = A374004 (n + 1)

end A374004

/-!
# A374005: a(n) = (1 + (n+4)^2 + (n-5)*(-1)^n)/2.

The programs for A374005, the canonical program `A374005.P11276605071297492801` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374005 has offset 1).

The definition of A374005 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+5)²+(n-4)*(-1)^(n+1))/2` (program `A374005.P14919851419465453464`, by `A374005.P14919851419465453464.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374005.P13676311317982648339

`ogf((15+2x-21x^2+2x^3+6x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374005.P13676311317982648339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, 2, -21, 2, 6] [1, -1, -2, 2, 1, -1] n

end

end A374005.P13676311317982648339

namespace A374005

/-- `ogf((15+2x-21x^2+2x^3+6x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P13676311317982648339.Spec : Prop :=
  ∀ n, P13676311317982648339.a n = A374005 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13676311317982648339.correct : P13676311317982648339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374005, Nat.add_sub_cancel, A374005.P13676311317982648339.a, A374005.P11276605071297492801.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374005

/-! ## A374005.P14919851419465453464

`(1+(n+5)²+(n-4)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374005.P14919851419465453464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 5) ^ 2 : ℤ) + ((n : ℤ) - 4) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374005.P14919851419465453464

namespace A374005

/-- `(1+(n+5)²+(n-4)*(-1)^(n+1))/2` -/
def P14919851419465453464.Spec : Prop :=
  ∀ n, P14919851419465453464.a n = (A374005 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14919851419465453464.correct : P14919851419465453464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374005, Nat.add_sub_cancel, A374005.P14919851419465453464.a, A374005.P11276605071297492801.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374005, Nat.add_sub_cancel, A374005.P14919851419465453464.a, A374005.P11276605071297492801.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374005

/-! ## A374005.P11276605071297492801

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=15, a(1)=17, a(2)=26, a(3)=32, a(4)=41`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374005

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P11276605071297492801.Spec : Prop :=
  ∀ n, P11276605071297492801.a n = A374005 (n + 1)

theorem P11276605071297492801.correct : P11276605071297492801.Spec := by
  intro n
  simp only [A374005, Nat.add_sub_cancel]

end A374005

/-! ## A374005.P12054072678384893275

`A374004(n+2)-(-1)^(n+1)`
-/

namespace A374005.P12054072678384893275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 2) - (-1) ^ (n + 1)

end

end A374005.P12054072678384893275

namespace A374005

/-- `A374004(n+2)-(-1)^(n+1)` -/
def P12054072678384893275.Spec : Prop :=
  ∀ n, P12054072678384893275.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12054072678384893275.correct : P12054072678384893275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P12054072678384893275.a, A374005.P11276605071297492801.a] [A374004, A374004.P1867741992155241888.a]

end A374005

/-! ## A374005.P10920878118885728139

`A374007(n+2)-2*(n+6)`
-/

namespace A374005.P10920878118885728139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 2) - (2 * (n + 6) : ℤ)

end

end A374005.P10920878118885728139

namespace A374005

/-- `A374007(n+2)-2*(n+6)` -/
def P10920878118885728139.Spec : Prop :=
  ∀ n, P10920878118885728139.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10920878118885728139.correct : P10920878118885728139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P10920878118885728139.a, A374005.P11276605071297492801.a] [A374007, A374007.P15289971276499875431.a]

end A374005

/-! ## A374005.P6712210127134955941

`Δ[A000034(n)+∑[A374004(n+1)]]`
-/

namespace A374005.P6712210127134955941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A374005.P6712210127134955941

namespace A374005

/-- `Δ[A000034(n)+∑[A374004(n+1)]]` -/
def P6712210127134955941.Spec : Prop :=
  ∀ n, P6712210127134955941.a n = A374005 (n + 1)

end A374005

/-! ## A374005.P10453748886514247883

`A373663(n+1)+A374004(n+2)-A373662(n+2)`
-/

namespace A374005.P10453748886514247883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373663 (n + 1) + (A374004 (n + 2) - A373662 (n + 2))

end

end A374005.P10453748886514247883

namespace A374005

/-- `A373663(n+1)+A374004(n+2)-A373662(n+2)` -/
def P10453748886514247883.Spec : Prop :=
  ∀ n, P10453748886514247883.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10453748886514247883.correct : P10453748886514247883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P10453748886514247883.a, A374005.P11276605071297492801.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a, A374004, A374004.P1867741992155241888.a]

end A374005

/-! ## A374005.P6384411444596317593

`A373663(n+2)+A374004(n+2)-A374004(n+1)`
-/

namespace A374005.P6384411444596317593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373663 (n + 2) + (A374004 (n + 2) - A374004 (n + 1))

end

end A374005.P6384411444596317593

namespace A374005

/-- `A373663(n+2)+A374004(n+2)-A374004(n+1)` -/
def P6384411444596317593.Spec : Prop :=
  ∀ n, P6384411444596317593.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6384411444596317593.correct : P6384411444596317593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P6384411444596317593.a, A374005.P11276605071297492801.a] [A373663, A373663.P7785247275653184876.a, A374004, A374004.P1867741992155241888.a]

end A374005

/-! ## A374005.P5729277232344766707

`A374008(n+1)+A374004(n+2)-A374007(n+2)`
-/

namespace A374005.P5729277232344766707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 1) + (A374004 (n + 2) - A374007 (n + 2))

end

end A374005.P5729277232344766707

namespace A374005

/-- `A374008(n+1)+A374004(n+2)-A374007(n+2)` -/
def P5729277232344766707.Spec : Prop :=
  ∀ n, P5729277232344766707.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5729277232344766707.correct : P5729277232344766707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P5729277232344766707.a, A374005.P11276605071297492801.a] [A374004, A374004.P1867741992155241888.a, A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A374005

/-! ## A374005.P18028182155336798174

`A374010(n+2)+A374004(n+2)-A374011(n+1)`
-/

namespace A374005.P18028182155336798174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374010 (n + 2) + A374004 (n + 2) - A374011 (n + 1)

end

end A374005.P18028182155336798174

namespace A374005

/-- `A374010(n+2)+A374004(n+2)-A374011(n+1)` -/
def P18028182155336798174.Spec : Prop :=
  ∀ n, P18028182155336798174.a n = A374005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18028182155336798174.correct : P18028182155336798174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374005] [A374005.P18028182155336798174.a, A374005.P11276605071297492801.a] [A374004, A374004.P1867741992155241888.a, A374010, A374010.P9945939520415928802.a, A374011, A374011.P11794561770369271717.a]

end A374005

/-! ## A374005.P10074518651127497475

`∪[A374007(2*n+1)+1, A167499(2*n+3)]`
-/

namespace A374005.P10074518651127497475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (2 * n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 (2 * n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374005.P10074518651127497475

namespace A374005

/-- `∪[A374007(2*n+1)+1, A167499(2*n+3)]` -/
def P10074518651127497475.Spec : Prop :=
  ∀ n, (P10074518651127497475.a n : ℤ) = A374005 (n + 1)

end A374005

/-! ## A374005.P6862751021659519703

`A056011(5+A000217(n+4))`
-/

namespace A374005.P6862751021659519703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056011 (5 + A000217 (n + 4)).toNat

end

end A374005.P6862751021659519703

namespace A374005

/-- `A056011(5+A000217(n+4))` -/
def P6862751021659519703.Spec : Prop :=
  ∀ n, P6862751021659519703.a n = A374005 (n + 1)

end A374005

/-!
# A374007: a(n) = (1 + (n+5)^2 - (n-6)*(-1)^n)/2.

The programs for A374007, the canonical program `A374007.P15289971276499875431` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374007 has offset 1).

The definition of A374007 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+6)²-(n-5)*(-1)^(n+1))/2` (program `A374007.P8252191783359222274`, by `A374007.P8252191783359222274.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374007.P9546203247803104367

`ogf((16+11x-28x^2-11x^3+16x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374007.P9546203247803104367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 11, -28, -11, 16] [1, -1, -2, 2, 1, -1] n

end

end A374007.P9546203247803104367

namespace A374007

/-- `ogf((16+11x-28x^2-11x^3+16x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P9546203247803104367.Spec : Prop :=
  ∀ n, P9546203247803104367.a n = A374007 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9546203247803104367.correct : P9546203247803104367.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374007, Nat.add_sub_cancel, A374007.P9546203247803104367.a, A374007.P15289971276499875431.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374007

/-! ## A374007.P8252191783359222274

`(1+(n+6)²-(n-5)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374007.P8252191783359222274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 6) ^ 2 : ℤ) - ((n : ℤ) - 5) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374007.P8252191783359222274

namespace A374007

/-- `(1+(n+6)²-(n-5)*(-1)^(n+1))/2` -/
def P8252191783359222274.Spec : Prop :=
  ∀ n, P8252191783359222274.a n = (A374007 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8252191783359222274.correct : P8252191783359222274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374007, Nat.add_sub_cancel, A374007.P8252191783359222274.a, A374007.P15289971276499875431.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374007, Nat.add_sub_cancel, A374007.P8252191783359222274.a, A374007.P15289971276499875431.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374007

/-! ## A374007.P15289971276499875431

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=16, a(1)=27, a(2)=31, a(3)=42, a(4)=50`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374007

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P15289971276499875431.Spec : Prop :=
  ∀ n, P15289971276499875431.a n = A374007 (n + 1)

theorem P15289971276499875431.correct : P15289971276499875431.Spec := by
  intro n
  simp only [A374007, Nat.add_sub_cancel]

end A374007

/-! ## A374007.P15044902570758930651

`A374005(n+2)+(-1)^(n+1)`
-/

namespace A374007.P15044902570758930651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2) + (-1) ^ (n + 1)

end

end A374007.P15044902570758930651

namespace A374007

/-- `A374005(n+2)+(-1)^(n+1)` -/
def P15044902570758930651.Spec : Prop :=
  ∀ n, P15044902570758930651.a n = A374007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15044902570758930651.correct : P15044902570758930651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374007] [A374007.P15044902570758930651.a, A374007.P15289971276499875431.a] [A374005, A374005.P11276605071297492801.a]

end A374007

/-! ## A374007.P749367629269594857

`A373662(n+2)+A374005(n+2)-A373663(n+1)`
-/

namespace A374007.P749367629269594857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 2) + (A374005 (n + 2) - A373663 (n + 1))

end

end A374007.P749367629269594857

namespace A374007

/-- `A373662(n+2)+A374005(n+2)-A373663(n+1)` -/
def P749367629269594857.Spec : Prop :=
  ∀ n, P749367629269594857.a n = A374007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P749367629269594857.correct : P749367629269594857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374007] [A374007.P749367629269594857.a, A374007.P15289971276499875431.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a, A374005, A374005.P11276605071297492801.a]

end A374007

/-! ## A374007.P9345636992483395169

`A374004(n+2)+A374005(n+2)-A374005(n+1)`
-/

namespace A374007.P9345636992483395169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 2) + (A374005 (n + 2) - A374005 (n + 1))

end

end A374007.P9345636992483395169

namespace A374007

/-- `A374004(n+2)+A374005(n+2)-A374005(n+1)` -/
def P9345636992483395169.Spec : Prop :=
  ∀ n, P9345636992483395169.a n = A374007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9345636992483395169.correct : P9345636992483395169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374007] [A374007.P9345636992483395169.a, A374007.P15289971276499875431.a] [A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a]

end A374007

/-! ## A374007.P1969516212720509346

`A374011(n+1)+A374005(n+2)-A374010(n+2)`
-/

namespace A374007.P1969516212720509346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374011 (n + 1) + (A374005 (n + 2) - A374010 (n + 2))

end

end A374007.P1969516212720509346

namespace A374007

/-- `A374011(n+1)+A374005(n+2)-A374010(n+2)` -/
def P1969516212720509346.Spec : Prop :=
  ∀ n, P1969516212720509346.a n = A374007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1969516212720509346.correct : P1969516212720509346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374007] [A374007.P1969516212720509346.a, A374007.P15289971276499875431.a] [A374005, A374005.P11276605071297492801.a, A374010, A374010.P9945939520415928802.a, A374011, A374011.P11794561770369271717.a]

end A374007

/-! ## A374007.P5917259782224728087

`A316668(Δ[A026054(n+3)])`
-/

namespace A374007.P5917259782224728087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316668 (f1 (n + 1) - f1 n).toNat

end

end A374007.P5917259782224728087

namespace A374007

/-- `A316668(Δ[A026054(n+3)])` -/
def P5917259782224728087.Spec : Prop :=
  ∀ n, P5917259782224728087.a n = A374007 (n + 1)

end A374007

/-! ## A374007.P15635045257568376787

`eq[A122506(n+1), A168095(n)]`
-/

namespace A374007.P15635045257568376787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168095 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374007.P15635045257568376787

namespace A374007

/-- `eq[A122506(n+1), A168095(n)]` -/
def P15635045257568376787.Spec : Prop :=
  ∀ n, (P15635045257568376787.a n : ℤ) = A374007 (n + 1)

end A374007

/-!
# A374008: a(n) = (1 + (n+6)^2 + (n-7)*(-1)^n)/2.

The programs for A374008, the canonical program `A374008.P9814541538914996476` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374008 has offset 1).

The definition of A374008 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+7)²+(n-6)*(-1)^(n+1))/2` (program `A374008.P6212271033659110056`, by `A374008.P6212271033659110056.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374008.P2868358597075117597

`ogf((28+2x-43x^2+2x^3+15x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374008.P2868358597075117597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [28, 2, -43, 2, 15] [1, -1, -2, 2, 1, -1] n

end

end A374008.P2868358597075117597

namespace A374008

/-- `ogf((28+2x-43x^2+2x^3+15x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P2868358597075117597.Spec : Prop :=
  ∀ n, P2868358597075117597.a n = A374008 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2868358597075117597.correct : P2868358597075117597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374008, Nat.add_sub_cancel, A374008.P2868358597075117597.a, A374008.P9814541538914996476.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374008

/-! ## A374008.P6212271033659110056

`(1+(n+7)²+(n-6)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374008.P6212271033659110056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 7) ^ 2 : ℤ) + ((n : ℤ) - 6) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374008.P6212271033659110056

namespace A374008

/-- `(1+(n+7)²+(n-6)*(-1)^(n+1))/2` -/
def P6212271033659110056.Spec : Prop :=
  ∀ n, P6212271033659110056.a n = (A374008 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6212271033659110056.correct : P6212271033659110056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374008, Nat.add_sub_cancel, A374008.P6212271033659110056.a, A374008.P9814541538914996476.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374008, Nat.add_sub_cancel, A374008.P6212271033659110056.a, A374008.P9814541538914996476.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374008

/-! ## A374008.P9814541538914996476

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=28, a(1)=30, a(2)=43, a(3)=49, a(4)=62`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374008

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P9814541538914996476.Spec : Prop :=
  ∀ n, P9814541538914996476.a n = A374008 (n + 1)

theorem P9814541538914996476.correct : P9814541538914996476.Spec := by
  intro n
  simp only [A374008, Nat.add_sub_cancel]

end A374008

/-! ## A374008.P702529205728444296

`A374007(n+2)-(-1)^(n+1)`
-/

namespace A374008.P702529205728444296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 2) - (-1) ^ (n + 1)

end

end A374008.P702529205728444296

namespace A374008

/-- `A374007(n+2)-(-1)^(n+1)` -/
def P702529205728444296.Spec : Prop :=
  ∀ n, P702529205728444296.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P702529205728444296.correct : P702529205728444296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P702529205728444296.a, A374008.P9814541538914996476.a] [A374007, A374007.P15289971276499875431.a]

end A374008

/-! ## A374008.P16180193741745512120

`A374005(n+2)+Δ[A374007(n+1)]`
-/

namespace A374008.P16180193741745512120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2) + (f1 (n + 1) - f1 n)

end

end A374008.P16180193741745512120

namespace A374008

/-- `A374005(n+2)+Δ[A374007(n+1)]` -/
def P16180193741745512120.Spec : Prop :=
  ∀ n, P16180193741745512120.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16180193741745512120.correct : P16180193741745512120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P16180193741745512120.f1, A374008.P16180193741745512120.a, A374008.P9814541538914996476.a] [A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a]

end A374008

/-! ## A374008.P17086048926004587725

`A373663(n+1)+A374007(n+2)-A373662(n+2)`
-/

namespace A374008.P17086048926004587725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373663 (n + 1) + (A374007 (n + 2) - A373662 (n + 2))

end

end A374008.P17086048926004587725

namespace A374008

/-- `A373663(n+1)+A374007(n+2)-A373662(n+2)` -/
def P17086048926004587725.Spec : Prop :=
  ∀ n, P17086048926004587725.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17086048926004587725.correct : P17086048926004587725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P17086048926004587725.a, A374008.P9814541538914996476.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a, A374007, A374007.P15289971276499875431.a]

end A374008

/-! ## A374008.P3585510694040614254

`A374005(n+1)+A374007(n+2)-A374004(n+2)`
-/

namespace A374008.P3585510694040614254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 1) + (A374007 (n + 2) - A374004 (n + 2))

end

end A374008.P3585510694040614254

namespace A374008

/-- `A374005(n+1)+A374007(n+2)-A374004(n+2)` -/
def P3585510694040614254.Spec : Prop :=
  ∀ n, P3585510694040614254.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3585510694040614254.correct : P3585510694040614254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P3585510694040614254.a, A374008.P9814541538914996476.a] [A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a]

end A374008

/-! ## A374008.P9796749534584582611

`A374005(n+2)+A374007(n+2)-A374007(n+1)`
-/

namespace A374008.P9796749534584582611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2) + (A374007 (n + 2) - A374007 (n + 1))

end

end A374008.P9796749534584582611

namespace A374008

/-- `A374005(n+2)+A374007(n+2)-A374007(n+1)` -/
def P9796749534584582611.Spec : Prop :=
  ∀ n, P9796749534584582611.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9796749534584582611.correct : P9796749534584582611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P9796749534584582611.a, A374008.P9814541538914996476.a] [A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a]

end A374008

/-! ## A374008.P1148805628697216025

`A374010(n+2)+A374007(n+2)-A374011(n+1)`
-/

namespace A374008.P1148805628697216025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374010 (n + 2) + A374007 (n + 2) - A374011 (n + 1)

end

end A374008.P1148805628697216025

namespace A374008

/-- `A374010(n+2)+A374007(n+2)-A374011(n+1)` -/
def P1148805628697216025.Spec : Prop :=
  ∀ n, P1148805628697216025.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1148805628697216025.correct : P1148805628697216025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P1148805628697216025.a, A374008.P9814541538914996476.a] [A374007, A374007.P15289971276499875431.a, A374010, A374010.P9945939520415928802.a, A374011, A374011.P11794561770369271717.a]

end A374008

/-! ## A374008.P4279519467257833625

`A374005(n+3)+2*A033999(n)`
-/

namespace A374008.P4279519467257833625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 3) + 2 * A033999 n

end

end A374008.P4279519467257833625

namespace A374008

/-- `A374005(n+3)+2*A033999(n)` -/
def P4279519467257833625.Spec : Prop :=
  ∀ n, P4279519467257833625.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4279519467257833625.correct : P4279519467257833625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P4279519467257833625.a, A374008.P9814541538914996476.a] [A033999, A033999.P17703899380244199787.a, A374005, A374005.P11276605071297492801.a]

end A374008

/-! ## A374008.P5551595886720279013

`Δ[∑[A374005(n+2)]-A033999(n)]`
-/

namespace A374008.P5551595886720279013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A374008.P5551595886720279013

namespace A374008

/-- `Δ[∑[A374005(n+2)]-A033999(n)]` -/
def P5551595886720279013.Spec : Prop :=
  ∀ n, P5551595886720279013.a n = A374008 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5551595886720279013.correct : P5551595886720279013.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374008] [A374008.P5551595886720279013.f2, A374008.P5551595886720279013.f1, A374008.P5551595886720279013.a, A374008.P9814541538914996476.a] [A033999, A033999.P17703899380244199787.a, A374005, A374005.P11276605071297492801.a]

end A374008

/-! ## A374008.P2341351593236903422

`A374004(n+4)+3*A033999(n)`
-/

namespace A374008.P2341351593236903422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 4) + 3 * A033999 n

end

end A374008.P2341351593236903422

namespace A374008

/-- `A374004(n+4)+3*A033999(n)` -/
def P2341351593236903422.Spec : Prop :=
  ∀ n, P2341351593236903422.a n = A374008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2341351593236903422.correct : P2341351593236903422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374008] [A374008.P2341351593236903422.a, A374008.P9814541538914996476.a] [A033999, A033999.P17703899380244199787.a, A374004, A374004.P1867741992155241888.a]

end A374008

/-! ## A374008.P13047466776297528450

`A056023(A167614(n+5)+n-2)`
-/

namespace A374008.P13047466776297528450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A167614 (n + 5) + ((n : ℤ) - 2)).toNat

end

end A374008.P13047466776297528450

namespace A374008

/-- `A056023(A167614(n+5)+n-2)` -/
def P13047466776297528450.Spec : Prop :=
  ∀ n, P13047466776297528450.a n = A374008 (n + 1)

end A374008

/-!
# A374009: a(n) = (1 + (n+7)^2 - (n-8)*(-1)^n)/2.

The programs for A374009, the canonical program `A374009.P9798477517314390234` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374009 has offset 1).

The definition of A374009 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+8)²-(n-7)*(-1)^(n+1))/2` (program `A374009.P7621634314390158717`, by `A374009.P7621634314390158717.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374009.P11522180133745648908

`ogf((29+15x-54x^2-15x^3+29x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374009.P11522180133745648908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [29, 15, -54, -15, 29] [1, -1, -2, 2, 1, -1] n

end

end A374009.P11522180133745648908

namespace A374009

/-- `ogf((29+15x-54x^2-15x^3+29x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P11522180133745648908.Spec : Prop :=
  ∀ n, P11522180133745648908.a n = A374009 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11522180133745648908.correct : P11522180133745648908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374009, Nat.add_sub_cancel, A374009.P11522180133745648908.a, A374009.P9798477517314390234.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374009

/-! ## A374009.P7621634314390158717

`(1+(n+8)²-(n-7)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374009.P7621634314390158717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 8) ^ 2 : ℤ) - ((n : ℤ) - 7) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374009.P7621634314390158717

namespace A374009

/-- `(1+(n+8)²-(n-7)*(-1)^(n+1))/2` -/
def P7621634314390158717.Spec : Prop :=
  ∀ n, P7621634314390158717.a n = (A374009 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7621634314390158717.correct : P7621634314390158717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374009, Nat.add_sub_cancel, A374009.P7621634314390158717.a, A374009.P9798477517314390234.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374009, Nat.add_sub_cancel, A374009.P7621634314390158717.a, A374009.P9798477517314390234.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374009

/-! ## A374009.P9798477517314390234

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=29, a(1)=44, a(2)=48, a(3)=63, a(4)=71`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374009

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P9798477517314390234.Spec : Prop :=
  ∀ n, P9798477517314390234.a n = A374009 (n + 1)

theorem P9798477517314390234.correct : P9798477517314390234.Spec := by
  intro n
  simp only [A374009, Nat.add_sub_cancel]

end A374009

/-! ## A374009.P3768445351819310303

`A374008(n+2)+(-1)^(n+1)`
-/

namespace A374009.P3768445351819310303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 2) + (-1) ^ (n + 1)

end

end A374009.P3768445351819310303

namespace A374009

/-- `A374008(n+2)+(-1)^(n+1)` -/
def P3768445351819310303.Spec : Prop :=
  ∀ n, P3768445351819310303.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3768445351819310303.correct : P3768445351819310303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P3768445351819310303.a, A374009.P9798477517314390234.a] [A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P171521438673364999

`Δ[∑[A374008(n+1)]-A000034(n)]`
-/

namespace A374009.P171521438673364999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A374009.P171521438673364999

namespace A374009

/-- `Δ[∑[A374008(n+1)]-A000034(n)]` -/
def P171521438673364999.Spec : Prop :=
  ∀ n, P171521438673364999.a n = A374009 (n + 1)

end A374009

/-! ## A374009.P11109808447762877096

`A374007(n+2)+Δ[A374008(n+1)]`
-/

namespace A374009.P11109808447762877096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 2) + (f1 (n + 1) - f1 n)

end

end A374009.P11109808447762877096

namespace A374009

/-- `A374007(n+2)+Δ[A374008(n+1)]` -/
def P11109808447762877096.Spec : Prop :=
  ∀ n, P11109808447762877096.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11109808447762877096.correct : P11109808447762877096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P11109808447762877096.f1, A374009.P11109808447762877096.a, A374009.P9798477517314390234.a] [A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P11342557600124969537

`A373662(n+2)+A374008(n+2)-A373663(n+1)`
-/

namespace A374009.P11342557600124969537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 2) + (A374008 (n + 2) - A373663 (n + 1))

end

end A374009.P11342557600124969537

namespace A374009

/-- `A373662(n+2)+A374008(n+2)-A373663(n+1)` -/
def P11342557600124969537.Spec : Prop :=
  ∀ n, P11342557600124969537.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11342557600124969537.correct : P11342557600124969537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P11342557600124969537.a, A374009.P9798477517314390234.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a, A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P16292566124516965358

`A374004(n+2)+A374008(n+2)-A374005(n+1)`
-/

namespace A374009.P16292566124516965358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 2) + (A374008 (n + 2) - A374005 (n + 1))

end

end A374009.P16292566124516965358

namespace A374009

/-- `A374004(n+2)+A374008(n+2)-A374005(n+1)` -/
def P16292566124516965358.Spec : Prop :=
  ∀ n, P16292566124516965358.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16292566124516965358.correct : P16292566124516965358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P16292566124516965358.a, A374009.P9798477517314390234.a] [A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a, A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P4256315697686456348

`A374007(n+1)+A374008(n+2)-A374005(n+2)`
-/

namespace A374009.P4256315697686456348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 1) + (A374008 (n + 2) - A374005 (n + 2))

end

end A374009.P4256315697686456348

namespace A374009

/-- `A374007(n+1)+A374008(n+2)-A374005(n+2)` -/
def P4256315697686456348.Spec : Prop :=
  ∀ n, P4256315697686456348.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4256315697686456348.correct : P4256315697686456348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P4256315697686456348.a, A374009.P9798477517314390234.a] [A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P17749904629806088425

`A374007(n+2)+A374008(n+2)-A374008(n+1)`
-/

namespace A374009.P17749904629806088425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 2) + (A374008 (n + 2) - A374008 (n + 1))

end

end A374009.P17749904629806088425

namespace A374009

/-- `A374007(n+2)+A374008(n+2)-A374008(n+1)` -/
def P17749904629806088425.Spec : Prop :=
  ∀ n, P17749904629806088425.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17749904629806088425.correct : P17749904629806088425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P17749904629806088425.a, A374009.P9798477517314390234.a] [A374007, A374007.P15289971276499875431.a, A374008, A374008.P9814541538914996476.a]

end A374009

/-! ## A374009.P14141590635403100249

`A374007(n+3)-2*A033999(n)`
-/

namespace A374009.P14141590635403100249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 3) - 2 * A033999 n

end

end A374009.P14141590635403100249

namespace A374009

/-- `A374007(n+3)-2*A033999(n)` -/
def P14141590635403100249.Spec : Prop :=
  ∀ n, P14141590635403100249.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14141590635403100249.correct : P14141590635403100249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P14141590635403100249.a, A374009.P9798477517314390234.a] [A033999, A033999.P17703899380244199787.a, A374007, A374007.P15289971276499875431.a]

end A374009

/-! ## A374009.P1443444439477994583

`A374005(n+4)-3*A033999(n)`
-/

namespace A374009.P1443444439477994583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 4) - 3 * A033999 n

end

end A374009.P1443444439477994583

namespace A374009

/-- `A374005(n+4)-3*A033999(n)` -/
def P1443444439477994583.Spec : Prop :=
  ∀ n, P1443444439477994583.a n = A374009 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1443444439477994583.correct : P1443444439477994583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374009] [A374009.P1443444439477994583.a, A374009.P9798477517314390234.a] [A033999, A033999.P17703899380244199787.a, A374005, A374005.P11276605071297492801.a]

end A374009

/-! ## A374009.P6041857613774382684

`eq[A122506(n+1), A168099(n)]`
-/

namespace A374009.P6041857613774382684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168099 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374009.P6041857613774382684

namespace A374009

/-- `eq[A122506(n+1), A168099(n)]` -/
def P6041857613774382684.Spec : Prop :=
  ∀ n, (P6041857613774382684.a n : ℤ) = A374009 (n + 1)

end A374009

/-!
# A374010: a(n) = (1 + (n+8)^2 + (n-9)*(-1)^n)/2.

The programs for A374010, the canonical program `A374010.P9945939520415928802` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374010 has offset 1).

The definition of A374010 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+9)²+(n-8)*(-1)^(n+1))/2` (program `A374010.P17457165626545290548`, by `A374010.P17457165626545290548.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374010.P11923102849319293593

`ogf((45+2x-73x^2+2x^3+28x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374010.P11923102849319293593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [45, 2, -73, 2, 28] [1, -1, -2, 2, 1, -1] n

end

end A374010.P11923102849319293593

namespace A374010

/-- `ogf((45+2x-73x^2+2x^3+28x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P11923102849319293593.Spec : Prop :=
  ∀ n, P11923102849319293593.a n = A374010 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11923102849319293593.correct : P11923102849319293593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374010, Nat.add_sub_cancel, A374010.P11923102849319293593.a, A374010.P9945939520415928802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374010

/-! ## A374010.P17457165626545290548

`(1+(n+9)²+(n-8)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374010.P17457165626545290548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 9) ^ 2 : ℤ) + ((n : ℤ) - 8) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374010.P17457165626545290548

namespace A374010

/-- `(1+(n+9)²+(n-8)*(-1)^(n+1))/2` -/
def P17457165626545290548.Spec : Prop :=
  ∀ n, P17457165626545290548.a n = (A374010 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17457165626545290548.correct : P17457165626545290548.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374010, Nat.add_sub_cancel, A374010.P17457165626545290548.a, A374010.P9945939520415928802.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374010, Nat.add_sub_cancel, A374010.P17457165626545290548.a, A374010.P9945939520415928802.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374010

/-! ## A374010.P9945939520415928802

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=45, a(1)=47, a(2)=64, a(3)=70, a(4)=87`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374010

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P9945939520415928802.Spec : Prop :=
  ∀ n, P9945939520415928802.a n = A374010 (n + 1)

theorem P9945939520415928802.correct : P9945939520415928802.Spec := by
  intro n
  simp only [A374010, Nat.add_sub_cancel]

end A374010

/-! ## A374010.P1196507508589992059

`A374009(n+2)-(-1)^(n+1)`
-/

namespace A374010.P1196507508589992059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374009 (n + 2) - (-1) ^ (n + 1)

end

end A374010.P1196507508589992059

namespace A374010

/-- `A374009(n+2)-(-1)^(n+1)` -/
def P1196507508589992059.Spec : Prop :=
  ∀ n, P1196507508589992059.a n = A374010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1196507508589992059.correct : P1196507508589992059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374010] [A374010.P1196507508589992059.a, A374010.P9945939520415928802.a] [A374009, A374009.P9798477517314390234.a]

end A374010

/-! ## A374010.P18216240430056970457

`A374008(n+2)+Δ[A374009(n+1)]`
-/

namespace A374010.P18216240430056970457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 2) + (f1 (n + 1) - f1 n)

end

end A374010.P18216240430056970457

namespace A374010

/-- `A374008(n+2)+Δ[A374009(n+1)]` -/
def P18216240430056970457.Spec : Prop :=
  ∀ n, P18216240430056970457.a n = A374010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18216240430056970457.correct : P18216240430056970457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374010] [A374010.P18216240430056970457.f1, A374010.P18216240430056970457.a, A374010.P9945939520415928802.a] [A374008, A374008.P9814541538914996476.a, A374009, A374009.P9798477517314390234.a]

end A374010

/-! ## A374010.P16319242536120119890

`A374005(n+1)+A374009(n+2)-A374004(n+2)`
-/

namespace A374010.P16319242536120119890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 1) + (A374009 (n + 2) - A374004 (n + 2))

end

end A374010.P16319242536120119890

namespace A374010

/-- `A374005(n+1)+A374009(n+2)-A374004(n+2)` -/
def P16319242536120119890.Spec : Prop :=
  ∀ n, P16319242536120119890.a n = A374010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16319242536120119890.correct : P16319242536120119890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374010] [A374010.P16319242536120119890.a, A374010.P9945939520415928802.a] [A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a, A374009, A374009.P9798477517314390234.a]

end A374010

/-! ## A374010.P12471003893855896844

`A374005(n+2)+A374009(n+2)-A374007(n+1)`
-/

namespace A374010.P12471003893855896844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 2) + (A374009 (n + 2) - A374007 (n + 1))

end

end A374010.P12471003893855896844

namespace A374010

/-- `A374005(n+2)+A374009(n+2)-A374007(n+1)` -/
def P12471003893855896844.Spec : Prop :=
  ∀ n, P12471003893855896844.a n = A374010 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12471003893855896844.correct : P12471003893855896844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374010] [A374010.P12471003893855896844.a, A374010.P9945939520415928802.a] [A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a, A374009, A374009.P9798477517314390234.a]

end A374010

/-! ## A374010.P17672749984579013648

`A374007(n+4)+A174971(n)`
-/

namespace A374010.P17672749984579013648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 4) + A174971 n

end

end A374010.P17672749984579013648

namespace A374010

/-- `A374007(n+4)+A174971(n)` -/
def P17672749984579013648.Spec : Prop :=
  ∀ n, P17672749984579013648.a n = A374010 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17672749984579013648.correct : P17672749984579013648.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374010] [A374010.P17672749984579013648.a, A374010.P9945939520415928802.a] [A174971, A174971.P17313138148612007809.a, A374007, A374007.P15289971276499875431.a]

end A374010

/-! ## A374010.P6845973757696082794

`A374005(n+4)+Δ[A374008(n+2)]`
-/

namespace A374010.P6845973757696082794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374008 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374005 (n + 4) + (f1 (n + 1) - f1 n)

end

end A374010.P6845973757696082794

namespace A374010

/-- `A374005(n+4)+Δ[A374008(n+2)]` -/
def P6845973757696082794.Spec : Prop :=
  ∀ n, P6845973757696082794.a n = A374010 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6845973757696082794.correct : P6845973757696082794.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374010] [A374010.P6845973757696082794.f1, A374010.P6845973757696082794.a, A374010.P9945939520415928802.a] [A374005, A374005.P11276605071297492801.a, A374008, A374008.P9814541538914996476.a]

end A374010

/-! ## A374010.P3547248805978283422

`eq[9, A092543(n+1)]+1`
-/

namespace A374010.P3547248805978283422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092543 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A374010.P3547248805978283422

namespace A374010

/-- `eq[9, A092543(n+1)]+1` -/
def P3547248805978283422.Spec : Prop :=
  ∀ n, (P3547248805978283422.a n : ℤ) = A374010 (n + 1)

end A374010

/-!
# A374011: a(n) = (1 + (n+9)^2 - (n-10)*(-1)^n)/2.

The programs for A374011, the canonical program `A374011.P11794561770369271717` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374011 has offset 1).

The definition of A374011 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+10)²-(n-9)*(-1)^(n+1))/2` (program `A374011.P18432134928941454345`, by `A374011.P18432134928941454345.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374011.P13809528180366024272

`ogf((46+19x-88x^2-19x^3+46x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374011.P13809528180366024272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [46, 19, -88, -19, 46] [1, -1, -2, 2, 1, -1] n

end

end A374011.P13809528180366024272

namespace A374011

/-- `ogf((46+19x-88x^2-19x^3+46x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P13809528180366024272.Spec : Prop :=
  ∀ n, P13809528180366024272.a n = A374011 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13809528180366024272.correct : P13809528180366024272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374011, Nat.add_sub_cancel, A374011.P13809528180366024272.a, A374011.P11794561770369271717.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374011

/-! ## A374011.P18432134928941454345

`(1+(n+10)²-(n-9)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374011.P18432134928941454345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 10) ^ 2 : ℤ) - ((n : ℤ) - 9) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374011.P18432134928941454345

namespace A374011

/-- `(1+(n+10)²-(n-9)*(-1)^(n+1))/2` -/
def P18432134928941454345.Spec : Prop :=
  ∀ n, P18432134928941454345.a n = (A374011 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P18432134928941454345.correct : P18432134928941454345.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374011, Nat.add_sub_cancel, A374011.P18432134928941454345.a, A374011.P11794561770369271717.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374011, Nat.add_sub_cancel, A374011.P18432134928941454345.a, A374011.P11794561770369271717.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374011

/-! ## A374011.P11794561770369271717

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=46, a(1)=65, a(2)=69, a(3)=88, a(4)=96`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374011

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P11794561770369271717.Spec : Prop :=
  ∀ n, P11794561770369271717.a n = A374011 (n + 1)

theorem P11794561770369271717.correct : P11794561770369271717.Spec := by
  intro n
  simp only [A374011, Nat.add_sub_cancel]

end A374011

/-! ## A374011.P1574193937507530175

`A374010(n+2)+(-1)^(n+1)`
-/

namespace A374011.P1574193937507530175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374010 (n + 2) + (-1) ^ (n + 1)

end

end A374011.P1574193937507530175

namespace A374011

/-- `A374010(n+2)+(-1)^(n+1)` -/
def P1574193937507530175.Spec : Prop :=
  ∀ n, P1574193937507530175.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1574193937507530175.correct : P1574193937507530175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P1574193937507530175.a, A374011.P11794561770369271717.a] [A374010, A374010.P9945939520415928802.a]

end A374011

/-! ## A374011.P1583927344218528030

`A373662(n+2)+A374010(n+2)-A373663(n+1)`
-/

namespace A374011.P1583927344218528030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 2) + (A374010 (n + 2) - A373663 (n + 1))

end

end A374011.P1583927344218528030

namespace A374011

/-- `A373662(n+2)+A374010(n+2)-A373663(n+1)` -/
def P1583927344218528030.Spec : Prop :=
  ∀ n, P1583927344218528030.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1583927344218528030.correct : P1583927344218528030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P1583927344218528030.a, A374011.P11794561770369271717.a] [A373662, A373662.P2274753980416107293.a, A373663, A373663.P7785247275653184876.a, A374010, A374010.P9945939520415928802.a]

end A374011

/-! ## A374011.P11448559134660417067

`A374004(n+1)+A374010(n+2)-A373663(n+2)`
-/

namespace A374011.P11448559134660417067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 1) + (A374010 (n + 2) - A373663 (n + 2))

end

end A374011.P11448559134660417067

namespace A374011

/-- `A374004(n+1)+A374010(n+2)-A373663(n+2)` -/
def P11448559134660417067.Spec : Prop :=
  ∀ n, P11448559134660417067.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11448559134660417067.correct : P11448559134660417067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P11448559134660417067.a, A374011.P11794561770369271717.a] [A373663, A373663.P7785247275653184876.a, A374004, A374004.P1867741992155241888.a, A374010, A374010.P9945939520415928802.a]

end A374011

/-! ## A374011.P11040171470759671177

`A374004(n+2)+A374010(n+2)-A374005(n+1)`
-/

namespace A374011.P11040171470759671177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374004 (n + 2) + (A374010 (n + 2) - A374005 (n + 1))

end

end A374011.P11040171470759671177

namespace A374011

/-- `A374004(n+2)+A374010(n+2)-A374005(n+1)` -/
def P11040171470759671177.Spec : Prop :=
  ∀ n, P11040171470759671177.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11040171470759671177.correct : P11040171470759671177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P11040171470759671177.a, A374011.P11794561770369271717.a] [A374004, A374004.P1867741992155241888.a, A374005, A374005.P11276605071297492801.a, A374010, A374010.P9945939520415928802.a]

end A374011

/-! ## A374011.P153035393550889437

`A374007(n+1)+A374010(n+2)-A374005(n+2)`
-/

namespace A374011.P153035393550889437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 1) + (A374010 (n + 2) - A374005 (n + 2))

end

end A374011.P153035393550889437

namespace A374011

/-- `A374007(n+1)+A374010(n+2)-A374005(n+2)` -/
def P153035393550889437.Spec : Prop :=
  ∀ n, P153035393550889437.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P153035393550889437.correct : P153035393550889437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P153035393550889437.a, A374011.P11794561770369271717.a] [A374005, A374005.P11276605071297492801.a, A374007, A374007.P15289971276499875431.a, A374010, A374010.P9945939520415928802.a]

end A374011

/-! ## A374011.P17791761055203435158

`A374009(n+3)-2*A033999(n)`
-/

namespace A374011.P17791761055203435158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374009 (n + 3) - 2 * A033999 n

end

end A374011.P17791761055203435158

namespace A374011

/-- `A374009(n+3)-2*A033999(n)` -/
def P17791761055203435158.Spec : Prop :=
  ∀ n, P17791761055203435158.a n = A374011 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17791761055203435158.correct : P17791761055203435158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374011] [A374011.P17791761055203435158.a, A374011.P11794561770369271717.a] [A033999, A033999.P17703899380244199787.a, A374009, A374009.P9798477517314390234.a]

end A374011

/-! ## A374011.P4435118895628584292

`A374007(n+5)-4*A033999(n)`
-/

namespace A374011.P4435118895628584292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374007 (n + 5) - 4 * A033999 n

end

end A374011.P4435118895628584292

namespace A374011

/-- `A374007(n+5)-4*A033999(n)` -/
def P4435118895628584292.Spec : Prop :=
  ∀ n, P4435118895628584292.a n = A374011 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4435118895628584292.correct : P4435118895628584292.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374011] [A374011.P4435118895628584292.a, A374011.P11794561770369271717.a] [A033999, A033999.P17703899380244199787.a, A374007, A374007.P15289971276499875431.a]

end A374011

/-! ## A374011.P600582272114676436

`2*A374009(n+3)-A374007(n+5)`
-/

namespace A374011.P600582272114676436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A374009 (n + 3) - A374007 (n + 5)

end

end A374011.P600582272114676436

namespace A374011

/-- `2*A374009(n+3)-A374007(n+5)` -/
def P600582272114676436.Spec : Prop :=
  ∀ n, P600582272114676436.a n = A374011 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P600582272114676436.correct : P600582272114676436.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374011] [A374011.P600582272114676436.a, A374011.P11794561770369271717.a] [A374007, A374007.P15289971276499875431.a, A374009, A374009.P9798477517314390234.a]

end A374011

/-! ## A374011.P1616387233839053051

`A056011(eq[6, A264391(n)]+19)`
-/

namespace A374011.P1616387233839053051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056011 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 19)

end

end A374011.P1616387233839053051

namespace A374011

/-- `A056011(eq[6, A264391(n)]+19)` -/
def P1616387233839053051.Spec : Prop :=
  ∀ n, P1616387233839053051.a n = A374011 (n + 1)

end A374011

/-!
# A374012: Least number of 6th powers needed to represent n.

The programs for A374012, there is no canonical definition to state claims against.
-/

/-! ## A374012.P11611848993617499573

`gcd(C(n+1, 64)^n, n+1)`
-/

namespace A374012.P11611848993617499573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.choose (n + 1) 64 ^ n) (n + 1)

end

end A374012.P11611848993617499573

/-! ## A374012.P6185107905142693110

`2-((n+1)^C(n+1, 64)²-n)`
-/

namespace A374012.P6185107905142693110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (((n + 1) ^ Nat.choose (n + 1) 64 ^ 2 : ℤ) - (n : ℤ))

end

end A374012.P6185107905142693110

/-! ## A374012.P6135923761941383998

`C(n+1+(-C(n+1, 64)²)^n, n)`
-/

namespace A374012.P6135923761941383998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1 : ℤ) + (-(Nat.choose (n + 1) 64 ^ 2 : ℤ)) ^ n).toNat n

end

end A374012.P6135923761941383998

/-! ## A374012.P5444757744121108013

`1/(n+1)^C(n+1, 64)²*(n+1)`
-/

namespace A374012.P5444757744121108013
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / ((n + 1) ^ Nat.choose (n + 1) 64 ^ 2 : ℚ) * (n + 1 : ℚ)

end

end A374012.P5444757744121108013

/-! ## A374012.P6676882192434325727

`A381512(C(n+2, 64))*n+1`
-/

namespace A374012.P6676882192434325727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381512 (Nat.choose (n + 2) 64) * (n : ℤ) + 1

end

end A374012.P6676882192434325727

/-! ## A374012.P7270252984824218106

`gcd(1+n, A342633(A151934(n)))`
-/

namespace A374012.P7270252984824218106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A342633 (A151934 n).toNat)

end

end A374012.P7270252984824218106

/-! ## A374012.P14691038146060736296

`A010060(A151934(n)+1)*n+1`
-/

namespace A374012.P14691038146060736296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A151934 n + 1).toNat * (n : ℤ) + 1

end

end A374012.P14691038146060736296

/-! ## A374012.P17047954001603929374

`n%A000203(A220501(n+3))+1`
-/

namespace A374012.P17047954001603929374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A000203 (A220501 (n + 3)).toNat) + 1

end

end A374012.P17047954001603929374

/-! ## A374012.P1914405624733792606

`A000007(ceil(A151934(n)/2))*n+1`
-/

namespace A374012.P1914405624733792606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ⌈(A151934 n : ℚ) / 2⌉.toNat * (n : ℤ) + 1

end

end A374012.P1914405624733792606

/-! ## A374012.P17790381557170181438

`n+1-n*A287556(A151935(n)+1)`
-/

namespace A374012.P17790381557170181438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (n : ℤ) * A287556 (A151935 n + 1).toNat

end

end A374012.P17790381557170181438

/-!
# A374014: Expansion of (Sum_{k>=0} x^(k^4))^16.

The programs for A374014, there is no canonical definition to state claims against.
-/

/-! ## A374014.P3468399015222787068

`lcm(n+1, A010932(n))`
-/

namespace A374014.P3468399015222787068
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A010932 n)

end

end A374014.P3468399015222787068

/-! ## A374014.P18094383829347194147

`C(A172542(n)+16, n)`
-/

namespace A374014.P18094383829347194147
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A172542 n + 16).toNat n

end

end A374014.P18094383829347194147

/-! ## A374014.P15317878890988308386

`C(A104150(C(A305713(n+1), n))+16, n)`
-/

namespace A374014.P15317878890988308386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A104150 (Nat.choose (A305713 (n + 1)).toNat n) + 16).toNat n

end

end A374014.P15317878890988308386

/-!
# A374015: Residue modulo 5 of n! divided by the highest power of 10 which divides n!.

The programs for A374015, the canonical program `A374015.P15186651085114264246` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374015 has offset 0).

The definition of A374015 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374015.P15186651085114264246

`A008904(n)%5`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A374015

/-- `A008904(n)%5` -/
def P15186651085114264246.Spec : Prop :=
  ∀ n, P15186651085114264246.a n = A374015 n

theorem P15186651085114264246.correct : P15186651085114264246.Spec := by
  intro n
  simp only [A374015]

end A374015

/-! ## A374015.P7624690679712489611

`A356757(n)%5`
-/

namespace A374015.P7624690679712489611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356757 n) 5

end

end A374015.P7624690679712489611

namespace A374015

/-- `A356757(n)%5` -/
def P7624690679712489611.Spec : Prop :=
  ∀ n, P7624690679712489611.a n = A374015 n

end A374015

/-! ## A374015.P10069234434993069571

`A004154(n)%5`
-/

namespace A374015.P10069234434993069571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004154 n) 5

end

end A374015.P10069234434993069571

namespace A374015

/-- `A004154(n)%5` -/
def P10069234434993069571.Spec : Prop :=
  ∀ n, P10069234434993069571.a n = A374015 n

end A374015

/-! ## A374015.P16691712669524657443

`A374265(n)%5`
-/

namespace A374015.P16691712669524657443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374265 n) 5

end

end A374015.P16691712669524657443

namespace A374015

/-- `A374265(n)%5` -/
def P16691712669524657443.Spec : Prop :=
  ∀ n, P16691712669524657443.a n = A374015 n

end A374015

/-!
# A374016: a(n) = 1 if n is a fourth power, else 0.

The programs for A374016, the canonical program `A374016.P9927166468113053347` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374016 has offset 0).

The definition of A374016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374016.P7936709142568094174

`char[n^4]`
-/

namespace A374016.P7936709142568094174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A374016.P7936709142568094174

namespace A374016

/-- `char[n^4]` -/
def P7936709142568094174.Spec : Prop :=
  ∀ n, (P7936709142568094174.a n : ℤ) = A374016 n

end A374016

/-! ## A374016.P9927166468113053347

`∏{e}[n, val(#, 4)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374016

/-- `∏{e}[n, val(#, 4)]` -/
def P9927166468113053347.Spec : Prop :=
  ∀ n, (P9927166468113053347.a n : ℤ) = A374016 n

theorem P9927166468113053347.correct : P9927166468113053347.Spec := by
  intro n
  simp only [A374016]

end A374016

/-! ## A374016.P14818778517811255112

`and(1, char[n²²])`
-/

namespace A374016.P14818778517811255112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A374016.P14818778517811255112

namespace A374016

/-- `and(1, char[n²²])` -/
def P14818778517811255112.Spec : Prop :=
  ∀ n, (P14818778517811255112.a n : ℤ) = A374016 n

end A374016

/-! ## A374016.P13832823041933622421

`dr(Δ[ceil(sqrt(sqrt(n)))])`
-/

namespace A374016.P13832823041933622421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (n : ℝ))⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A374016.P13832823041933622421

namespace A374016

/-- `dr(Δ[ceil(sqrt(sqrt(n)))])` -/
def P13832823041933622421.Spec : Prop :=
  ∀ n, (P13832823041933622421.a n : ℤ) = A374016 n

end A374016

/-! ## A374016.P7123950863011292161

`ceil(sin(char[n²²]))`
-/

namespace A374016.P7123950863011292161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A374016.P7123950863011292161

namespace A374016

/-- `ceil(sin(char[n²²]))` -/
def P7123950863011292161.Spec : Prop :=
  ∀ n, P7123950863011292161.a n = A374016 n

end A374016

/-! ## A374016.P14002285943538791060

`floor(tan(char[n²²]))`
-/

namespace A374016.P14002285943538791060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A374016.P14002285943538791060

namespace A374016

/-- `floor(tan(char[n²²]))` -/
def P14002285943538791060.Spec : Prop :=
  ∀ n, P14002285943538791060.a n = A374016 n

end A374016

/-! ## A374016.P9973237051132896964

`round(sin(char[n²²]))`
-/

namespace A374016.P9973237051132896964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P9973237051132896964

namespace A374016

/-- `round(sin(char[n²²]))` -/
def P9973237051132896964.Spec : Prop :=
  ∀ n, P9973237051132896964.a n = A374016 n

end A374016

/-! ## A374016.P17443104182706109019

`floor(asin(char[n²²]))`
-/

namespace A374016.P17443104182706109019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arcsin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A374016.P17443104182706109019

namespace A374016

/-- `floor(asin(char[n²²]))` -/
def P17443104182706109019.Spec : Prop :=
  ∀ n, P17443104182706109019.a n = A374016 n

end A374016

/-! ## A374016.P14605336166890543820

`ceil(atan(char[n²²]))`
-/

namespace A374016.P14605336166890543820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A374016.P14605336166890543820

namespace A374016

/-- `ceil(atan(char[n²²]))` -/
def P14605336166890543820.Spec : Prop :=
  ∀ n, P14605336166890543820.a n = A374016 n

end A374016

/-! ## A374016.P9578753611582125315

`round(atan(char[n²²]))`
-/

namespace A374016.P9578753611582125315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P9578753611582125315

namespace A374016

/-- `round(atan(char[n²²]))` -/
def P9578753611582125315.Spec : Prop :=
  ∀ n, P9578753611582125315.a n = A374016 n

end A374016

/-! ## A374016.P14168302465991195185

`floor(sinh(char[n²²]))`
-/

namespace A374016.P14168302465991195185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A374016.P14168302465991195185

namespace A374016

/-- `floor(sinh(char[n²²]))` -/
def P14168302465991195185.Spec : Prop :=
  ∀ n, P14168302465991195185.a n = A374016 n

end A374016

/-! ## A374016.P5299176242384236576

`round(sinh(char[n²²]))`
-/

namespace A374016.P5299176242384236576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P5299176242384236576

namespace A374016

/-- `round(sinh(char[n²²]))` -/
def P5299176242384236576.Spec : Prop :=
  ∀ n, P5299176242384236576.a n = A374016 n

end A374016

/-! ## A374016.P777017548613331673

`ceil(tanh(char[n²²]))`
-/

namespace A374016.P777017548613331673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A374016.P777017548613331673

namespace A374016

/-- `ceil(tanh(char[n²²]))` -/
def P777017548613331673.Spec : Prop :=
  ∀ n, P777017548613331673.a n = A374016 n

end A374016

/-! ## A374016.P14856201902621540045

`round(tanh(char[n²²]))`
-/

namespace A374016.P14856201902621540045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P14856201902621540045

namespace A374016

/-- `round(tanh(char[n²²]))` -/
def P14856201902621540045.Spec : Prop :=
  ∀ n, P14856201902621540045.a n = A374016 n

end A374016

/-! ## A374016.P15867905926898081311

`acos(cos(char[n²²]))`
-/

namespace A374016.P15867905926898081311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P15867905926898081311

namespace A374016

/-- `acos(cos(char[n²²]))` -/
def P15867905926898081311.Spec : Prop :=
  ∀ n, P15867905926898081311.a n = (A374016 n : ℝ)

end A374016

/-! ## A374016.P15748229284688245689

`asin(sin(char[n²²]))`
-/

namespace A374016.P15748229284688245689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arcsin (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P15748229284688245689

namespace A374016

/-- `asin(sin(char[n²²]))` -/
def P15748229284688245689.Spec : Prop :=
  ∀ n, P15748229284688245689.a n = (A374016 n : ℝ)

end A374016

/-! ## A374016.P14039897868278116163

`atan(tan(char[n²²]))`
-/

namespace A374016.P14039897868278116163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A374016.P14039897868278116163

namespace A374016

/-- `atan(tan(char[n²²]))` -/
def P14039897868278116163.Spec : Prop :=
  ∀ n, P14039897868278116163.a n = (A374016 n : ℝ)

end A374016

/-! ## A374016.P16628356871842933447

`Δ[fp[n²²+1]]`
-/

namespace A374016.P16628356871842933447
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A374016.P16628356871842933447

namespace A374016

/-- `Δ[fp[n²²+1]]` -/
def P16628356871842933447.Spec : Prop :=
  ∀ n, P16628356871842933447.a n = A374016 n

end A374016

/-! ## A374016.P1773541776400504100

`C(n, A018798(n))`
-/

namespace A374016.P1773541776400504100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A018798 n).toNat

end

end A374016.P1773541776400504100

namespace A374016

/-- `C(n, A018798(n))` -/
def P1773541776400504100.Spec : Prop :=
  ∀ n, (P1773541776400504100.a n : ℤ) = A374016 n

end A374016

/-! ## A374016.P11729925943890108996

`∏{e}[n, A011765(#)]`
-/

namespace A374016.P11729925943890108996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A011765 (Nat.factorization (f1 n) p)

end

end A374016.P11729925943890108996

namespace A374016

/-- `∏{e}[n, A011765(#)]` -/
def P11729925943890108996.Spec : Prop :=
  ∀ n, P11729925943890108996.a n = A374016 n

end A374016

/-!
# A374017: Number of solutions to x^2 + 11*y^2 = n in positive integers x and y.

The programs for A374017, there is no canonical definition to state claims against.
-/

/-! ## A374017.P2587545567982212615

`floor(A033723(n)/4)`
-/

namespace A374017.P2587545567982212615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A033723 n : ℚ) / 4⌋

end

end A374017.P2587545567982212615

/-! ## A374017.P17566311621008555515

`A002265(A033723(n))`
-/

namespace A374017.P17566311621008555515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A033723 n).toNat

end

end A374017.P17566311621008555515

/-! ## A374017.P275739796422425573

`floor((∑[A002448(n²)]*A286346(n))%11/4)`
-/

namespace A374017.P275739796422425573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j) * A286346 n) 11 : ℚ) / 4⌋

end

end A374017.P275739796422425573

/-! ## A374017.P8877077688255299268

`A281538(n+1)%A316112(n+1)`
-/

namespace A374017.P8877077688255299268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A281538 (n + 1)) (A316112 (n + 1))

end

end A374017.P8877077688255299268

/-! ## A374017.P13575303593453136690

`and(A036578(n), A159456(n+1))`
-/

namespace A374017.P13575303593453136690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A036578 n) (A159456 (n + 1))

end

end A374017.P13575303593453136690

/-!
# A374018: Expansion of Product_{k>=1} 1 / (1 - x^(3*k-1))^2.

The programs for A374018, there is no canonical definition to state claims against.
-/

/-! ## A374018.P7205989154963603228

`∑{#}[n, A035386(#)*A035386(n-#)]`
-/

namespace A374018.P7205989154963603228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035386 k * A035386 (n - k)

end

end A374018.P7205989154963603228

/-!
# A374019: Expansion of Product_{k>=1} 1 / (1 - x^(4*k-1))^2.

The programs for A374019, there is no canonical definition to state claims against.
-/

/-! ## A374019.P5452478498138294965

`∑{#}[n, A035462(#)*A035462(n-#)]`
-/

namespace A374019.P5452478498138294965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035462 k * A035462 (n - k)

end

end A374019.P5452478498138294965

/-!
# A374021: Row products of A351153.

The programs for A374021, there is no canonical definition to state claims against.
-/

/-! ## A374021.P2829513476176969188

`A057475(2^∑[n])`
-/

namespace A374021.P2829513476176969188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057475 (2 ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A374021.P2829513476176969188

/-!
# A374022: a(n) is the cardinality of the set containing all noninteger rationals of the form m/2^(bigomega(m) - 1) <= n.

The programs for A374022, there is no canonical definition to state claims against.
-/

/-! ## A374022.P16903282832994077111

`A373943(n+1)-A000720(n+1)`
-/

namespace A374022.P16903282832994077111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373943 (n + 1) - A000720 (n + 1)

end

end A374022.P16903282832994077111

/-! ## A374022.P14057460359690394174

`A373943(n+1)-∑[A010051(n+1)]`
-/

namespace A374022.P14057460359690394174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373943 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A374022.P14057460359690394174

/-! ## A374022.P1380795179249761984

`A373943(n+1)-(n-A065855(n+1))`
-/

namespace A374022.P1380795179249761984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373943 (n + 1) - ((n : ℤ) - A065855 (n + 1))

end

end A374022.P1380795179249761984

/-!
# A374024: Integers k such that digsum(k) = digsum(k^2) = p, where p is prime and digsum(i) = A007953(i).

The programs for A374024, there is no canonical definition to state claims against.
-/

/-! ## A374024.P13568159077776097120

`∩[A028834(n+1), A058369(n+1)]`
-/

namespace A374024.P13568159077776097120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374024.P13568159077776097120

/-! ## A374024.P13647202457142150462

`∩[A028834(n+1), A268135(n+1)]`
-/

namespace A374024.P13647202457142150462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374024.P13647202457142150462

/-! ## A374024.P10635704464347299471

`∩[A058369(n+1), A107289(n+1)]`
-/

namespace A374024.P10635704464347299471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107289 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374024.P10635704464347299471

/-! ## A374024.P146828913590587787

`∩[A107289(n+1), A351650(n+1)]`
-/

namespace A374024.P146828913590587787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107289 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374024.P146828913590587787

/-!
# A374025: a(n) is the largest digit sum of all n-digit fifth powers.

The programs for A374025, there is no canonical definition to state claims against.
-/

/-! ## A374025.P13042716899902006023

`A055566(A379650(n+1))`
-/

namespace A374025.P13042716899902006023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055566 (A379650 (n + 1)).toNat

end

end A374025.P13042716899902006023

/-!
# A374028: Lexicographically earliest sequence of prime numbers whose partial products, starting from the second, are all Fermat pseudoprimes to base 2 (A001567).

The programs for A374028, there is no canonical definition to state claims against.
-/

/-! ## A374028.P428610575705188670

`A374029(A001096(n)+1)`
-/

namespace A374028.P428610575705188670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374029 (A001096 n + 1).toNat

end

end A374028.P428610575705188670

/-!
# A374029: Lexicographically earliest strictly increasing sequence of prime numbers whose partial products, starting from the second, are all Fermat pseudoprimes to base 2 (A001567).

The programs for A374029, there is no canonical definition to state claims against.
-/

/-! ## A374029.P3535423422853426470

`A374028(A029964(n+2))`
-/

namespace A374029.P3535423422853426470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374028 (A029964 (n + 2)).toNat

end

end A374029.P3535423422853426470

/-!
# A374030: Number of decompositions of 2n-1 into sums of a prime and a primitive practical number (A267124).

The programs for A374030, there is no canonical definition to state claims against.
-/

/-! ## A374030.P14795363405900105145

`gcd(2*n, A001221(A372889(n)))`
-/

namespace A374030.P14795363405900105145
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) (A001221 (A372889 n).toNat)

end

end A374030.P14795363405900105145

/-! ## A374030.P1338302719889479305

`gcd(A001222(A372889(n)), A001787(n))`
-/

namespace A374030.P1338302719889479305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A372889 n).toNat) (A001787 n)

end

end A374030.P1338302719889479305

/-! ## A374030.P2046736784404664873

`gcd(A001221(A372889(n)), A004924(n))`
-/

namespace A374030.P2046736784404664873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001221 (A372889 n).toNat) (A004924 n)

end

end A374030.P2046736784404664873

/-! ## A374030.P11953190261519315127

`A303975(A089068(n)+A078830(n+1))`
-/

namespace A374030.P11953190261519315127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303975 (A089068 n + A078830 (n + 1)).toNat

end

end A374030.P11953190261519315127

/-! ## A374030.P18435156550797455854

`A144095(A332307(n+1)+A332306(n+1))`
-/

namespace A374030.P18435156550797455854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144095 (A332307 (n + 1) + A332306 (n + 1)).toNat

end

end A374030.P18435156550797455854

/-!
# A374031: a(n) = gcd(A276085(n), A328768(n)), where A276085 is the primorial base log-function, and A328768 is the first primorial based variant of arithmetic derivative.

The programs for A374031, there is no canonical definition to state claims against.
-/

/-! ## A374031.P13950658648099963599

`gcd(A276085(n+1), A328768(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374031.P13950658648099963599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276085 (n + 1)) (A328768 (n + 1))

end

end A374031.P13950658648099963599

/-! ## A374031.P6161807067667126510

`A276085(n+1)^A327072(A337107(n+1))`
-/

namespace A374031.P6161807067667126510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276085 (n + 1) : ℚ) ^ (A327072 (A337107 (n + 1)).toNat : ℤ)

end

end A374031.P6161807067667126510

/-! ## A374031.P1431603938571523073

`A276085(n+1)%A098268(3*n+4)`
-/

namespace A374031.P1431603938571523073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276085 (n + 1)) (A098268 (3 * n + 4))

end

end A374031.P1431603938571523073

/-! ## A374031.P10902100438405760616

`A276085(n+1)^A000122(A242240(n))`
-/

namespace A374031.P10902100438405760616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276085 (n + 1) : ℚ) ^ (A000122 (A242240 n).toNat : ℤ)

end

end A374031.P10902100438405760616

/-! ## A374031.P16390223606504715520

`A276085(n+1)^A249351(A287578(2*n+1))`
-/

namespace A374031.P16390223606504715520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276085 (n + 1) : ℚ) ^ (A249351 (A287578 (2 * n + 1)).toNat : ℤ)

end

end A374031.P16390223606504715520

/-!
# A374033: Lexicographically earliest infinite sequence such that a(i) = a(j) => A278226(A373985(i)) = A278226(A373985(j)), for all i, j >= 1.

The programs for A374033, there is no canonical definition to state claims against.
-/

/-! ## A374033.P959183367767996413

`gcd(A062362(n+1), A361216(n+1))`
-/

namespace A374033.P959183367767996413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062362 (n + 1)) (A361216 (n + 1))

end

end A374033.P959183367767996413

/-! ## A374033.P14136529542976925190

`A333768(A048691(n+1)*A060594(n+1))`
-/

namespace A374033.P14136529542976925190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333768 (A048691 (n + 1) * A060594 (n + 1)).toNat

end

end A374033.P14136529542976925190

/-! ## A374033.P6748047396249321828

`A300409(A001222(n+1)^A002375(2*(n+1)))`
-/

namespace A374033.P6748047396249321828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300409 (SequenceMachineLib.roundAway ((A001222 (n + 1) : ℚ) ^ (A002375 (2 * (n + 1)) : ℤ))).toNat

end

end A374033.P6748047396249321828

/-! ## A374033.P7467873544003149107

`A069010(A001222(3*(n+1))^A060594(n+1))`
-/

namespace A374033.P7467873544003149107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (SequenceMachineLib.roundAway ((A001222 (3 * (n + 1)) : ℚ) ^ (A060594 (n + 1) : ℤ))).toNat

end

end A374033.P7467873544003149107

/-! ## A374033.P999254334167401287

`A002033(and(A008836(2*(n+1)), A211776(2*(n+1))))`
-/

namespace A374033.P999254334167401287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (Int.land (A008836 (2 * (n + 1))) (A211776 (2 * (n + 1)))).toNat

end

end A374033.P999254334167401287

/-!
# A374034: a(n) = A276150(gcd(A276085(n), A328768(n))), where A276150 is the digit sum in primorial base, A276085 is the primorial base log-function, and A328768 is the first primorial based variant of arithmetic derivative.

The programs for A374034, there is no canonical definition to state claims against.
-/

/-! ## A374034.P13912403918160988221

`A000720(A374032(n+1)%A266358(n+1))`
-/

namespace A374034.P13912403918160988221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (Int.tmod (A374032 (n + 1)) (A266358 (n + 1))).toNat

end

end A374034.P13912403918160988221

/-! ## A374034.P10358268655073916533

`A037833(A374032(n+1)^6+1)`
-/

namespace A374034.P10358268655073916533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037833 (A374032 (n + 1) ^ 6 + 1).toNat

end

end A374034.P10358268655073916533

/-!
# A374035: a(n) = gcd(A328845(n), A328846(n)), where A328845 and A328846 are the first and second Fibonacci-based variants of the arithmetic derivative.

The programs for A374035, there is no canonical definition to state claims against.
-/

/-! ## A374035.P5197712179525589976

`gcd(A328845(n), A328846(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374035.P5197712179525589976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328845 n) (A328846 n)

end

end A374035.P5197712179525589976

/-!
# A374036: a(n) = 1 if A328845(n) and A328846(n) are both even, otherwise 0, where A328845 and A328846 are the first and second Fibonacci-based variants of the arithmetic derivative.

The programs for A374036, there is no canonical definition to state claims against.
-/

/-! ## A374036.P450774757961027478

`A374045(n)*A374048(n)`
-/

namespace A374036.P450774757961027478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 n * A374048 n

end

end A374036.P450774757961027478

/-! ## A374036.P3211703253796395362

`A059841(A374035(n))`
-/

namespace A374036.P3211703253796395362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A374035 n).toNat

end

end A374036.P3211703253796395362

/-! ## A374036.P11784937842767484548

`log2(gcd(2, A374035(n)))`
-/

namespace A374036.P11784937842767484548
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A374035 n) : ℝ)

end

end A374036.P11784937842767484548

/-! ## A374036.P15581970027986350283

`char[A374037(1+n)]`
-/

namespace A374036.P15581970027986350283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374037 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A374036.P15581970027986350283

/-! ## A374036.P10678177512399707025

`1-char[A374038(n+1)]`
-/

namespace A374036.P10678177512399707025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374038 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A374036.P10678177512399707025

/-! ## A374036.P963327695177886077

`A059841(A374125(n))*A374048(n)`
-/

namespace A374036.P963327695177886077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A374125 n).toNat * A374048 n

end

end A374036.P963327695177886077

/-! ## A374036.P11046421479523763496

`A374045(2*A374035(n))`
-/

namespace A374036.P11046421479523763496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 (2 * A374035 n).toNat

end

end A374036.P11046421479523763496

/-!
# A374037: Numbers k such that A328845(k) and A328846(k) are both even, where A328845 and A328846 are the first and second Fibonacci-based variants of the arithmetic derivative.

The programs for A374037, there is no canonical definition to state claims against.
-/

/-! ## A374037.P11768132282295387235

`lt[0, A374036(n)]`
-/

namespace A374037.P11768132282295387235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A374037.P11768132282295387235

/-! ## A374037.P5886401478144111736

`lt[A374035(n)%2, 1]`
-/

namespace A374037.P5886401478144111736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374035 n) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374037.P5886401478144111736

/-! ## A374037.P7471992006450077563

`filter[floor((8*n+2)/6), A374036(#)]`
-/

namespace A374037.P7471992006450077563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 * n + 2 : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374036 (f1 j).toNat = 1) n)

end

end A374037.P7471992006450077563

/-! ## A374037.P15999578886809206377

`filter[A374046(n+1), A374048(#)]`
-/

namespace A374037.P15999578886809206377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374046 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374048 (f1 j).toNat = 1) n)

end

end A374037.P15999578886809206377

/-! ## A374037.P14523425729396378398

`comp[A374038(n+1)]`
-/

namespace A374037.P14523425729396378398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374038 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374037.P14523425729396378398

/-! ## A374037.P1800546743039166289

`filter[A374049(n+1), A374045(#)]`
-/

namespace A374037.P1800546743039166289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374037.P1800546743039166289

/-! ## A374037.P8870719146813691521

`∩[A374046(n+1), A374049(n+1)]`
-/

namespace A374037.P8870719146813691521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374037.P8870719146813691521

/-! ## A374037.P14225594198159042677

`eq[A329684(n), A374036(n)]`
-/

namespace A374037.P14225594198159042677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374037.P14225594198159042677

/-! ## A374037.P15016028263107949366

`eq[A109768(n+1), A374036(n)]`
-/

namespace A374037.P15016028263107949366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374037.P15016028263107949366

/-! ## A374037.P5390653896564927440

`eq[A236398(n+1), A374036(n)]`
-/

namespace A374037.P5390653896564927440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236398 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374037.P5390653896564927440

/-! ## A374037.P2287997498529552746

`eq[A283149(n+1), A374036(n)]`
-/

namespace A374037.P2287997498529552746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283149 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374037.P2287997498529552746

/-!
# A374038: Numbers k such that A328845(k) and A328846(k) are not both even, where A328845 and A328846 are the first and second Fibonacci-based variants of the arithmetic derivative.

The programs for A374038, there is no canonical definition to state claims against.
-/

/-! ## A374038.P11219301412594894312

`eq[0, A374036(n)]`
-/

namespace A374038.P11219301412594894312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374038.P11219301412594894312

/-! ## A374038.P12039957657990469549

`comp[A374037(1+n)]`
-/

namespace A374038.P12039957657990469549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374037 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374038.P12039957657990469549

/-! ## A374038.P1607206433765050939

`eq[1, A374035(n)%2]`
-/

namespace A374038.P1607206433765050939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374035 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374038.P1607206433765050939

/-! ## A374038.P3580267608634330181

`lt[A374036(n+1), 1]+1`
-/

namespace A374038.P3580267608634330181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A374038.P3580267608634330181

/-! ## A374038.P13408814394587525810

`lt[A040372(A374035(n)), 2]`
-/

namespace A374038.P13408814394587525810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040372 (A374035 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374038.P13408814394587525810

/-!
# A374039: a(n) = 1 if the 3-adic valuation of n is not 1, otherwise 0.

The programs for A374039, the canonical program `A374039.P15740190792079076848` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374039 has offset 1).

The definition of A374039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A374039.P15740190792079076848

`A011655(n+1)+A267142(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A374039

/-- `A011655(n+1)+A267142(n+1)` -/
def P15740190792079076848.Spec : Prop :=
  ∀ n, P15740190792079076848.a n = A374039 (n + 1)

theorem P15740190792079076848.correct : P15740190792079076848.Spec := by
  intro n
  simp only [A374039, Nat.add_sub_cancel]

end A374039

/-! ## A374039.P5291674241804034077

`ceil(cos(tan(dr(n))))`
-/

namespace A374039.P5291674241804034077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (Real.tan (SequenceMachineLib.digitalRoot (n : ℤ) : ℝ))⌉

end

end A374039.P5291674241804034077

namespace A374039

/-- `ceil(cos(tan(dr(n))))` -/
def P5291674241804034077.Spec : Prop :=
  ∀ n, P5291674241804034077.a n = A374039 (n + 1)

end A374039

/-!
# A374041: a(n) = 1 if A276085(n) and A328768(n) are both multiples of 3, otherwise 0, where A276085 is the primorial base log-function, and A328768 is the first primorial based variant of arithmetic derivative.

The programs for A374041, the canonical program `A374041.P6846905405428319102` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374041 has offset 1).

The definition of A374041 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372573, A373991, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A374041.P6846905405428319102

`A372573(n+1)*A373991(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A374041

/-- `A372573(n+1)*A373991(n+1)` -/
def P6846905405428319102.Spec : Prop :=
  ∀ n, P6846905405428319102.a n = A374041 (n + 1)

theorem P6846905405428319102.correct : P6846905405428319102.Spec := by
  intro n
  simp only [A374041, Nat.add_sub_cancel]

end A374041

/-! ## A374041.P16035293465522933857

`Δ[fp[A374042(n+1)]]`
-/

namespace A374041.P16035293465522933857
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374042 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A374041.P16035293465522933857

namespace A374041

/-- `Δ[fp[A374042(n+1)]]` -/
def P16035293465522933857.Spec : Prop :=
  ∀ n, P16035293465522933857.a n = A374041 (n + 1)

end A374041

/-! ## A374041.P643670900849878237

`char[A374042(1+n)-1]`
-/

namespace A374041.P643670900849878237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374042 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A374041.P643670900849878237

namespace A374041

/-- `char[A374042(1+n)-1]` -/
def P643670900849878237.Spec : Prop :=
  ∀ n, (P643670900849878237.a n : ℤ) = A374041 (n + 1)

end A374041

/-! ## A374041.P13320908719627287773

`A373143(A065331(1+n))`
-/

namespace A374041.P13320908719627287773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373143 (A065331 (1 + n)).toNat

end

end A374041.P13320908719627287773

namespace A374041

/-- `A373143(A065331(1+n))` -/
def P13320908719627287773.Spec : Prop :=
  ∀ n, P13320908719627287773.a n = A374041 (n + 1)

end A374041

/-! ## A374041.P11682123411284146130

`A372573(n+1)*A374039(n+1)`
-/

namespace A374041.P11682123411284146130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (n + 1) * A374039 (n + 1)

end

end A374041.P11682123411284146130

namespace A374041

/-- `A372573(n+1)*A374039(n+1)` -/
def P11682123411284146130.Spec : Prop :=
  ∀ n, P11682123411284146130.a n = A374041 (n + 1)

end A374041

/-! ## A374041.P14212203095902603460

`and(A100601(n+1), A372573(n+1))`
-/

namespace A374041.P14212203095902603460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A100601 (n + 1)) (A372573 (n + 1))

end

end A374041.P14212203095902603460

namespace A374041

/-- `and(A100601(n+1), A372573(n+1))` -/
def P14212203095902603460.Spec : Prop :=
  ∀ n, P14212203095902603460.a n = A374041 (n + 1)

end A374041

/-! ## A374041.P15521587418827324529

`and(A042452(n), A372573(n+1))`
-/

namespace A374041.P15521587418827324529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042452 n) (A372573 (n + 1))

end

end A374041.P15521587418827324529

namespace A374041

/-- `and(A042452(n), A372573(n+1))` -/
def P15521587418827324529.Spec : Prop :=
  ∀ n, P15521587418827324529.a n = A374041 (n + 1)

end A374041

/-!
# A374042: Numbers k such that A276085(k) and A328768(k) are both multiples of 3, where A276085 is the primorial base log-function, and A328768 is the first primorial based variant of arithmetic derivative.

The programs for A374042, the canonical program `A374042.P17381506644215364162` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374042 has offset 1).

The definition of A374042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6312 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374042.P11089643045131829268

`eq[1, A374041(n+1)]+1`
-/

namespace A374042.P11089643045131829268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374041 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A374042.P11089643045131829268

namespace A374042

/-- `eq[1, A374041(n+1)]+1` -/
def P11089643045131829268.Spec : Prop :=
  ∀ n, (P11089643045131829268.a n : ℤ) = A374042 (n + 1)

end A374042

/-! ## A374042.P16252632193000706735

`∪[A373144(n+1), A374044(n+1)]`
-/

namespace A374042.P16252632193000706735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374042.P16252632193000706735

namespace A374042

/-- `∪[A373144(n+1), A374044(n+1)]` -/
def P16252632193000706735.Spec : Prop :=
  ∀ n, (P16252632193000706735.a n : ℤ) = A374042 (n + 1)

end A374042

/-! ## A374042.P13598535196053828019

`filter[A373992(n+2), A372573(#)]`
-/

namespace A374042.P13598535196053828019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A372573 (f1 j).toNat = 1) n)

end

end A374042.P13598535196053828019

namespace A374042

/-- `filter[A373992(n+2), A372573(#)]` -/
def P13598535196053828019.Spec : Prop :=
  ∀ n, P13598535196053828019.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P13836140499457071078

`filter[A373992(n+2), A374041(#)]`
-/

namespace A374042.P13836140499457071078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374042.P13836140499457071078

namespace A374042

/-- `filter[A373992(n+2), A374041(#)]` -/
def P13836140499457071078.Spec : Prop :=
  ∀ n, P13836140499457071078.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P7665147775515720235

`filter[A339746(n+1), A373991(#)]`
-/

namespace A374042.P7665147775515720235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373991 (f1 j).toNat = 1) n)

end

end A374042.P7665147775515720235

namespace A374042

/-- `filter[A339746(n+1), A373991(#)]` -/
def P7665147775515720235.Spec : Prop :=
  ∀ n, P7665147775515720235.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P4891869736329365724

`filter[A339746(n+1), A374039(#)]`
-/

namespace A374042.P4891869736329365724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374039 (f1 j).toNat = 1) n)

end

end A374042.P4891869736329365724

namespace A374042

/-- `filter[A339746(n+1), A374039(#)]` -/
def P4891869736329365724.Spec : Prop :=
  ∀ n, P4891869736329365724.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P9803711791229652689

`filter[A339746(n+1), A374041(#)]`
-/

namespace A374042.P9803711791229652689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374042.P9803711791229652689

namespace A374042

/-- `filter[A339746(n+1), A374041(#)]` -/
def P9803711791229652689.Spec : Prop :=
  ∀ n, P9803711791229652689.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P11828634486673083760

`∩[A339746(n+1), A373992(n+1)]`
-/

namespace A374042.P11828634486673083760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374042.P11828634486673083760

namespace A374042

/-- `∩[A339746(n+1), A373992(n+1)]` -/
def P11828634486673083760.Spec : Prop :=
  ∀ n, (P11828634486673083760.a n : ℤ) = A374042 (n + 1)

end A374042

/-! ## A374042.P17381506644215364162

`filter[A074232(n+1), A372573(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A374042

/-- `filter[A074232(n+1), A372573(#)]` -/
def P17381506644215364162.Spec : Prop :=
  ∀ n, P17381506644215364162.a n = A374042 (n + 1)

theorem P17381506644215364162.correct : P17381506644215364162.Spec := by
  intro n
  simp only [A374042, Nat.add_sub_cancel]

end A374042

/-! ## A374042.P8687590091162317213

`filter[A074232(n+1), A374041(#)]`
-/

namespace A374042.P8687590091162317213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374042.P8687590091162317213

namespace A374042

/-- `filter[A074232(n+1), A374041(#)]` -/
def P8687590091162317213.Spec : Prop :=
  ∀ n, P8687590091162317213.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P14513956514345020184

`∩[A074232(n+1), A339746(n+1)]`
-/

namespace A374042.P14513956514345020184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374042.P14513956514345020184

namespace A374042

/-- `∩[A074232(n+1), A339746(n+1)]` -/
def P14513956514345020184.Spec : Prop :=
  ∀ n, (P14513956514345020184.a n : ℤ) = A374042 (n + 1)

end A374042

/-! ## A374042.P3140666369917132719

`filter[A099424(n+1), A374041(#)]`
-/

namespace A374042.P3140666369917132719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374042.P3140666369917132719

namespace A374042

/-- `filter[A099424(n+1), A374041(#)]` -/
def P3140666369917132719.Spec : Prop :=
  ∀ n, P3140666369917132719.a n = A374042 (n + 1)

end A374042

/-! ## A374042.P15809960609117601680

`filter[A130724(n+1), A374041(#)]`
-/

namespace A374042.P15809960609117601680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130724 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374042.P15809960609117601680

namespace A374042

/-- `filter[A130724(n+1), A374041(#)]` -/
def P15809960609117601680.Spec : Prop :=
  ∀ n, P15809960609117601680.a n = A374042 (n + 1)

end A374042

/-!
# A374043: a(n) = 1 if n is a non-multiple of 3 whose 2-adic valuation is a multiple of 3, otherwise 0.

The programs for A374043, the canonical program `A374043.P13803670517917627766` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374043 has offset 1).

The definition of A374043 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373157, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A374043.P13803670517917627766

`A011655(n+1)*A373157(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A374043

/-- `A011655(n+1)*A373157(n+1)` -/
def P13803670517917627766.Spec : Prop :=
  ∀ n, P13803670517917627766.a n = A374043 (n + 1)

theorem P13803670517917627766.correct : P13803670517917627766.Spec := by
  intro n
  simp only [A374043, Nat.add_sub_cancel]

end A374043

/-! ## A374043.P8494221472998773587

`floor((xor(n, n+1)%7)%3/(1+val(n+1, 3)))`
-/

namespace A374043.P8494221472998773587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.xor n (n + 1) % 7 % 3 : ℕ) : ℚ) / (1 + SequenceMachineLib.valuation (n + 1) 3 : ℚ)⌋

end

end A374043.P8494221472998773587

namespace A374043

/-- `floor((xor(n, n+1)%7)%3/(1+val(n+1, 3)))` -/
def P8494221472998773587.Spec : Prop :=
  ∀ n, P8494221472998773587.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P7146373780672899297

`Δ[fp[A374044(n+1)]]`
-/

namespace A374043.P7146373780672899297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374044 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A374043.P7146373780672899297

namespace A374043

/-- `Δ[fp[A374044(n+1)]]` -/
def P7146373780672899297.Spec : Prop :=
  ∀ n, P7146373780672899297.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P5190332480384931853

`and(char[floor(3*n/2)], A050985(n+1))`
-/

namespace A374043.P5190332480384931853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 2⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A050985 (n + 1))

end

end A374043.P5190332480384931853

namespace A374043

/-- `and(char[floor(3*n/2)], A050985(n+1))` -/
def P5190332480384931853.Spec : Prop :=
  ∀ n, P5190332480384931853.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P2800262436807344323

`(A372573(n+1)*(n+1)*(n+1))%3`
-/

namespace A374043.P2800262436807344323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372573 (n + 1) * (n + 1 : ℤ) * (n + 1 : ℤ)) 3

end

end A374043.P2800262436807344323

namespace A374043

/-- `(A372573(n+1)*(n+1)*(n+1))%3` -/
def P2800262436807344323.Spec : Prop :=
  ∀ n, P2800262436807344323.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P8550613036856544570

`((1+n)/∏{p}[n+1, #^val(n+1, #²)])²%A138034(val(n+1, 2)+2)`
-/

namespace A374043.P8550613036856544570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2)) (A138034 (SequenceMachineLib.valuation (n + 1) 2 + 2))

end

end A374043.P8550613036856544570

namespace A374043

/-- `((1+n)/∏{p}[n+1, #^val(n+1, #²)])²%A138034(val(n+1, 2)+2)` -/
def P8550613036856544570.Spec : Prop :=
  ∀ n, P8550613036856544570.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P15015028623976137585

`A373260(A047261(n+1))`
-/

namespace A374043.P15015028623976137585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (A047261 (n + 1)).toNat

end

end A374043.P15015028623976137585

namespace A374043

/-- `A373260(A047261(n+1))` -/
def P15015028623976137585.Spec : Prop :=
  ∀ n, P15015028623976137585.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P16707428915019915724

`and(A007306(n), A372573(n+1))`
-/

namespace A374043.P16707428915019915724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007306 n) (A372573 (n + 1))

end

end A374043.P16707428915019915724

namespace A374043

/-- `and(A007306(n), A372573(n+1))` -/
def P16707428915019915724.Spec : Prop :=
  ∀ n, P16707428915019915724.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P1762808300258430014

`and(A007306(n), A373157(n+1))`
-/

namespace A374043.P1762808300258430014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007306 n) (A373157 (n + 1))

end

end A374043.P1762808300258430014

namespace A374043

/-- `and(A007306(n), A373157(n+1))` -/
def P1762808300258430014.Spec : Prop :=
  ∀ n, P1762808300258430014.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P10139720879457304695

`and(A008747(n), A372573(n+1))`
-/

namespace A374043.P10139720879457304695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008747 n) (A372573 (n + 1))

end

end A374043.P10139720879457304695

namespace A374043

/-- `and(A008747(n), A372573(n+1))` -/
def P10139720879457304695.Spec : Prop :=
  ∀ n, P10139720879457304695.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P7843871607089297292

`and(A008769(n), A372573(n+1))`
-/

namespace A374043.P7843871607089297292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008769 n) (A372573 (n + 1))

end

end A374043.P7843871607089297292

namespace A374043

/-- `and(A008769(n), A372573(n+1))` -/
def P7843871607089297292.Spec : Prop :=
  ∀ n, P7843871607089297292.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P14374048986224597834

`and(A007306(n), A374041(n+1))`
-/

namespace A374043.P14374048986224597834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007306 n) (A374041 (n + 1))

end

end A374043.P14374048986224597834

namespace A374043

/-- `and(A007306(n), A374041(n+1))` -/
def P14374048986224597834.Spec : Prop :=
  ∀ n, P14374048986224597834.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P16126426236597978968

`and(A008747(n), A373157(n+1))`
-/

namespace A374043.P16126426236597978968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008747 n) (A373157 (n + 1))

end

end A374043.P16126426236597978968

namespace A374043

/-- `and(A008747(n), A373157(n+1))` -/
def P16126426236597978968.Spec : Prop :=
  ∀ n, P16126426236597978968.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P5991093423677694042

`and(A008769(n), A373157(n+1))`
-/

namespace A374043.P5991093423677694042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008769 n) (A373157 (n + 1))

end

end A374043.P5991093423677694042

namespace A374043

/-- `and(A008769(n), A373157(n+1))` -/
def P5991093423677694042.Spec : Prop :=
  ∀ n, P5991093423677694042.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P15693179925635594619

`and(A008747(n), A374041(n+1))`
-/

namespace A374043.P15693179925635594619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008747 n) (A374041 (n + 1))

end

end A374043.P15693179925635594619

namespace A374043

/-- `and(A008747(n), A374041(n+1))` -/
def P15693179925635594619.Spec : Prop :=
  ∀ n, P15693179925635594619.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P3002741622047560849

`and(A008769(n), A374041(n+1))`
-/

namespace A374043.P3002741622047560849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008769 n) (A374041 (n + 1))

end

end A374043.P3002741622047560849

namespace A374043

/-- `and(A008769(n), A374041(n+1))` -/
def P3002741622047560849.Spec : Prop :=
  ∀ n, P3002741622047560849.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P12904758801314954592

`and(A010892(n), A372573(n+1))`
-/

namespace A374043.P12904758801314954592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010892 n) (A372573 (n + 1))

end

end A374043.P12904758801314954592

namespace A374043

/-- `and(A010892(n), A372573(n+1))` -/
def P12904758801314954592.Spec : Prop :=
  ∀ n, P12904758801314954592.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P13135618767159428854

`and(A010892(n), A373157(n+1))`
-/

namespace A374043.P13135618767159428854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010892 n) (A373157 (n + 1))

end

end A374043.P13135618767159428854

namespace A374043

/-- `and(A010892(n), A373157(n+1))` -/
def P13135618767159428854.Spec : Prop :=
  ∀ n, P13135618767159428854.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P5851421256645939446

`and(A010892(n), A374041(n+1))`
-/

namespace A374043.P5851421256645939446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010892 n) (A374041 (n + 1))

end

end A374043.P5851421256645939446

namespace A374043

/-- `and(A010892(n), A374041(n+1))` -/
def P5851421256645939446.Spec : Prop :=
  ∀ n, P5851421256645939446.a n = A374043 (n + 1)

end A374043

/-! ## A374043.P11163460435898427910

`and(A020944(n), A372573(n+1))`
-/

namespace A374043.P11163460435898427910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020944 n) (A372573 (n + 1))

end

end A374043.P11163460435898427910

namespace A374043

/-- `and(A020944(n), A372573(n+1))` -/
def P11163460435898427910.Spec : Prop :=
  ∀ n, P11163460435898427910.a n = A374043 (n + 1)

end A374043

/-!
# A374044: Non-multiples of 3 whose 2-adic valuation is a multiple of 3.

The programs for A374044, the canonical program `A374044.P3510454366840386907` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374044 has offset 1).

The definition of A374044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374044.P8911034346407997081

`lt[0, A374043(n+1)]+1`
-/

namespace A374044.P8911034346407997081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374043 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A374044.P8911034346407997081

namespace A374044

/-- `lt[0, A374043(n+1)]+1` -/
def P8911034346407997081.Spec : Prop :=
  ∀ n, (P8911034346407997081.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P3700929574764751389

`eq[1, A374043(1+n)]+1`
-/

namespace A374044.P3700929574764751389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374043 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A374044.P3700929574764751389

namespace A374044

/-- `eq[1, A374043(1+n)]+1` -/
def P3700929574764751389.Spec : Prop :=
  ∀ n, (P3700929574764751389.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P7277721891807843925

`filter[ceil(n/a(n-1)), A374043(#)]` with `a(0)=2`
-/

namespace A374044.P7277721891807843925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ⌈(n : ℚ) / (f1 (n - 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A374044.P7277721891807843925

namespace A374044

/-- `filter[ceil(n/a(n-1)), A374043(#)]` -/
def P7277721891807843925.Spec : Prop :=
  ∀ n, P7277721891807843925.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P3510454366840386907

`filter[A374042(n+1), A187074(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A374044

/-- `filter[A374042(n+1), A187074(#)]` -/
def P3510454366840386907.Spec : Prop :=
  ∀ n, P3510454366840386907.a n = A374044 (n + 1)

theorem P3510454366840386907.correct : P3510454366840386907.Spec := by
  intro n
  simp only [A374044, Nat.add_sub_cancel]

end A374044

/-! ## A374044.P789684460128644102

`filter[A374042(n+1), A374043(#)]`
-/

namespace A374044.P789684460128644102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374042 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A374044.P789684460128644102

namespace A374044

/-- `filter[A374042(n+1), A374043(#)]` -/
def P789684460128644102.Spec : Prop :=
  ∀ n, P789684460128644102.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P1467351680636502303

`filter[A373992(n+2), A187074(#)]`
-/

namespace A374044.P1467351680636502303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A374044.P1467351680636502303

namespace A374044

/-- `filter[A373992(n+2), A187074(#)]` -/
def P1467351680636502303.Spec : Prop :=
  ∀ n, P1467351680636502303.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P11003466334776691578

`filter[A373992(n+2), A374043(#)]`
-/

namespace A374044.P11003466334776691578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A374044.P11003466334776691578

namespace A374044

/-- `filter[A373992(n+2), A374043(#)]` -/
def P11003466334776691578.Spec : Prop :=
  ∀ n, P11003466334776691578.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P13256296762798650269

`∩[n+ceil((n+1)/2), A339746(n+1)]`
-/

namespace A374044.P13256296762798650269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌈(n + 1 : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374044.P13256296762798650269

namespace A374044

/-- `∩[n+ceil((n+1)/2), A339746(n+1)]` -/
def P13256296762798650269.Spec : Prop :=
  ∀ n, (P13256296762798650269.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P3060318561868108093

`filter[A339746(n+1), A187074(#)]`
-/

namespace A374044.P3060318561868108093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A374044.P3060318561868108093

namespace A374044

/-- `filter[A339746(n+1), A187074(#)]` -/
def P3060318561868108093.Spec : Prop :=
  ∀ n, P3060318561868108093.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P4374556607136811684

`filter[A339746(n+1), A374043(#)]`
-/

namespace A374044.P4374556607136811684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A374044.P4374556607136811684

namespace A374044

/-- `filter[A339746(n+1), A374043(#)]` -/
def P4374556607136811684.Spec : Prop :=
  ∀ n, P4374556607136811684.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P12213228585923033518

`eq[A010125(n), A373991(n)]`
-/

namespace A374044.P12213228585923033518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010125 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373991 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374044.P12213228585923033518

namespace A374044

/-- `eq[A010125(n), A373991(n)]` -/
def P12213228585923033518.Spec : Prop :=
  ∀ n, (P12213228585923033518.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P15128143573797388395

`eq[A010142(n), A373991(n)]`
-/

namespace A374044.P15128143573797388395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010142 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373991 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374044.P15128143573797388395

namespace A374044

/-- `eq[A010142(n), A373991(n)]` -/
def P15128143573797388395.Spec : Prop :=
  ∀ n, (P15128143573797388395.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P4651582117367815034

`filter[A359380(n+1), A372573(#)]`
-/

namespace A374044.P4651582117367815034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A372573 (f1 j).toNat = 1) n)

end

end A374044.P4651582117367815034

namespace A374044

/-- `filter[A359380(n+1), A372573(#)]` -/
def P4651582117367815034.Spec : Prop :=
  ∀ n, P4651582117367815034.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P3287669761821297106

`filter[A359380(n+1), A373157(#)]`
-/

namespace A374044.P3287669761821297106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373157 (f1 j).toNat = 1) n)

end

end A374044.P3287669761821297106

namespace A374044

/-- `filter[A359380(n+1), A373157(#)]` -/
def P3287669761821297106.Spec : Prop :=
  ∀ n, P3287669761821297106.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P1090572361047376704

`filter[A359380(n+1), A373991(#)]`
-/

namespace A374044.P1090572361047376704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373991 (f1 j).toNat = 1) n)

end

end A374044.P1090572361047376704

namespace A374044

/-- `filter[A359380(n+1), A373991(#)]` -/
def P1090572361047376704.Spec : Prop :=
  ∀ n, P1090572361047376704.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P16635417623106533802

`filter[A359380(n+1), A374041(#)]`
-/

namespace A374044.P16635417623106533802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374041 (f1 j).toNat = 1) n)

end

end A374044.P16635417623106533802

namespace A374044

/-- `filter[A359380(n+1), A374041(#)]` -/
def P16635417623106533802.Spec : Prop :=
  ∀ n, P16635417623106533802.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P18240636135427540583

`filter[A359380(n+1), A374043(#)]`
-/

namespace A374044.P18240636135427540583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374043 (f1 j).toNat = 1) n)

end

end A374044.P18240636135427540583

namespace A374044

/-- `filter[A359380(n+1), A374043(#)]` -/
def P18240636135427540583.Spec : Prop :=
  ∀ n, P18240636135427540583.a n = A374044 (n + 1)

end A374044

/-! ## A374044.P12843601261711644897

`∩[A339746(n+1), A359380(n+1)]`
-/

namespace A374044.P12843601261711644897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374044.P12843601261711644897

namespace A374044

/-- `∩[A339746(n+1), A359380(n+1)]` -/
def P12843601261711644897.Spec : Prop :=
  ∀ n, (P12843601261711644897.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P503294421036815967

`∩[A359380(n+1), A373992(n+1)]`
-/

namespace A374044.P503294421036815967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374044.P503294421036815967

namespace A374044

/-- `∩[A359380(n+1), A373992(n+1)]` -/
def P503294421036815967.Spec : Prop :=
  ∀ n, (P503294421036815967.a n : ℤ) = A374044 (n + 1)

end A374044

/-! ## A374044.P1023249588115648801

`∩[A359380(n+1), A374042(n+1)]`
-/

namespace A374044.P1023249588115648801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374044.P1023249588115648801

namespace A374044

/-- `∩[A359380(n+1), A374042(n+1)]` -/
def P1023249588115648801.Spec : Prop :=
  ∀ n, (P1023249588115648801.a n : ℤ) = A374044 (n + 1)

end A374044

/-!
# A374045: a(n) = 1 if A328845(n) is even, otherwise 0, where A328845 is the first Fibonacci based variant of arithmetic derivative.

The programs for A374045, the canonical program `A374045.P17590415498385049377` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374045 has offset 0).

The definition of A374045 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374045.P8249576778794333602

`A059841(A328845(n))`
-/

namespace A374045.P8249576778794333602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A328845 n).toNat

end

end A374045.P8249576778794333602

namespace A374045

/-- `A059841(A328845(n))` -/
def P8249576778794333602.Spec : Prop :=
  ∀ n, P8249576778794333602.a n = A374045 n

end A374045

/-! ## A374045.P17590415498385049377

`char[A374046(1+n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A374045

/-- `char[A374046(1+n)]` -/
def P17590415498385049377.Spec : Prop :=
  ∀ n, (P17590415498385049377.a n : ℤ) = A374045 n

theorem P17590415498385049377.correct : P17590415498385049377.Spec := by
  intro n
  simp only [A374045]

end A374045

/-! ## A374045.P2288547520311306357

`(A374116(n)+1)%2`
-/

namespace A374045.P2288547520311306357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374116 n + 1) 2

end

end A374045.P2288547520311306357

namespace A374045

/-- `(A374116(n)+1)%2` -/
def P2288547520311306357.Spec : Prop :=
  ∀ n, P2288547520311306357.a n = A374045 n

end A374045

/-! ## A374045.P581839458577529568

`(A374125(n)+1)%2`
-/

namespace A374045.P581839458577529568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374125 n + 1) 2

end

end A374045.P581839458577529568

namespace A374045

/-- `(A374125(n)+1)%2` -/
def P581839458577529568.Spec : Prop :=
  ∀ n, P581839458577529568.a n = A374045 n

end A374045

/-! ## A374045.P2489119644752465677

`1-char[A374047(n+1)]`
-/

namespace A374045.P2489119644752465677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374047 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A374045.P2489119644752465677

namespace A374045

/-- `1-char[A374047(n+1)]` -/
def P2489119644752465677.Spec : Prop :=
  ∀ n, P2489119644752465677.a n = A374045 n

end A374045

/-! ## A374045.P6464858929086685787

`A152822(2*A374125(n))`
-/

namespace A374045.P6464858929086685787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 (2 * A374125 n).toNat

end

end A374045.P6464858929086685787

namespace A374045

/-- `A152822(2*A374125(n))` -/
def P6464858929086685787.Spec : Prop :=
  ∀ n, P6464858929086685787.a n = A374045 n

end A374045

/-! ## A374045.P9771237941490334994

`A374036(2*A374125(n))`
-/

namespace A374045.P9771237941490334994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 (2 * A374125 n).toNat

end

end A374045.P9771237941490334994

namespace A374045

/-- `A374036(2*A374125(n))` -/
def P9771237941490334994.Spec : Prop :=
  ∀ n, P9771237941490334994.a n = A374045 n

end A374045

/-! ## A374045.P17842324650533752197

`A374036(2*A374116(n))`
-/

namespace A374045.P17842324650533752197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 (2 * A374116 n).toNat

end

end A374045.P17842324650533752197

namespace A374045

/-- `A374036(2*A374116(n))` -/
def P17842324650533752197.Spec : Prop :=
  ∀ n, P17842324650533752197.a n = A374045 n

end A374045

/-! ## A374045.P950278315829835849

`(A328845(n)+1)%2`
-/

namespace A374045.P950278315829835849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328845 n + 1) 2

end

end A374045.P950278315829835849

namespace A374045

/-- `(A328845(n)+1)%2` -/
def P950278315829835849.Spec : Prop :=
  ∀ n, P950278315829835849.a n = A374045 n

end A374045

/-!
# A374046: Numbers k for which A328845(k) is even, where A328845 is the first Fibonacci based variant of arithmetic derivative.

The programs for A374046, the canonical program `A374046.P2398993085697687912` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374046 has offset 1).

The definition of A374046 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374046.P5572301291720998525

`lt[0, A374045(n)]`
-/

namespace A374046.P5572301291720998525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A374046.P5572301291720998525

namespace A374046

/-- `lt[0, A374045(n)]` -/
def P5572301291720998525.Spec : Prop :=
  ∀ n, (P5572301291720998525.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P2398993085697687912

`comp[A374047(1+n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A374046

/-- `comp[A374047(1+n)]` -/
def P2398993085697687912.Spec : Prop :=
  ∀ n, (P2398993085697687912.a n : ℤ) = A374046 (n + 1)

theorem P2398993085697687912.correct : P2398993085697687912.Spec := by
  intro n
  simp only [A374046, Nat.add_sub_cancel]

end A374046

/-! ## A374046.P5373418525814889547

`eq[1, A374045(3*n)]`
-/

namespace A374046.P5373418525814889547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374046.P5373418525814889547

namespace A374046

/-- `eq[1, A374045(3*n)]` -/
def P5373418525814889547.Spec : Prop :=
  ∀ n, (P5373418525814889547.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P14241381387762010365

`filter[3*n, A374045(#)]/3`
-/

namespace A374046.P14241381387762010365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j) = 1) n) : ℚ) / 3

end

end A374046.P14241381387762010365

namespace A374046

/-- `filter[3*n, A374045(#)]/3` -/
def P14241381387762010365.Spec : Prop :=
  ∀ n, P14241381387762010365.a n = (A374046 (n + 1) : ℚ)

end A374046

/-! ## A374046.P1996708764624037371

`∪[4*n, A374114(n+1)]`
-/

namespace A374046.P1996708764624037371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374046.P1996708764624037371

namespace A374046

/-- `∪[4*n, A374114(n+1)]` -/
def P1996708764624037371.Spec : Prop :=
  ∀ n, (P1996708764624037371.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P11057771836708550489

`∪[A374108(n+1), A008586(n)]`
-/

namespace A374046.P11057771836708550489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374046.P11057771836708550489

namespace A374046

/-- `∪[A374108(n+1), A008586(n)]` -/
def P11057771836708550489.Spec : Prop :=
  ∀ n, (P11057771836708550489.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P11457205877460180849

`∪[A374114(n+1), A008586(n)]`
-/

namespace A374046.P11457205877460180849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374046.P11457205877460180849

namespace A374046

/-- `∪[A374114(n+1), A008586(n)]` -/
def P11457205877460180849.Spec : Prop :=
  ∀ n, (P11457205877460180849.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P13803016967016791297

`∪[A374037(n+1), A374108(n+1)]`
-/

namespace A374046.P13803016967016791297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374046.P13803016967016791297

namespace A374046

/-- `∪[A374037(n+1), A374108(n+1)]` -/
def P13803016967016791297.Spec : Prop :=
  ∀ n, (P13803016967016791297.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P9978252690517484144

`eq[2, gcd(2, A374125(n))]`
-/

namespace A374046.P9978252690517484144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A374125 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A374046.P9978252690517484144

namespace A374046

/-- `eq[2, gcd(2, A374125(n))]` -/
def P9978252690517484144.Spec : Prop :=
  ∀ n, (P9978252690517484144.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P16181192867473847941

`lt[A000035(A374125(n)), 1]`
-/

namespace A374046.P16181192867473847941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A374125 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374046.P16181192867473847941

namespace A374046

/-- `lt[A000035(A374125(n)), 1]` -/
def P16181192867473847941.Spec : Prop :=
  ∀ n, (P16181192867473847941.a n : ℤ) = A374046 (n + 1)

end A374046

/-! ## A374046.P5318870689895375947

`filter[A107750(n), A374045(#)]`
-/

namespace A374046.P5318870689895375947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P5318870689895375947

namespace A374046

/-- `filter[A107750(n), A374045(#)]` -/
def P5318870689895375947.Spec : Prop :=
  ∀ n, P5318870689895375947.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P13891758942141217884

`filter[A042965(n+1), A374045(#)]`
-/

namespace A374046.P13891758942141217884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P13891758942141217884

namespace A374046

/-- `filter[A042965(n+1), A374045(#)]` -/
def P13891758942141217884.Spec : Prop :=
  ∀ n, P13891758942141217884.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P6188590931543130046

`filter[A263715(n+1), A374045(#)]`
-/

namespace A374046.P6188590931543130046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P6188590931543130046

namespace A374046

/-- `filter[A263715(n+1), A374045(#)]` -/
def P6188590931543130046.Spec : Prop :=
  ∀ n, P6188590931543130046.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P16830221389732676411

`filter[A079298(n+1), A374045(#)]`
-/

namespace A374046.P16830221389732676411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P16830221389732676411

namespace A374046

/-- `filter[A079298(n+1), A374045(#)]` -/
def P16830221389732676411.Spec : Prop :=
  ∀ n, P16830221389732676411.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P10661986344490150009

`filter[A047565(n+1), A374045(#)]`
-/

namespace A374046.P10661986344490150009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047565 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P10661986344490150009

namespace A374046

/-- `filter[A047565(n+1), A374045(#)]` -/
def P10661986344490150009.Spec : Prop :=
  ∀ n, P10661986344490150009.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P12992570553863764562

`filter[A047595(n+1), A374045(#)]`
-/

namespace A374046.P12992570553863764562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P12992570553863764562

namespace A374046

/-- `filter[A047595(n+1), A374045(#)]` -/
def P12992570553863764562.Spec : Prop :=
  ∀ n, P12992570553863764562.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P17188801528747729212

`filter[A173905(n+1), A374045(#)]`
-/

namespace A374046.P17188801528747729212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P17188801528747729212

namespace A374046

/-- `filter[A173905(n+1), A374045(#)]` -/
def P17188801528747729212.Spec : Prop :=
  ∀ n, P17188801528747729212.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P1454454408285234050

`filter[A156657(n+1), A374045(#)]`
-/

namespace A374046.P1454454408285234050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156657 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P1454454408285234050

namespace A374046

/-- `filter[A156657(n+1), A374045(#)]` -/
def P1454454408285234050.Spec : Prop :=
  ∀ n, P1454454408285234050.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P10599492166555665004

`filter[A080412(n), A374045(#)]`
-/

namespace A374046.P10599492166555665004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P10599492166555665004

namespace A374046

/-- `filter[A080412(n), A374045(#)]` -/
def P10599492166555665004.Spec : Prop :=
  ∀ n, P10599492166555665004.a n = A374046 (n + 1)

end A374046

/-! ## A374046.P16212960656548443419

`filter[A132368(n), A374045(#)]`
-/

namespace A374046.P16212960656548443419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A374046.P16212960656548443419

namespace A374046

/-- `filter[A132368(n), A374045(#)]` -/
def P16212960656548443419.Spec : Prop :=
  ∀ n, P16212960656548443419.a n = A374046 (n + 1)

end A374046

/-!
# A374047: Numbers k for which A328845(k) is odd, where A328845 is the first Fibonacci based variant of arithmetic derivative.

The programs for A374047, the canonical program `A374047.P15202425446373321383` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374047 has offset 1).

The definition of A374047 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9593 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374047.P12381349510951625130

`eq[0, A374045(n)]`
-/

namespace A374047.P12381349510951625130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374047.P12381349510951625130

namespace A374047

/-- `eq[0, A374045(n)]` -/
def P12381349510951625130.Spec : Prop :=
  ∀ n, (P12381349510951625130.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P11650097549662958777

`comp[A374046(1+n)]`
-/

namespace A374047.P11650097549662958777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374046 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374047.P11650097549662958777

namespace A374047

/-- `comp[A374046(1+n)]` -/
def P11650097549662958777.Spec : Prop :=
  ∀ n, (P11650097549662958777.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P15801290046036897895

`lt[A374045(3*n), 1]`
-/

namespace A374047.P15801290046036897895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 (3 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374047.P15801290046036897895

namespace A374047

/-- `lt[A374045(3*n), 1]` -/
def P15801290046036897895.Spec : Prop :=
  ∀ n, (P15801290046036897895.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P10381868884545741351

`eq[1, and(1, A374116(n))]`
-/

namespace A374047.P10381868884545741351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A374116 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374047.P10381868884545741351

namespace A374047

/-- `eq[1, and(1, A374116(n))]` -/
def P10381868884545741351.Spec : Prop :=
  ∀ n, (P10381868884545741351.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P3662764362718805812

`lt[A374045(n+1), 1]+1`
-/

namespace A374047.P3662764362718805812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A374047.P3662764362718805812

namespace A374047

/-- `lt[A374045(n+1), 1]+1` -/
def P3662764362718805812.Spec : Prop :=
  ∀ n, (P3662764362718805812.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P15202425446373321383

`filter[A374109(n+1), A166486(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A374047

/-- `filter[A374109(n+1), A166486(#)]` -/
def P15202425446373321383.Spec : Prop :=
  ∀ n, P15202425446373321383.a n = A374047 (n + 1)

theorem P15202425446373321383.correct : P15202425446373321383.Spec := by
  intro n
  simp only [A374047, Nat.add_sub_cancel]

end A374047

/-! ## A374047.P778917112982867263

`∩[A374038(n+1), A374109(n+1)]`
-/

namespace A374047.P778917112982867263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P778917112982867263

namespace A374047

/-- `∩[A374038(n+1), A374109(n+1)]` -/
def P778917112982867263.Spec : Prop :=
  ∀ n, (P778917112982867263.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P16027888269241914682

`filter[A374115(n+1), A166486(#)]`
-/

namespace A374047.P16027888269241914682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A374047.P16027888269241914682

namespace A374047

/-- `filter[A374115(n+1), A166486(#)]` -/
def P16027888269241914682.Spec : Prop :=
  ∀ n, P16027888269241914682.a n = A374047 (n + 1)

end A374047

/-! ## A374047.P17625562533585960282

`∩[A374038(n+1), A374115(n+1)]`
-/

namespace A374047.P17625562533585960282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P17625562533585960282

namespace A374047

/-- `∩[A374038(n+1), A374115(n+1)]` -/
def P17625562533585960282.Spec : Prop :=
  ∀ n, (P17625562533585960282.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P2129943766025883337

`eq[1, (-1)^A374125(n)+2]`
-/

namespace A374047.P2129943766025883337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A374125 n : ℤ) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A374047.P2129943766025883337

namespace A374047

/-- `eq[1, (-1)^A374125(n)+2]` -/
def P2129943766025883337.Spec : Prop :=
  ∀ n, (P2129943766025883337.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P13797271863644761752

`eq[1, A062157(A374125(n))]`
-/

namespace A374047.P13797271863644761752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A374125 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374047.P13797271863644761752

namespace A374047

/-- `eq[1, A062157(A374125(n))]` -/
def P13797271863644761752.Spec : Prop :=
  ∀ n, (P13797271863644761752.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P971507217842196954

`∩[A374109(n+1), A014528(n)]`
-/

namespace A374047.P971507217842196954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014528 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P971507217842196954

namespace A374047

/-- `∩[A374109(n+1), A014528(n)]` -/
def P971507217842196954.Spec : Prop :=
  ∀ n, (P971507217842196954.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P11071986624230475665

`∩[A374115(n+1), A014528(n)]`
-/

namespace A374047.P11071986624230475665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014528 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P11071986624230475665

namespace A374047

/-- `∩[A374115(n+1), A014528(n)]` -/
def P11071986624230475665.Spec : Prop :=
  ∀ n, (P11071986624230475665.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P2477545439286009111

`∩[A042968(n+1), A374109(n+1)]`
-/

namespace A374047.P2477545439286009111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P2477545439286009111

namespace A374047

/-- `∩[A042968(n+1), A374109(n+1)]` -/
def P2477545439286009111.Spec : Prop :=
  ∀ n, (P2477545439286009111.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P2347575733548773580

`∩[A042968(n+1), A374115(n+1)]`
-/

namespace A374047.P2347575733548773580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A374047.P2347575733548773580

namespace A374047

/-- `∩[A042968(n+1), A374115(n+1)]` -/
def P2347575733548773580.Spec : Prop :=
  ∀ n, (P2347575733548773580.a n : ℤ) = A374047 (n + 1)

end A374047

/-! ## A374047.P13796280082949389852

`eq[1, A076826(A374116(n))]`
-/

namespace A374047.P13796280082949389852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076826 (A374116 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374047.P13796280082949389852

namespace A374047

/-- `eq[1, A076826(A374116(n))]` -/
def P13796280082949389852.Spec : Prop :=
  ∀ n, (P13796280082949389852.a n : ℤ) = A374047 (n + 1)

end A374047

/-!
# A374048: a(n) = 1 if A328846(n) is even, otherwise 0, where A328846 is the second Fibonacci based variant of arithmetic derivative.

The programs for A374048, there is no canonical definition to state claims against.
-/

/-! ## A374048.P10126153202445128053

`A059841(A328846(n))`
-/

namespace A374048.P10126153202445128053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A328846 n).toNat

end

end A374048.P10126153202445128053

/-! ## A374048.P1370271434004191902

`char[A374049(1+n)]`
-/

namespace A374048.P1370271434004191902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374049 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A374048.P1370271434004191902

/-! ## A374048.P10203047204603776522

`char[comp[A374050(1+n)]]`
-/

namespace A374048.P10203047204603776522
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374050 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A374048.P10203047204603776522

/-! ## A374048.P11540326966319177668

`1-char[A374050(n+1)]`
-/

namespace A374048.P11540326966319177668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374050 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A374048.P11540326966319177668

/-! ## A374048.P12526329236631224498

`col(gcd(2, A328846(n)))`
-/

namespace A374048.P12526329236631224498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.gcd 2 (A328846 n))

end

end A374048.P12526329236631224498

/-! ## A374048.P588404528105118248

`A374036(2*A328846(n))`
-/

namespace A374048.P588404528105118248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374036 (2 * A328846 n).toNat

end

end A374048.P588404528105118248

/-! ## A374048.P3532296924255556281

`A374045(2*A328846(n))`
-/

namespace A374048.P3532296924255556281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374045 (2 * A328846 n).toNat

end

end A374048.P3532296924255556281

/-!
# A374049: Numbers k for which A328846(k) is even, where A328846 is the second Fibonacci based variant of arithmetic derivative.

The programs for A374049, there is no canonical definition to state claims against.
-/

/-! ## A374049.P11068232302072293199

`lt[0, A374048(n)]`
-/

namespace A374049.P11068232302072293199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374048 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A374049.P11068232302072293199

/-! ## A374049.P16480286453498493376

`comp[A374050(1+n)]`
-/

namespace A374049.P16480286453498493376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374050 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374049.P16480286453498493376

/-! ## A374049.P15689244784552675452

`eq[1, (n+A374048(3*n))%2]`
-/

namespace A374049.P15689244784552675452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) + A374048 (3 * n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374049.P15689244784552675452

/-! ## A374049.P7511310048222774411

`eq[1, (A328846(n)+1)%2]`
-/

namespace A374049.P7511310048222774411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328846 n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374049.P7511310048222774411

/-! ## A374049.P466617097072687397

`record[(n*A374048(n))%A129508(n+5)]`
-/

namespace A374049.P466617097072687397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A374048 n) (A129508 (n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A374049.P466617097072687397

/-! ## A374049.P14740898848954930471

`filter[A323048(n+1), A374048(#)]`
-/

namespace A374049.P14740898848954930471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374048 (f1 j).toNat = 1) n)

end

end A374049.P14740898848954930471

/-! ## A374049.P9131521743153208135

`filter[A118759(n), A374048(#)]`
-/

namespace A374049.P9131521743153208135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374048 (f1 j).toNat = 1) n)

end

end A374049.P9131521743153208135

/-! ## A374049.P8406815442556497322

`filter[A123068(n+1), A374048(#)]`
-/

namespace A374049.P8406815442556497322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374048 (f1 j).toNat = 1) n)

end

end A374049.P8406815442556497322

/-!
# A374050: Numbers k for which A328846(k) is odd, where A328846 is the second Fibonacci based variant of arithmetic derivative.

The programs for A374050, there is no canonical definition to state claims against.
-/

/-! ## A374050.P7940920922063398394

`eq[0, A374048(n)]`
-/

namespace A374050.P7940920922063398394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374048 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A374050.P7940920922063398394

/-! ## A374050.P7338736673434525019

`comp[(n+1)*A374048(n+1)]`
-/

namespace A374050.P7338736673434525019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A374048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374050.P7338736673434525019

/-! ## A374050.P15559300924540912877

`comp[A374049(1+n)]`
-/

namespace A374050.P15559300924540912877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374049 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A374050.P15559300924540912877

/-! ## A374050.P11153575054420122479

`lt[A374048(A028310(n)), 1]`
-/

namespace A374050.P11153575054420122479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374048 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374050.P11153575054420122479

/-! ## A374050.P18432759963129459985

`lt[A374048(n), A000035(n)]`
-/

namespace A374050.P18432759963129459985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374048 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A374050.P18432759963129459985

/-!
# A374051: a(n) = 1 if A113177(n) is a multiple of 3, otherwise 0, where A113177 is fully additive with a(p) = Fibonacci(p).

The programs for A374051, the canonical program `A374051.P9794685458256321051` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374051 has offset 1).

The definition of A374051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374051.P9181142966494840607

`Δ[fp[A374052(n+1)]]`
-/

namespace A374051.P9181142966494840607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374052 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A374051.P9181142966494840607

namespace A374051

/-- `Δ[fp[A374052(n+1)]]` -/
def P9181142966494840607.Spec : Prop :=
  ∀ n, P9181142966494840607.a n = A374051 (n + 1)

end A374051

/-! ## A374051.P9794685458256321051

`floor((2+A374124(n+1))%3/2)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A374051

/-- `floor((2+A374124(n+1))%3/2)` -/
def P9794685458256321051.Spec : Prop :=
  ∀ n, P9794685458256321051.a n = A374051 (n + 1)

theorem P9794685458256321051.correct : P9794685458256321051.Spec := by
  intro n
  simp only [A374051, Nat.add_sub_cancel]

end A374051

/-! ## A374051.P13055071790327395951

`A079978(A374124(1+n))`
-/

namespace A374051.P13055071790327395951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A374124 (1 + n)).toNat

end

end A374051.P13055071790327395951

namespace A374051

/-- `A079978(A374124(1+n))` -/
def P13055071790327395951.Spec : Prop :=
  ∀ n, P13055071790327395951.a n = A374051 (n + 1)

end A374051

/-! ## A374051.P15225807665805792539

`A374110(A305548(1+n))`
-/

namespace A374051.P15225807665805792539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374110 (A305548 (1 + n)).toNat

end

end A374051.P15225807665805792539

namespace A374051

/-- `A374110(A305548(1+n))` -/
def P15225807665805792539.Spec : Prop :=
  ∀ n, P15225807665805792539.a n = A374051 (n + 1)

end A374051

/-! ## A374051.P10952900075708552773

`A374110(A044102(n+1))`
-/

namespace A374051.P10952900075708552773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374110 (A044102 (n + 1)).toNat

end

end A374051.P10952900075708552773

namespace A374051

/-- `A374110(A044102(n+1))` -/
def P10952900075708552773.Spec : Prop :=
  ∀ n, P10952900075708552773.a n = A374051 (n + 1)

end A374051

/-! ## A374051.P13133413757313790159

`A051626(gcd(A070021(n+1), A113177(n+1)))`
-/

namespace A374051.P13133413757313790159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051626 (Int.gcd (A070021 (n + 1)) (A113177 (n + 1)))

end

end A374051.P13133413757313790159

namespace A374051

/-- `A051626(gcd(A070021(n+1), A113177(n+1)))` -/
def P13133413757313790159.Spec : Prop :=
  ∀ n, P13133413757313790159.a n = A374051 (n + 1)

end A374051

/-! ## A374051.P7929223610544710515

`A374110(A016910(n+1))`
-/

namespace A374051.P7929223610544710515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374110 (A016910 (n + 1)).toNat

end

end A374051.P7929223610544710515

namespace A374051

/-- `A374110(A016910(n+1))` -/
def P7929223610544710515.Spec : Prop :=
  ∀ n, P7929223610544710515.a n = A374051 (n + 1)

end A374051

/-!
# A374052: Numbers k for which A113177(k) is a multiple of 3, where A113177 is fully additive with a(p) = Fibonacci(p).

The programs for A374052, the canonical program `A374052.P16324426234516621321` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374052 has offset 1).

The definition of A374052 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374052.P16324426234516621321

`lt[0, A374051(n+1)]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A374052

/-- `lt[0, A374051(n+1)]+1` -/
def P16324426234516621321.Spec : Prop :=
  ∀ n, (P16324426234516621321.a n : ℤ) = A374052 (n + 1)

theorem P16324426234516621321.correct : P16324426234516621321.Spec := by
  intro n
  simp only [A374052, Nat.add_sub_cancel]

end A374052

/-! ## A374052.P17257217634146425291

`eq[1, A374051(1+n)]+1`
-/

namespace A374052.P17257217634146425291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374051 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A374052.P17257217634146425291

namespace A374052

/-- `eq[1, A374051(1+n)]+1` -/
def P17257217634146425291.Spec : Prop :=
  ∀ n, (P17257217634146425291.a n : ℤ) = A374052 (n + 1)

end A374052

/-! ## A374052.P7297597996091650361

`filter[A305811(n+1), A374051(#)]`
-/

namespace A374052.P7297597996091650361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P7297597996091650361

namespace A374052

/-- `filter[A305811(n+1), A374051(#)]` -/
def P7297597996091650361.Spec : Prop :=
  ∀ n, P7297597996091650361.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P9572554383038396489

`filter[A324400(n+1), A374051(#)]`
-/

namespace A374052.P9572554383038396489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P9572554383038396489

namespace A374052

/-- `filter[A324400(n+1), A374051(#)]` -/
def P9572554383038396489.Spec : Prop :=
  ∀ n, P9572554383038396489.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P15858619018955362550

`filter[A379053(n+1), A374051(#)]`
-/

namespace A374052.P15858619018955362550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P15858619018955362550

namespace A374052

/-- `filter[A379053(n+1), A374051(#)]` -/
def P15858619018955362550.Spec : Prop :=
  ∀ n, P15858619018955362550.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P11778096557820198786

`record[A000027(n+1)*A374051(n+1)]`
-/

namespace A374052.P11778096557820198786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A374051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A374052.P11778096557820198786

namespace A374052

/-- `record[A000027(n+1)*A374051(n+1)]` -/
def P11778096557820198786.Spec : Prop :=
  ∀ n, P11778096557820198786.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P16094543420309342667

`filter[A018252(n+1), A374051(#)]`
-/

namespace A374052.P16094543420309342667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P16094543420309342667

namespace A374052

/-- `filter[A018252(n+1), A374051(#)]` -/
def P16094543420309342667.Spec : Prop :=
  ∀ n, P16094543420309342667.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P4508058988791046871

`filter[A141468(n+2), A374051(#)]`
-/

namespace A374052.P4508058988791046871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P4508058988791046871

namespace A374052

/-- `filter[A141468(n+2), A374051(#)]` -/
def P4508058988791046871.Spec : Prop :=
  ∀ n, P4508058988791046871.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P15047784548260714402

`filter[A222307(2*n+1), A374051(#)]`
-/

namespace A374052.P15047784548260714402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P15047784548260714402

namespace A374052

/-- `filter[A222307(2*n+1), A374051(#)]` -/
def P15047784548260714402.Spec : Prop :=
  ∀ n, P15047784548260714402.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P5552584128162462208

`filter[A101513(n+1), A374051(#)]`
-/

namespace A374052.P5552584128162462208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P5552584128162462208

namespace A374052

/-- `filter[A101513(n+1), A374051(#)]` -/
def P5552584128162462208.Spec : Prop :=
  ∀ n, P5552584128162462208.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P7915647463711351628

`filter[A056653(n+1), A374051(#)]`
-/

namespace A374052.P7915647463711351628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P7915647463711351628

namespace A374052

/-- `filter[A056653(n+1), A374051(#)]` -/
def P7915647463711351628.Spec : Prop :=
  ∀ n, P7915647463711351628.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P3669165817000097231

`filter[A065090(n+1), A374051(#)]`
-/

namespace A374052.P3669165817000097231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P3669165817000097231

namespace A374052

/-- `filter[A065090(n+1), A374051(#)]` -/
def P3669165817000097231.Spec : Prop :=
  ∀ n, P3669165817000097231.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P14309957521555527737

`filter[A171581(n+1), A374051(#)]`
-/

namespace A374052.P14309957521555527737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P14309957521555527737

namespace A374052

/-- `filter[A171581(n+1), A374051(#)]` -/
def P14309957521555527737.Spec : Prop :=
  ∀ n, P14309957521555527737.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P8244641909296539615

`filter[A338924(n+1), A374051(#)]`
-/

namespace A374052.P8244641909296539615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P8244641909296539615

namespace A374052

/-- `filter[A338924(n+1), A374051(#)]` -/
def P8244641909296539615.Spec : Prop :=
  ∀ n, P8244641909296539615.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P15066850188145712451

`filter[A173905(n+2), A374051(#)]`
-/

namespace A374052.P15066850188145712451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P15066850188145712451

namespace A374052

/-- `filter[A173905(n+2), A374051(#)]` -/
def P15066850188145712451.Spec : Prop :=
  ∀ n, P15066850188145712451.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P8988258677537543948

`filter[A073900(n+1), A374051(#)]`
-/

namespace A374052.P8988258677537543948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P8988258677537543948

namespace A374052

/-- `filter[A073900(n+1), A374051(#)]` -/
def P8988258677537543948.Spec : Prop :=
  ∀ n, P8988258677537543948.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P10768445253911295123

`filter[A073899(n+1), A374051(#)]`
-/

namespace A374052.P10768445253911295123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P10768445253911295123

namespace A374052

/-- `filter[A073899(n+1), A374051(#)]` -/
def P10768445253911295123.Spec : Prop :=
  ∀ n, P10768445253911295123.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P4528598177322533135

`filter[A121543(n+1), A374051(#)]`
-/

namespace A374052.P4528598177322533135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P4528598177322533135

namespace A374052

/-- `filter[A121543(n+1), A374051(#)]` -/
def P4528598177322533135.Spec : Prop :=
  ∀ n, P4528598177322533135.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P18432763650164669965

`filter[A089088(n), A374051(#)]`
-/

namespace A374052.P18432763650164669965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P18432763650164669965

namespace A374052

/-- `filter[A089088(n), A374051(#)]` -/
def P18432763650164669965.Spec : Prop :=
  ∀ n, P18432763650164669965.a n = A374052 (n + 1)

end A374052

/-! ## A374052.P10070844853875228444

`filter[A045762(n+2), A374051(#)]`
-/

namespace A374052.P10070844853875228444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045762 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374051 (f1 j).toNat = 1) n)

end

end A374052.P10070844853875228444

namespace A374052

/-- `filter[A045762(n+2), A374051(#)]` -/
def P10070844853875228444.Spec : Prop :=
  ∀ n, P10070844853875228444.a n = A374052 (n + 1)

end A374052

/-!
# A374054: a(n) = max_{i=0..n} S_3(i) + S_3(n-i) where S_3(x) = A053735(x) is the base-3 digit sum of x.

The programs for A374054, the canonical program `A374054.P11266633794218928703` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374054 has offset 0).

The definition of A374054 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374054.P11266633794218928703

`A062153(n+1)+A061282(A260316(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A374054

/-- `A062153(n+1)+A061282(A260316(n+1))` -/
def P11266633794218928703.Spec : Prop :=
  ∀ n, P11266633794218928703.a n = A374054 n

theorem P11266633794218928703.correct : P11266633794218928703.Spec := by
  intro n
  simp only [A374054]

end A374054

/-!
# A374055: a(1)=1, a(2)=4, and thereafter a(n) = a(n-2) + k * a(n-1), with minimal k >= 1 such that a(n) is not prime.

The programs for A374055, there is no canonical definition to state claims against.
-/

/-! ## A374055.P11758011479594829697

`filter[A120760(n+2), A005171(#)]`
-/

namespace A374055.P11758011479594829697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120760 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A374055.P11758011479594829697

/-! ## A374055.P970504747041250339

`A128836(n+1)+A059252(A000901(n+1))`
-/

namespace A374055.P970504747041250339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128836 (n + 1) + A059252 (A000901 (n + 1)).toNat

end

end A374055.P970504747041250339

/-!
# A374058: Expansion of Product_{k>=1} (1 - x^(3*k-2)) * (1 - x^(3*k)).

The programs for A374058, there is no canonical definition to state claims against.
-/

/-! ## A374058.P6117658542887802276

`∑{#}[n, A010815(#)*A035386(n-#)]`
-/

namespace A374058.P6117658542887802276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010815 k * A035386 (n - k)

end

end A374058.P6117658542887802276

/-! ## A374058.P18215710106500050988

`A008683(A240513(n+1)-A269153(n))`
-/

namespace A374058.P18215710106500050988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A240513 (n + 1) - A269153 n).toNat

end

end A374058.P18215710106500050988

/-! ## A374058.P8729316366040596996

`A008683(A118676(n+1)+A114523(n))`
-/

namespace A374058.P8729316366040596996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A118676 (n + 1) + A114523 n).toNat

end

end A374058.P8729316366040596996

/-! ## A374058.P5875929626012667426

`A001468(A296302(n+1))-A001468(n)`
-/

namespace A374058.P5875929626012667426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (A296302 (n + 1)).toNat - A001468 n

end

end A374058.P5875929626012667426

/-! ## A374058.P7752378288829352792

`A110161(A215334(n))`
-/

namespace A374058.P7752378288829352792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110161 (A215334 n).toNat

end

end A374058.P7752378288829352792

/-!
# A374059: a(n) is the smallest integer k such that k*x*y*z = (x + k) * (y + k) * (z + k), 0 < x <= y <= z has exactly n integer solutions.

The programs for A374059, there is no canonical definition to state claims against.
-/

/-! ## A374059.P17897887599073576183

`fo[A375787(n+1)]+1`
-/

namespace A374059.P17897887599073576183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375787 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A374059.P17897887599073576183

/-!
# A374060: Expansion of Product_{k>=1} (1 - x^(3*k-1)) * (1 - x^(3*k)).

The programs for A374060, there is no canonical definition to state claims against.
-/

/-! ## A374060.P11290567256449166260

`∑{#}[n, A010815(#)*A035382(n-#)]`
-/

namespace A374060.P11290567256449166260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010815 k * A035382 (n - k)

end

end A374060.P11290567256449166260

/-! ## A374060.P3258586079155535760

`A008683(A281284(n)+A065339(n+2))`
-/

namespace A374060.P3258586079155535760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A281284 n + A065339 (n + 2)).toNat

end

end A374060.P3258586079155535760

/-! ## A374060.P16560955856384317194

`A193056(A016742(3*n+4)-A000203(2*(n+2)))`
-/

namespace A374060.P16560955856384317194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193056 (A016742 (3 * n + 4) - A000203 (2 * (n + 2))).toNat

end

end A374060.P16560955856384317194

/-! ## A374060.P7206735334667393072

`A030203(4*A001157(3*n+1))`
-/

namespace A374060.P7206735334667393072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030203 (4 * A001157 (3 * n + 1)).toNat

end

end A374060.P7206735334667393072

/-! ## A374060.P3785615629524402724

`A285277(A209658(n+1))-A335617(n)`
-/

namespace A374060.P3785615629524402724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285277 (A209658 (n + 1)).toNat - A335617 n

end

end A374060.P3785615629524402724

/-!
# A374061: Number of solutions to a^2 + n = 2 * b^2 with 0 < a < b.

The programs for A374061, the canonical program `A374061.P5382329912682957195` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374061 has offset 1).

The definition of A374061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374061.P5382329912682957195

`floor(A035185(1+n)/2)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A374061

/-- `floor(A035185(1+n)/2)` -/
def P5382329912682957195.Spec : Prop :=
  ∀ n, P5382329912682957195.a n = A374061 (n + 1)

theorem P5382329912682957195.correct : P5382329912682957195.Spec := by
  intro n
  simp only [A374061, Nat.add_sub_cancel]

end A374061

/-! ## A374061.P11082887458785496688

`floor(abs(A259829(n+1))/2)`
-/

namespace A374061.P11082887458785496688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|A259829 (n + 1)| : ℚ) / 2⌋

end

end A374061.P11082887458785496688

namespace A374061

/-- `floor(abs(A259829(n+1))/2)` -/
def P11082887458785496688.Spec : Prop :=
  ∀ n, P11082887458785496688.a n = A374061 (n + 1)

end A374061

/-! ## A374061.P5891786428754789094

`ceil((A035185(n+1)-1)/2)`
-/

namespace A374061.P5891786428754789094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035185 (n + 1) - 1 : ℚ) / 2⌉

end

end A374061.P5891786428754789094

namespace A374061

/-- `ceil((A035185(n+1)-1)/2)` -/
def P5891786428754789094.Spec : Prop :=
  ∀ n, P5891786428754789094.a n = A374061 (n + 1)

end A374061

/-! ## A374061.P11588206164062083223

`and(-2, abs(A259829(1+n)))/2`
-/

namespace A374061.P11588206164062083223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-2) |A259829 (1 + n)| : ℚ) / 2

end

end A374061.P11588206164062083223

namespace A374061

/-- `and(-2, abs(A259829(1+n)))/2` -/
def P11588206164062083223.Spec : Prop :=
  ∀ n, P11588206164062083223.a n = (A374061 (n + 1) : ℚ)

end A374061

/-! ## A374061.P10396399888168950736

`A363037(n+1)-A216282(n+1)`
-/

namespace A374061.P10396399888168950736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363037 (n + 1) - A216282 (n + 1)

end

end A374061.P10396399888168950736

namespace A374061

/-- `A363037(n+1)-A216282(n+1)` -/
def P10396399888168950736.Spec : Prop :=
  ∀ n, P10396399888168950736.a n = A374061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10396399888168950736.correct : P10396399888168950736.Spec := by
  intro n
  simp only [A374061, Nat.add_sub_cancel, A374061.P10396399888168950736.a, A374061.P5382329912682957195.a, A035185, A035185.P8037574016802671635.a, A216282, A216282.P5463168406655024554.a, A363037, A363037.P17593486041959232839.a, A188169, A188169.P3739500345009599023.f1, A188169.P3739500345009599023.a, A188171, A188171.P17289095504074848112.a, A364032, A364032.P15572008137104778974.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A002654, A002654.P11574922253888480122.a, A188170, A188170.P7143844993511574485.f1, A188170.P7143844993511574485.a, A253513, A253513.P7768194327896133816.a, A001826, A001826.P1518250824516108745.a, A121262, A121262.P5808261376347758400.a, A122046, A122046.P14111764381793131601.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A374061

/-! ## A374061.P10736774650389390011

`A216278(n+1)-A364032(n+1)`
-/

namespace A374061.P10736774650389390011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216278 (n + 1) - A364032 (n + 1)

end

end A374061.P10736774650389390011

namespace A374061

/-- `A216278(n+1)-A364032(n+1)` -/
def P10736774650389390011.Spec : Prop :=
  ∀ n, P10736774650389390011.a n = A374061 (n + 1)

end A374061

/-! ## A374061.P611245947229388531

`∑{d}[n+1, A053866(#)*A330174((n+1)/#)]`
-/

namespace A374061.P611245947229388531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053866 d * A330174 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A374061.P611245947229388531

namespace A374061

/-- `∑{d}[n+1, A053866(#)*A330174((n+1)/#)]` -/
def P611245947229388531.Spec : Prop :=
  ∀ n, P611245947229388531.a n = A374061 (n + 1)

end A374061

/-! ## A374061.P11655003302249610321

`∑{d}[n+1, A166698(#)*A331671((n+1)/#)]`
-/

namespace A374061.P11655003302249610321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A166698 d * A331671 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A374061.P11655003302249610321

namespace A374061

/-- `∑{d}[n+1, A166698(#)*A331671((n+1)/#)]` -/
def P11655003302249610321.Spec : Prop :=
  ∀ n, P11655003302249610321.a n = A374061 (n + 1)

end A374061

/-! ## A374061.P7779811872103264429

`A004526(A035185(n+1)+n+n)-n`
-/

namespace A374061.P7779811872103264429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A035185 (n + 1) + (n : ℤ) + (n : ℤ)).toNat - (n : ℤ)

end

end A374061.P7779811872103264429

namespace A374061

/-- `A004526(A035185(n+1)+n+n)-n` -/
def P7779811872103264429.Spec : Prop :=
  ∀ n, P7779811872103264429.a n = A374061 (n + 1)

end A374061

/-!
# A374064: Expansion of Product_{k>=1} 1 / (1 + x^(3*k-1)).

The programs for A374064, there is no canonical definition to state claims against.
-/

/-! ## A374064.P4642415168116018533

`∑{#}[n, A081362(#)*A132463(n-#)]`
-/

namespace A374064.P4642415168116018533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A081362 k * A132463 (n - k)

end

end A374064.P4642415168116018533

/-! ## A374064.P14892128369379561048

`∑{#}[n, A109389(#)*A261612(n-#)]`
-/

namespace A374064.P14892128369379561048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A109389 k * A261612 (n - k)

end

end A374064.P14892128369379561048

/-! ## A374064.P1635301733767923088

`A049347(A183688(2*n+3)-A001743(n+1))`
-/

namespace A374064.P1635301733767923088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A183688 (2 * n + 3) - A001743 (n + 1)).toNat

end

end A374064.P1635301733767923088

/-!
# A374065: Expansion of Product_{k>=1} 1 / (1 + x^(3*k-2)).

The programs for A374065, there is no canonical definition to state claims against.
-/

/-! ## A374065.P15926621265343832006

`∑{#}[n, A081362(#)*A132462(n-#)]`
-/

namespace A374065.P15926621265343832006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A081362 k * A132462 (n - k)

end

end A374065.P15926621265343832006

/-! ## A374065.P17289321829073627264

`∑{#}[n, A109389(#)*A262928(n-#)]`
-/

namespace A374065.P17289321829073627264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A109389 k * A262928 (n - k)

end

end A374065.P17289321829073627264

/-! ## A374065.P16262457623673520004

`A055641(A037270(n))-A039999(n+4)`
-/

namespace A374065.P16262457623673520004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A037270 n).toNat - A039999 (n + 4)

end

end A374065.P16262457623673520004

/-! ## A374065.P7929385431062558908

`A109389(n+4)-A240328(A331976(n+1))`
-/

namespace A374065.P7929385431062558908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109389 (n + 4) - A240328 (A331976 (n + 1)).toNat

end

end A374065.P7929385431062558908

/-! ## A374065.P6695362722963080973

`Δ[A065828(n+1)-A065828(A099419(n+1))]`
-/

namespace A374065.P6695362722963080973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065828 (n + 1) - A065828 (A099419 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A374065.P6695362722963080973

/-!
# A374066: a(n) is the number of terms in the trajectory when the map x -> A067240(x) is iterated, starting from x = n until x = 0.

The programs for A374066, there is no canonical definition to state claims against.
-/

/-! ## A374066.P7994085316657025734

`a(A067240(1+n)-1)+1` with `a(0)=2`
-/

namespace A374066.P7994085316657025734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A067240 (1 + n) - 1).toNat + 1

end

end A374066.P7994085316657025734

/-! ## A374066.P8889897827521894014

`A067340(a(A067240(1+n)-1))` with `a(0)=2`
-/

namespace A374066.P8889897827521894014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A067340 (a (A067240 (1 + n) - 1).toNat).toNat

end

end A374066.P8889897827521894014

/-! ## A374066.P1090078499161814847

`A358552(∑[A358560(n)])+1`
-/

namespace A374066.P1090078499161814847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A374066.P1090078499161814847

/-! ## A374066.P13874341266207288403

`A358372(A323505(n+1)+A193095(n))`
-/

namespace A374066.P13874341266207288403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358372 (A323505 (n + 1) + A193095 n).toNat

end

end A374066.P13874341266207288403

/-! ## A374066.P8840046596781015277

`A084558(lcm(A141214(2*n), A347461(n)))`
-/

namespace A374066.P8840046596781015277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084558 (Int.lcm (A141214 (2 * n)) (A347461 n))

end

end A374066.P8840046596781015277

/-!
# A374067: a(n) is the permanent of the symmetric Toeplitz matrix of order n whose element (i,j) equals the |i-j|-th prime or 1 if i = j.

The programs for A374067, there is no canonical definition to state claims against.
-/

/-! ## A374067.P2276004759096783920

`A191795(A323723(n))`
-/

namespace A374067.P2276004759096783920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191795 (A323723 n).toNat

end

end A374067.P2276004759096783920

/-!
# A374068: a(n) is the permanent of the symmetric Toeplitz matrix of order n whose element (i,j) equals the |i-j|-th prime or 0 if i = j.

The programs for A374068, there is no canonical definition to state claims against.
-/

/-! ## A374068.P9369134690769961203

`A294532(n)²%A326951(n)`
-/

namespace A374068.P9369134690769961203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A294532 n ^ 2) (A326951 n)

end

end A374068.P9369134690769961203

/-!
# A374071: a(n) is the permanent of the Toeplitz matrix of order n whose element (i,j) equals the (i-j)-th composite number if i > j, (j-i)-th prime number if i < j, or 1 if i = j.

The programs for A374071, there is no canonical definition to state claims against.
-/

/-! ## A374071.P15593345560469190297

`A034460(A020767(n))+1`
-/

namespace A374071.P15593345560469190297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034460 (A020767 n).toNat + 1

end

end A374071.P15593345560469190297

/-!
# A374072: Integers of the form x!*y!/(x! + y!) where x, y are positive integers.

The programs for A374072, there is no canonical definition to state claims against.
-/

/-! ## A374072.P4734492057265133489

`A036013(2*n*a(n-1)+7+n)-n` with `a(0)=1`
-/

namespace A374072.P4734492057265133489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A036013 ((2 * n : ℤ) * a (n - 1) + 7 + (n : ℤ)).toNat - (n : ℤ)

end

end A374072.P4734492057265133489

/-! ## A374072.P2787804713769942485

`A226651(A048134(n+1))`
-/

namespace A374072.P2787804713769942485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226651 (A048134 (n + 1)).toNat

end

end A374072.P2787804713769942485

/-!
# A374073: Number of connected chainmails with n unlabeled elements.

The programs for A374073, there is no canonical definition to state claims against.
-/

/-! ## A374073.P1598821136562581502

`A071949(n)+A071940(A001930(n))`
-/

namespace A374073.P1598821136562581502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071949 n + A071940 (A001930 n).toNat

end

end A374073.P1598821136562581502

/-! ## A374073.P4371888104666485035

`A159603(n)-A067168(A046092(n))`
-/

namespace A374073.P4371888104666485035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159603 n - A067168 ((A046092 n).toNat + 10)

end

end A374073.P4371888104666485035

/-! ## A374073.P6336904583748080876

`A371632(A059921(n+1)+A052780(n))`
-/

namespace A374073.P6336904583748080876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371632 (A059921 (n + 1) + A052780 n).toNat

end

end A374073.P6336904583748080876

/-!
# A374074: Odd composite numbers k sorted by k/2^(bigomega(k) - 1).

The programs for A374074, there is no canonical definition to state claims against.
-/

/-! ## A374074.P16054158154283132725

`filter[A122943(1+n), A066247(#)]`
-/

namespace A374074.P16054158154283132725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122943 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A374074.P16054158154283132725

/-! ## A374074.P8828249337917628934

`filter[A122943(1+n), A202238(#)]`
-/

namespace A374074.P8828249337917628934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122943 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A374074.P8828249337917628934

/-! ## A374074.P6811448394913657269

`filter[A122943(1+n), A323162(#)]`
-/

namespace A374074.P6811448394913657269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122943 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A374074.P6811448394913657269

/-! ## A374074.P7996612487566741818

`filter[A122943(n+2), A005171(#)]`
-/

namespace A374074.P7996612487566741818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122943 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A374074.P7996612487566741818

/-! ## A374074.P15563298980159951488

`filter[A122943(n+2), A292438(#)]`
-/

namespace A374074.P15563298980159951488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122943 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A374074.P15563298980159951488

/-!
# A374076: Expansion of Product_{k>=1} 1 / (1 + x^(5*k-1)).

The programs for A374076, there is no canonical definition to state claims against.
-/

/-! ## A374076.P10971594511043907269

`A324672(A285340(n))`
-/

namespace A374076.P10971594511043907269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 (A285340 n).toNat

end

end A374076.P10971594511043907269

/-! ## A374076.P5381557657031166410

`A033999(A001630(n))*A109700(n)`
-/

namespace A374076.P5381557657031166410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A001630 n).toNat * A109700 n

end

end A374076.P5381557657031166410

/-! ## A374076.P14780767946719454097

`A014017(n)-A014017(A006886(n+1))`
-/

namespace A374076.P14780767946719454097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 n - A014017 (A006886 (n + 1)).toNat

end

end A374076.P14780767946719454097

/-! ## A374076.P5975443974665032942

`A005614(n)-A286665(A035470(n+1))`
-/

namespace A374076.P5975443974665032942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n - A286665 (A035470 (n + 1)).toNat

end

end A374076.P5975443974665032942

/-! ## A374076.P10105517509542796124

`A324672(A265831(n))`
-/

namespace A374076.P10105517509542796124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 (A265831 n).toNat

end

end A374076.P10105517509542796124

/-!
# A374077: Expansion of Product_{k>=1} 1 / (1 + x^(5*k-2)).

The programs for A374077, there is no canonical definition to state claims against.
-/

/-! ## A374077.P6359104384369029400

`(-A109699(n))^A010049(n)`
-/

namespace A374077.P6359104384369029400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-A109699 n : ℚ) ^ (A010049 n : ℤ)

end

end A374077.P6359104384369029400

/-! ## A374077.P6189806155582890471

`A372728(A326156(n)+A270613(n+1))`
-/

namespace A374077.P6189806155582890471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372728 (A326156 n + A270613 (n + 1)).toNat

end

end A374077.P6189806155582890471

/-! ## A374077.P8403595848390692420

`A244895(A265832(n)²)`
-/

namespace A374077.P8403595848390692420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244895 (A265832 n ^ 2).toNat

end

end A374077.P8403595848390692420

/-! ## A374077.P7225479382819302839

`A346688(A265832(n)²)`
-/

namespace A374077.P7225479382819302839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346688 (A265832 n ^ 2).toNat

end

end A374077.P7225479382819302839

/-!
# A374078: Expansion of Product_{k>=1} 1 / (1 + x^(5*k-3)).

The programs for A374078, there is no canonical definition to state claims against.
-/

/-! ## A374078.P18316528380846487610

`A056594(A107070(n+1)-A381635(n+1))`
-/

namespace A374078.P18316528380846487610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A107070 (n + 1) - A381635 (n + 1)).toNat

end

end A374078.P18316528380846487610

/-! ## A374078.P9218765068300877550

`A011639(2*(n+1))-A240328(A332358(n+1))`
-/

namespace A374078.P9218765068300877550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011639 (2 * (n + 1)) - A240328 (A332358 (n + 1)).toNat

end

end A374078.P9218765068300877550

/-!
# A374080: Expansion of Product_{k>=1} (1 - x^(4*k-1)) * (1 - x^(4*k)).

The programs for A374080, there is no canonical definition to state claims against.
-/

/-! ## A374080.P6896789167445849310

`A388072(A010051(2*n+1)+A000048(n+1))`
-/

namespace A374080.P6896789167445849310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388072 (A010051 (2 * n + 1) + A000048 (n + 1)).toNat

end

end A374080.P6896789167445849310

/-! ## A374080.P12422537345061570558

`A322829(A128401(n+1)+A038208(2*n+3))`
-/

namespace A374080.P12422537345061570558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 (A128401 (n + 1) + A038208 (2 * n + 3)).toNat

end

end A374080.P12422537345061570558

/-! ## A374080.P8715397478470672612

`A163539(A095342(n+1)+A001221(3*(n+1)))`
-/

namespace A374080.P8715397478470672612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163539 (A095342 (n + 1) + A001221 (3 * (n + 1))).toNat

end

end A374080.P8715397478470672612

/-!
# A374081: Expansion of Product_{k>=1} (1 - x^(4*k-3)) * (1 - x^(4*k)).

The programs for A374081, there is no canonical definition to state claims against.
-/

/-! ## A374081.P15499383468378871208

`(A353619(3*(n+1))-A239667(A038702(n+5)+1))%2`
-/

namespace A374081.P15499383468378871208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A353619 (3 * (n + 1)) - A239667 (A038702 (n + 5) + 1).toNat) 2

end

end A374081.P15499383468378871208

/-! ## A374081.P7420120630536885250

`A008683(A216345(n+1)^A333381(n))`
-/

namespace A374081.P7420120630536885250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (SequenceMachineLib.roundAway ((A216345 (n + 1) : ℚ) ^ (A333381 n : ℤ))).toNat

end

end A374081.P7420120630536885250

/-! ## A374081.P14688943609353489206

`A073445(A376681(n+1)+A073783(n+1))`
-/

namespace A374081.P14688943609353489206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073445 (A376681 (n + 1) + A073783 (n + 1)).toNat

end

end A374081.P14688943609353489206

/-! ## A374081.P3613086873773631544

`A209229(A115597(2*n+5))-A209229(n)`
-/

namespace A374081.P3613086873773631544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A115597 (2 * n + 5)).toNat - A209229 n

end

end A374081.P3613086873773631544

/-! ## A374081.P3991705172517345936

`A016270(A333394(n))`
-/

namespace A374081.P3991705172517345936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016270 (A333394 n).toNat

end

end A374081.P3991705172517345936

/-!
# A374082: Numbers k such that every prime dividing k also divides A114707(k-1).

The programs for A374082, there is no canonical definition to state claims against.
-/

/-! ## A374082.P16689164072043446479

`lt[A114708(A261143(n)+n-1), 1]`
-/

namespace A374082.P16689164072043446479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114708 (A261143 n + ((n : ℤ) - 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A374082.P16689164072043446479

/-!
# A374083: Vertical moments of inertia of a unit lozenge tiling of the hexagon with side lengths n (see references for exact configuration).

The programs for A374083, the canonical program `A374083.P15754585756088124734` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374083 has offset 1).

The definition of A374083 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A374083.P16990669078100285126

`(7*(n+1)^4-(n+1)²)/6`
-/

namespace A374083.P16990669078100285126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * (n + 1) ^ 4 : ℤ) - ((n + 1) ^ 2 : ℤ) : ℚ) / 6

end

end A374083.P16990669078100285126

namespace A374083

/-- `(7*(n+1)^4-(n+1)²)/6` -/
def P16990669078100285126.Spec : Prop :=
  ∀ n, P16990669078100285126.a n = (A374083 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16990669078100285126.correct : P16990669078100285126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374083, Nat.add_sub_cancel, A374083.P16990669078100285126.a, A374083.P15754585756088124734.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374083, Nat.add_sub_cancel, A374083.P16990669078100285126.a, A374083.P15754585756088124734.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374083

/-! ## A374083.P15754585756088124734

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=18, a(2)=93, a(3)=296, a(4)=725`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374083

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P15754585756088124734.Spec : Prop :=
  ∀ n, P15754585756088124734.a n = A374083 (n + 1)

theorem P15754585756088124734.correct : P15754585756088124734.Spec := by
  intro n
  simp only [A374083, Nat.add_sub_cancel]

end A374083

/-! ## A374083.P12922007762604232719

`∑[2+a(n-1)+14*n²]` with `a(0)=1`
-/

namespace A374083.P12922007762604232719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 + f1 (n - 1) + 14 * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A374083.P12922007762604232719

namespace A374083

/-- `∑[2+a(n-1)+14*n²]` -/
def P12922007762604232719.Spec : Prop :=
  ∀ n, (P12922007762604232719.a n : ℤ) = A374083 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12922007762604232719.correct : P12922007762604232719.Spec := by
  sequence_tactic Tactics.keepers_merged [A374083] [A374083.P12922007762604232719.f1, A374083.P12922007762604232719.a, A374083.P15754585756088124734.a] []

end A374083

/-! ## A374083.P7839183752869516794

`(n+1)*∑[7*C(n+1, 2)+1]`
-/

namespace A374083.P7839183752869516794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose (n + 1) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A374083.P7839183752869516794

namespace A374083

/-- `(n+1)*∑[7*C(n+1, 2)+1]` -/
def P7839183752869516794.Spec : Prop :=
  ∀ n, (P7839183752869516794.a n : ℤ) = A374083 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7839183752869516794.correct : P7839183752869516794.Spec := by
  sequence_tactic Tactics.keepers_merged [A374083] [A374083.P7839183752869516794.f1, A374083.P7839183752869516794.a, A374083.P15754585756088124734.a] []

end A374083

/-! ## A374083.P2827225883762391817

`∑[∑[or(n, char[n^17])+5*n+n]]*(n+1)`
-/

namespace A374083.P2827225883762391817
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 17

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (if ∃ j, f3 j = n then 1 else 0) + 5 * n + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1)

end

end A374083.P2827225883762391817

namespace A374083

/-- `∑[∑[or(n, char[n^17])+5*n+n]]*(n+1)` -/
def P2827225883762391817.Spec : Prop :=
  ∀ n, (P2827225883762391817.a n : ℤ) = A374083 (n + 1)

end A374083

/-! ## A374083.P12406182227313248846

`∑[∑[A005905(n)]]`
-/

namespace A374083.P12406182227313248846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005905 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A374083.P12406182227313248846

namespace A374083

/-- `∑[∑[A005905(n)]]` -/
def P12406182227313248846.Spec : Prop :=
  ∀ n, P12406182227313248846.a n = A374083 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12406182227313248846.correct : P12406182227313248846.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374083] [A374083.P12406182227313248846.f2, A374083.P12406182227313248846.f1, A374083.P12406182227313248846.a, A374083.P15754585756088124734.a] [A005905, A005905.P7800343722994549359.a]

end A374083

/-! ## A374083.P10531300211765400964

`∑[A063494(1+n)]`
-/

namespace A374083.P10531300211765400964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063494 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A374083.P10531300211765400964

namespace A374083

/-- `∑[A063494(1+n)]` -/
def P10531300211765400964.Spec : Prop :=
  ∀ n, P10531300211765400964.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P6640645553981006341

`A213436(n+1)+∑[n]²`
-/

namespace A374083.P6640645553981006341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213436 (n + 1) + (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A374083.P6640645553981006341

namespace A374083

/-- `A213436(n+1)+∑[n]²` -/
def P6640645553981006341.Spec : Prop :=
  ∀ n, P6640645553981006341.a n = A374083 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6640645553981006341.correct : P6640645553981006341.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374083] [A374083.P6640645553981006341.f1, A374083.P6640645553981006341.a, A374083.P15754585756088124734.a] [A213436, A213436.P5608747950138227048.a]

end A374083

/-! ## A374083.P2209594518351202136

`(n+1)*∑[A069099(n+1)]`
-/

namespace A374083.P2209594518351202136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A374083.P2209594518351202136

namespace A374083

/-- `(n+1)*∑[A069099(n+1)]` -/
def P2209594518351202136.Spec : Prop :=
  ∀ n, P2209594518351202136.a n = A374083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2209594518351202136.correct : P2209594518351202136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374083] [A374083.P2209594518351202136.f1, A374083.P2209594518351202136.a, A374083.P15754585756088124734.a] [A069099, A069099.P12335597801895064299.a]

end A374083

/-! ## A374083.P13709881683240008990

`A008911(n+1)+(n+1)²²`
-/

namespace A374083.P13709881683240008990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 (n + 1) + (((n + 1) ^ 2) ^ 2 : ℤ)

end

end A374083.P13709881683240008990

namespace A374083

/-- `A008911(n+1)+(n+1)²²` -/
def P13709881683240008990.Spec : Prop :=
  ∀ n, P13709881683240008990.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P5800024726822839912

`A368046(n)+A126274(n)`
-/

namespace A374083.P5800024726822839912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368046 n + A126274 n

end

end A374083.P5800024726822839912

namespace A374083

/-- `A368046(n)+A126274(n)` -/
def P5800024726822839912.Spec : Prop :=
  ∀ n, P5800024726822839912.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P14069833780151556466

`A132366(n)+A047928(n+2)`
-/

namespace A374083.P14069833780151556466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132366 n + A047928 (n + 2)

end

end A374083.P14069833780151556466

namespace A374083

/-- `A132366(n)+A047928(n+2)` -/
def P14069833780151556466.Spec : Prop :=
  ∀ n, P14069833780151556466.a n = A374083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14069833780151556466.correct : P14069833780151556466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374083] [A374083.P14069833780151556466.a, A374083.P15754585756088124734.a] [A047928, A047928.P2133462667812654379.a, A132366, A132366.P7609112223921373864.a, A006007, A006007.P8594361672457255232.a]

end A374083

/-! ## A374083.P1399671311705076716

`A264850(n+1)+A264850(n)-A000330(n)`
-/

namespace A374083.P1399671311705076716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264850 (n + 1) + (A264850 n - A000330 n)

end

end A374083.P1399671311705076716

namespace A374083

/-- `A264850(n+1)+A264850(n)-A000330(n)` -/
def P1399671311705076716.Spec : Prop :=
  ∀ n, P1399671311705076716.a n = A374083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1399671311705076716.correct : P1399671311705076716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374083] [A374083.P1399671311705076716.a, A374083.P15754585756088124734.a] [A000330, A000330.P6574240937923917945.a, A264850, A264850.P16140112067947886919.a]

end A374083

/-! ## A374083.P2198127614142079078

`A002417(n+1)+A000217(n)*A014105(n+1)`
-/

namespace A374083.P2198127614142079078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002417 (n + 1) + A000217 n * A014105 (n + 1)

end

end A374083.P2198127614142079078

namespace A374083

/-- `A002417(n+1)+A000217(n)*A014105(n+1)` -/
def P2198127614142079078.Spec : Prop :=
  ∀ n, P2198127614142079078.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P9958191313547255187

`(n+1)*A004126(n+1)`
-/

namespace A374083.P9958191313547255187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A004126 (n + 1)

end

end A374083.P9958191313547255187

namespace A374083

/-- `(n+1)*A004126(n+1)` -/
def P9958191313547255187.Spec : Prop :=
  ∀ n, P9958191313547255187.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P8109179770893934586

`A187756(n+1)-A008911(n+1)`
-/

namespace A374083.P8109179770893934586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187756 (n + 1) - A008911 (n + 1)

end

end A374083.P8109179770893934586

namespace A374083

/-- `A187756(n+1)-A008911(n+1)` -/
def P8109179770893934586.Spec : Prop :=
  ∀ n, P8109179770893934586.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P1558091908904618519

`A103220(n+1)+A053134(n)-A000447(n+1)`
-/

namespace A374083.P1558091908904618519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103220 (n + 1) + (A053134 n - A000447 (n + 1))

end

end A374083.P1558091908904618519

namespace A374083

/-- `A103220(n+1)+A053134(n)-A000447(n+1)` -/
def P1558091908904618519.Spec : Prop :=
  ∀ n, P1558091908904618519.a n = A374083 (n + 1)

end A374083

/-! ## A374083.P12043671162320331088

`A008354(n+1)+A037270(n+1)-A132366(n)`
-/

namespace A374083.P12043671162320331088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008354 (n + 1) + (A037270 (n + 1) - A132366 n)

end

end A374083.P12043671162320331088

namespace A374083

/-- `A008354(n+1)+A037270(n+1)-A132366(n)` -/
def P12043671162320331088.Spec : Prop :=
  ∀ n, P12043671162320331088.a n = A374083 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12043671162320331088.correct : P12043671162320331088.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374083] [A374083.P12043671162320331088.a, A374083.P15754585756088124734.a] [A008354, A008354.P13592591664114574720.a, A037270, A037270.P2151832567254615611.a, A132366, A132366.P7609112223921373864.a, A006007, A006007.P8594361672457255232.a]

end A374083

/-! ## A374083.P5047256413228892623

`A002415(n+1)+A002415(n+1)+A000583(n+1)`
-/

namespace A374083.P5047256413228892623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 (n + 1) + (A002415 (n + 1) + A000583 (n + 1))

end

end A374083.P5047256413228892623

namespace A374083

/-- `A002415(n+1)+A002415(n+1)+A000583(n+1)` -/
def P5047256413228892623.Spec : Prop :=
  ∀ n, P5047256413228892623.a n = A374083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5047256413228892623.correct : P5047256413228892623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374083] [A374083.P5047256413228892623.a, A374083.P15754585756088124734.a] [A000583, A000583.P14547500281748394449.a, A002415, A002415.P7373830119072566170.a]

end A374083

/-! ## A374083.P17885105756727966180

`A187756(n+1)-(A002415(n+1)+A002415(n+1))`
-/

namespace A374083.P17885105756727966180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187756 (n + 1) - (A002415 (n + 1) + A002415 (n + 1))

end

end A374083.P17885105756727966180

namespace A374083

/-- `A187756(n+1)-(A002415(n+1)+A002415(n+1))` -/
def P17885105756727966180.Spec : Prop :=
  ∀ n, P17885105756727966180.a n = A374083 (n + 1)

end A374083

/-!
# A374084: a(n) = (1 + (n+1)^2 + (n-2)*(-1)^n)/2.

The programs for A374084, the canonical program `A374084.P10054504451650089915` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374084 has offset 1).

The definition of A374084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(1+(n+2)²+(n-1)*(-1)^(n+1))/2` (program `A374084.P7718708227101101503`, by `A374084.P7718708227101101503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A374084.P12938366140921030209

`ogf((3+2x-3x^2+2x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A374084.P12938366140921030209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -3, 2] [1, -1, -2, 2, 1, -1] n

end

end A374084.P12938366140921030209

namespace A374084

/-- `ogf((3+2x-3x^2+2x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P12938366140921030209.Spec : Prop :=
  ∀ n, P12938366140921030209.a n = A374084 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12938366140921030209.correct : P12938366140921030209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374084, Nat.add_sub_cancel, A374084.P12938366140921030209.a, A374084.P10054504451650089915.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374084

/-! ## A374084.P7718708227101101503

`(1+(n+2)²+(n-1)*(-1)^(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A374084.P7718708227101101503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1) * (-1) ^ (n + 1) : ℚ) / 2

end

end A374084.P7718708227101101503

namespace A374084

/-- `(1+(n+2)²+(n-1)*(-1)^(n+1))/2` -/
def P7718708227101101503.Spec : Prop :=
  ∀ n, P7718708227101101503.a n = (A374084 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7718708227101101503.correct : P7718708227101101503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A374084, Nat.add_sub_cancel, A374084.P7718708227101101503.a, A374084.P10054504451650089915.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A374084, Nat.add_sub_cancel, A374084.P7718708227101101503.a, A374084.P10054504451650089915.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A374084

/-! ## A374084.P10054504451650089915

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=3, a(1)=5, a(2)=8, a(3)=14, a(4)=17`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374084

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P10054504451650089915.Spec : Prop :=
  ∀ n, P10054504451650089915.a n = A374084 (n + 1)

theorem P10054504451650089915.correct : P10054504451650089915.Spec := by
  intro n
  simp only [A374084, Nat.add_sub_cancel]

end A374084

/-! ## A374084.P8115528954063143703

`A128918(n+2)-(-1)^(n+1)`
-/

namespace A374084.P8115528954063143703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128918 (n + 2) - (-1) ^ (n + 1)

end

end A374084.P8115528954063143703

namespace A374084

/-- `A128918(n+2)-(-1)^(n+1)` -/
def P8115528954063143703.Spec : Prop :=
  ∀ n, P8115528954063143703.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8115528954063143703.correct : P8115528954063143703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P8115528954063143703.a, A374084.P10054504451650089915.a] [A128918, A128918.P8575397873609176070.a]

end A374084

/-! ## A374084.P14759554426911787110

`∑[xor(1, n)]+lcm(2, n)+2`
-/

namespace A374084.P14759554426911787110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm 2 n + 2

end

end A374084.P14759554426911787110

namespace A374084

/-- `∑[xor(1, n)]+lcm(2, n)+2` -/
def P14759554426911787110.Spec : Prop :=
  ∀ n, (P14759554426911787110.a n : ℤ) = A374084 (n + 1)

end A374084

/-! ## A374084.P18120012940580398329

`C(n+3, 2)-gcd(n, and(1, n))`
-/

namespace A374084.P18120012940580398329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - (Nat.gcd n (Nat.land 1 n) : ℤ)

end

end A374084.P18120012940580398329

namespace A374084

/-- `C(n+3, 2)-gcd(n, and(1, n))` -/
def P18120012940580398329.Spec : Prop :=
  ∀ n, P18120012940580398329.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P16868264636542709380

`n+2+∑[n]+n^(n%2)`
-/

namespace A374084.P16868264636542709380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + (∑ j ∈ Finset.range (n + 1), f1 j + n ^ (n % 2))

end

end A374084.P16868264636542709380

namespace A374084

/-- `n+2+∑[n]+n^(n%2)` -/
def P16868264636542709380.Spec : Prop :=
  ∀ n, (P16868264636542709380.a n : ℤ) = A374084 (n + 1)

end A374084

/-! ## A374084.P16632975996031556598

`C(n+3, 2)-C(n, and(1, n+1))`
-/

namespace A374084.P16632975996031556598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - (Nat.choose n (Nat.land 1 (n + 1)) : ℤ)

end

end A374084.P16632975996031556598

namespace A374084

/-- `C(n+3, 2)-C(n, and(1, n+1))` -/
def P16632975996031556598.Spec : Prop :=
  ∀ n, P16632975996031556598.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P7111415376483186164

`A267353(n)+2`
-/

namespace A374084.P7111415376483186164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267353 n + 2

end

end A374084.P7111415376483186164

namespace A374084

/-- `A267353(n)+2` -/
def P7111415376483186164.Spec : Prop :=
  ∀ n, P7111415376483186164.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P15671300407029986499

`∑[A265722(n)+2]`
-/

namespace A374084.P15671300407029986499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265722 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A374084.P15671300407029986499

namespace A374084

/-- `∑[A265722(n)+2]` -/
def P15671300407029986499.Spec : Prop :=
  ∀ n, P15671300407029986499.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P18177594803268157826

`∑[A267352(n)]+2`
-/

namespace A374084.P18177594803268157826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267352 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A374084.P18177594803268157826

namespace A374084

/-- `∑[A267352(n)]+2` -/
def P18177594803268157826.Spec : Prop :=
  ∀ n, P18177594803268157826.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18177594803268157826.correct : P18177594803268157826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P18177594803268157826.f1, A374084.P18177594803268157826.a, A374084.P10054504451650089915.a] [A267352, A267352.P7889508961147999032.a]

end A374084

/-! ## A374084.P6611545631110836097

`A266257(n)+2+n`
-/

namespace A374084.P6611545631110836097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266257 n + 2 + (n : ℤ)

end

end A374084.P6611545631110836097

namespace A374084

/-- `A266257(n)+2+n` -/
def P6611545631110836097.Spec : Prop :=
  ∀ n, P6611545631110836097.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6611545631110836097.correct : P6611545631110836097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P6611545631110836097.a, A374084.P10054504451650089915.a] [A266257, A266257.P8456821887197501288.a]

end A374084

/-! ## A374084.P231048974904250493

`A133265(n)+∑[n+1]`
-/

namespace A374084.P231048974904250493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A374084.P231048974904250493

namespace A374084

/-- `A133265(n)+∑[n+1]` -/
def P231048974904250493.Spec : Prop :=
  ∀ n, P231048974904250493.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P231048974904250493.correct : P231048974904250493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P231048974904250493.f1, A374084.P231048974904250493.a, A374084.P10054504451650089915.a] [A133265, A133265.P111323874685015823.a]

end A374084

/-! ## A374084.P10494689913270513621

`A321220(n)+A000124(n)`
-/

namespace A374084.P10494689913270513621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321220 n + A000124 n

end

end A374084.P10494689913270513621

namespace A374084

/-- `A321220(n)+A000124(n)` -/
def P10494689913270513621.Spec : Prop :=
  ∀ n, P10494689913270513621.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10494689913270513621.correct : P10494689913270513621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P10494689913270513621.a, A374084.P10054504451650089915.a] [A000124, A000124.P675563980313077261.a, A321220, A321220.P7954500693836882055.a]

end A374084

/-! ## A374084.P7638976083791157676

`A081353(n)-A266440(n)`
-/

namespace A374084.P7638976083791157676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081353 n - A266440 n

end

end A374084.P7638976083791157676

namespace A374084

/-- `A081353(n)-A266440(n)` -/
def P7638976083791157676.Spec : Prop :=
  ∀ n, P7638976083791157676.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P9781566837731118029

`A141310(n+1)+A084265(n)`
-/

namespace A374084.P9781566837731118029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (n + 1) + A084265 n

end

end A374084.P9781566837731118029

namespace A374084

/-- `A141310(n+1)+A084265(n)` -/
def P9781566837731118029.Spec : Prop :=
  ∀ n, P9781566837731118029.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P5585183235992542883

`A195013(n+1)+A053439(n)`
-/

namespace A374084.P5585183235992542883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195013 (n + 1) + A053439 n

end

end A374084.P5585183235992542883

namespace A374084

/-- `A195013(n+1)+A053439(n)` -/
def P5585183235992542883.Spec : Prop :=
  ∀ n, P5585183235992542883.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5585183235992542883.correct : P5585183235992542883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P5585183235992542883.a, A374084.P10054504451650089915.a] [A053439, A053439.P14758062880870367025.a, A195013, A195013.P8773584190457477827.a]

end A374084

/-! ## A374084.P10249753652178472407

`A266438(n)+A103889(n+1)`
-/

namespace A374084.P10249753652178472407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266438 n + A103889 (n + 1)

end

end A374084.P10249753652178472407

namespace A374084

/-- `A266438(n)+A103889(n+1)` -/
def P10249753652178472407.Spec : Prop :=
  ∀ n, P10249753652178472407.a n = A374084 (n + 1)

end A374084

/-! ## A374084.P11630529916316063436

`A227906(n)+A152950(n+1)`
-/

namespace A374084.P11630529916316063436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227906 n + A152950 (n + 1)

end

end A374084.P11630529916316063436

namespace A374084

/-- `A227906(n)+A152950(n+1)` -/
def P11630529916316063436.Spec : Prop :=
  ∀ n, P11630529916316063436.a n = A374084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11630529916316063436.correct : P11630529916316063436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374084] [A374084.P11630529916316063436.a, A374084.P10054504451650089915.a] [A152950, A152950.P1489661741398431625.a, A227906, A227906.P14213664012046040262.a]

end A374084

/-! ## A374084.P9467469277473423745

`A317440(n+1)+A128918(n)`
-/

namespace A374084.P9467469277473423745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) + A128918 n

end

end A374084.P9467469277473423745

namespace A374084

/-- `A317440(n+1)+A128918(n)` -/
def P9467469277473423745.Spec : Prop :=
  ∀ n, P9467469277473423745.a n = A374084 (n + 1)

end A374084

/-!
# A374086: Number of integer sequences on a circle of length A373728(n) containing all permutations of the set {1, 2, ..., n} as subsequences.

The programs for A374086, there is no canonical definition to state claims against.
-/

/-! ## A374086.P11914833271342016464

`A000010(A374386(n)+A218308(n))`
-/

namespace A374086.P11914833271342016464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A374386 n + A218308 n).toNat

end

end A374086.P11914833271342016464

/-!
# A374088: Number of ordered pairs (x,y) of positive integers such that x^2 + x*y + y^2 = n.

The programs for A374088, there is no canonical definition to state claims against.
-/

/-! ## A374088.P16045461208318039330

`A088534(A000578(n))-A010052(n)`
-/

namespace A374088.P16045461208318039330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 (A000578 n).toNat - A010052 n

end

end A374088.P16045461208318039330

/-! ## A374088.P11114530293050870497

`A350801(n)%A294903(A350774(3*n+5)+1)`
-/

namespace A374088.P11114530293050870497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350801 n) (A294903 (A350774 (3 * n + 5) + 1).toNat)

end

end A374088.P11114530293050870497

/-! ## A374088.P12835321070960338043

`A074942(A391507(n+2))`
-/

namespace A374088.P12835321070960338043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074942 (A391507 (n + 2)).toNat

end

end A374088.P12835321070960338043

/-! ## A374088.P13439677492547324157

`A365143(gcd(A089300(n), A136277(n)))`
-/

namespace A374088.P13439677492547324157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365143 (Int.gcd (A089300 n) (A136277 n))

end

end A374088.P13439677492547324157

/-! ## A374088.P6870894596906429722

`A348613(A272196(n+1)+A065359(n))`
-/

namespace A374088.P6870894596906429722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348613 (A272196 (n + 1) + A065359 n).toNat

end

end A374088.P6870894596906429722

/-!
# A374089: Number of ordered pairs (x,y) of positive integers such that x^2 + 3*x*y + y^2 = n.

The programs for A374089, there is no canonical definition to state claims against.
-/

/-! ## A374089.P9690453994825097938

`A001590(A356790(2*n+5)%A037445(2*(n+1)))`
-/

namespace A374089.P9690453994825097938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 (Int.tmod (A356790 (2 * n + 5)) (A037445 (2 * (n + 1)))).toNat

end

end A374089.P9690453994825097938

/-!
# A374092: Number of solutions to n = x^2 + x*y + y^2 with 0 < x < y.

The programs for A374092, the canonical program `A374092.P5550982574403605617` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374092 has offset 0).

The definition of A374092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374092.P11524681826268211818

`floor(A374088(n)/2)`
-/

namespace A374092.P11524681826268211818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A374088 n : ℚ) / 2⌋

end

end A374092.P11524681826268211818

namespace A374092

/-- `floor(A374088(n)/2)` -/
def P11524681826268211818.Spec : Prop :=
  ∀ n, P11524681826268211818.a n = A374092 n

end A374092

/-! ## A374092.P13786010245476163690

`floor(A217220(n)/7)`
-/

namespace A374092.P13786010245476163690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A217220 n : ℚ) / 7⌋

end

end A374092.P13786010245476163690

namespace A374092

/-- `floor(A217220(n)/7)` -/
def P13786010245476163690.Spec : Prop :=
  ∀ n, P13786010245476163690.a n = A374092 n

end A374092

/-! ## A374092.P7587483638404133826

`floor(A004016(n)/10)`
-/

namespace A374092.P7587483638404133826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004016 n : ℚ) / 10⌋

end

end A374092.P7587483638404133826

namespace A374092

/-- `floor(A004016(n)/10)` -/
def P7587483638404133826.Spec : Prop :=
  ∀ n, P7587483638404133826.a n = A374092 n

end A374092

/-! ## A374092.P8419376465673376193

`floor(abs(A180318(n)/12))`
-/

namespace A374092.P8419376465673376193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(A180318 n : ℚ) / 12|⌋

end

end A374092.P8419376465673376193

namespace A374092

/-- `floor(abs(A180318(n)/12))` -/
def P8419376465673376193.Spec : Prop :=
  ∀ n, P8419376465673376193.a n = A374092 n

end A374092

/-! ## A374092.P14544180998377147316

`floor(A113973(2*n)/7)`
-/

namespace A374092.P14544180998377147316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A113973 (2 * n) : ℚ) / 7⌋

end

end A374092.P14544180998377147316

namespace A374092

/-- `floor(A113973(2*n)/7)` -/
def P14544180998377147316.Spec : Prop :=
  ∀ n, P14544180998377147316.a n = A374092 n

end A374092

/-! ## A374092.P7697987899158001943

`floor(A244339(2*n)/10)`
-/

namespace A374092.P7697987899158001943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A244339 (2 * n) : ℚ) / 10⌋

end

end A374092.P7697987899158001943

namespace A374092

/-- `floor(A244339(2*n)/10)` -/
def P7697987899158001943.Spec : Prop :=
  ∀ n, P7697987899158001943.a n = A374092 n

end A374092

/-! ## A374092.P1251407881580149464

`floor(A005928(3*n)/10)`
-/

namespace A374092.P1251407881580149464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005928 (3 * n) : ℚ) / 10⌋

end

end A374092.P1251407881580149464

namespace A374092

/-- `floor(A005928(3*n)/10)` -/
def P1251407881580149464.Spec : Prop :=
  ∀ n, P1251407881580149464.a n = A374092 n

end A374092

/-! ## A374092.P16565698263493722996

`round(A004016(3*n)/16)`
-/

namespace A374092.P16565698263493722996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A004016 (3 * n) : ℚ) / 16)

end

end A374092.P16565698263493722996

namespace A374092

/-- `round(A004016(3*n)/16)` -/
def P16565698263493722996.Spec : Prop :=
  ∀ n, P16565698263493722996.a n = A374092 n

end A374092

/-! ## A374092.P13233324908408454415

`A001899(A004016(n))`
-/

namespace A374092.P13233324908408454415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001899 (A004016 n).toNat

end

end A374092.P13233324908408454415

namespace A374092

/-- `A001899(A004016(n))` -/
def P13233324908408454415.Spec : Prop :=
  ∀ n, P13233324908408454415.a n = A374092 n

end A374092

/-! ## A374092.P5296866078427517522

`A059995(A004016(n)+1)`
-/

namespace A374092.P5296866078427517522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A004016 n + 1).toNat

end

end A374092.P5296866078427517522

namespace A374092

/-- `A059995(A004016(n)+1)` -/
def P5296866078427517522.Spec : Prop :=
  ∀ n, P5296866078427517522.a n = A374092 n

end A374092

/-! ## A374092.P3155173166489521740

`A061217(A004016(n)+1)`
-/

namespace A374092.P3155173166489521740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061217 (A004016 n + 1).toNat

end

end A374092.P3155173166489521740

namespace A374092

/-- `A061217(A004016(n)+1)` -/
def P3155173166489521740.Spec : Prop :=
  ∀ n, P3155173166489521740.a n = A374092 n

end A374092

/-! ## A374092.P9133767985973458869

`A117957(A004016(n)+1)`
-/

namespace A374092.P9133767985973458869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117957 (A004016 n + 1).toNat

end

end A374092.P9133767985973458869

namespace A374092

/-- `A117957(A004016(n)+1)` -/
def P9133767985973458869.Spec : Prop :=
  ∀ n, P9133767985973458869.a n = A374092 n

end A374092

/-! ## A374092.P4516081253993954289

`A133501(A004016(n)+1)`
-/

namespace A374092.P4516081253993954289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133501 (A004016 n + 1).toNat

end

end A374092.P4516081253993954289

namespace A374092

/-- `A133501(A004016(n)+1)` -/
def P4516081253993954289.Spec : Prop :=
  ∀ n, P4516081253993954289.a n = A374092 n

end A374092

/-! ## A374092.P14840332349638087911

`A135661(A004016(n)+1)`
-/

namespace A374092.P14840332349638087911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (A004016 n + 1).toNat

end

end A374092.P14840332349638087911

namespace A374092

/-- `A135661(A004016(n)+1)` -/
def P14840332349638087911.Spec : Prop :=
  ∀ n, P14840332349638087911.a n = A374092 n

end A374092

/-! ## A374092.P2073514686713455088

`A226135(A004016(n)+1)`
-/

namespace A374092.P2073514686713455088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226135 (A004016 n + 1).toNat

end

end A374092.P2073514686713455088

namespace A374092

/-- `A226135(A004016(n)+1)` -/
def P2073514686713455088.Spec : Prop :=
  ∀ n, P2073514686713455088.a n = A374092 n

end A374092

/-! ## A374092.P10790466111365484315

`A033461(A004016(n)+2)`
-/

namespace A374092.P10790466111365484315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033461 (A004016 n + 2).toNat

end

end A374092.P10790466111365484315

namespace A374092

/-- `A033461(A004016(n)+2)` -/
def P10790466111365484315.Spec : Prop :=
  ∀ n, P10790466111365484315.a n = A374092 n

end A374092

/-! ## A374092.P11471053502958223103

`A065718(A004016(n)+3)`
-/

namespace A374092.P11471053502958223103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065718 (A004016 n + 3).toNat

end

end A374092.P11471053502958223103

namespace A374092

/-- `A065718(A004016(n)+3)` -/
def P11471053502958223103.Spec : Prop :=
  ∀ n, P11471053502958223103.a n = A374092 n

end A374092

/-! ## A374092.P5550982574403605617

`A088534(n)-A195198(n)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A374092

/-- `A088534(n)-A195198(n)` -/
def P5550982574403605617.Spec : Prop :=
  ∀ n, P5550982574403605617.a n = A374092 n

theorem P5550982574403605617.correct : P5550982574403605617.Spec := by
  intro n
  simp only [A374092]

end A374092

/-! ## A374092.P12039740672345902030

`∑{e}[A004016(n), A246552(#)]`
-/

namespace A374092.P12039740672345902030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A246552 (Nat.factorization (f1 n).natAbs p)

end

end A374092.P12039740672345902030

namespace A374092

/-- `∑{e}[A004016(n), A246552(#)]` -/
def P12039740672345902030.Spec : Prop :=
  ∀ n, P12039740672345902030.a n = A374092 n

end A374092

/-! ## A374092.P9706669189250752808

`A056239(∏{e}[A004016(n), #])`
-/

namespace A374092.P9706669189250752808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A374092.P9706669189250752808

namespace A374092

/-- `A056239(∏{e}[A004016(n), #])` -/
def P9706669189250752808.Spec : Prop :=
  ∀ n, P9706669189250752808.a n = A374092 n

end A374092

/-!
# A374093: Number of solutions to n = x^2 + 3*x*y + y^2 with 0 < x < y.

The programs for A374093, the canonical program `A374093.P11725955277954229124` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374093 has offset 0).

The definition of A374093 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374093.P12319775094497989451

`C(A374089(n), 2)`
-/

namespace A374093.P12319775094497989451
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A374089 n).toNat 2

end

end A374093.P12319775094497989451

namespace A374093

/-- `C(A374089(n), 2)` -/
def P12319775094497989451.Spec : Prop :=
  ∀ n, (P12319775094497989451.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P1498782375822978500

`char[lt[1, A035187(n+1)]+1]`
-/

namespace A374093.P1498782375822978500
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A374093.P1498782375822978500

namespace A374093

/-- `char[lt[1, A035187(n+1)]+1]` -/
def P1498782375822978500.Spec : Prop :=
  ∀ n, (P1498782375822978500.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P12390699610434895436

`∑{e}[2+∑{d}[n, A080891(#)], #-1]`
-/

namespace A374093.P12390699610434895436
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ∑ d ∈ Nat.divisors (f2 n), A080891 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)

end

end A374093.P12390699610434895436

namespace A374093

/-- `∑{e}[2+∑{d}[n, A080891(#)], #-1]` -/
def P12390699610434895436.Spec : Prop :=
  ∀ n, P12390699610434895436.a n = A374093 n

end A374093

/-! ## A374093.P15042929561676745241

`char[eq[2, 2-a(A035187(n))]]` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A374093.P15042929561676745241
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n f3 =>
  2 - f3 (A035187 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A374093.P15042929561676745241

namespace A374093

/-- `char[eq[2, 2-a(A035187(n))]]` -/
def P15042929561676745241.Spec : Prop :=
  ∀ n, (P15042929561676745241.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P11725955277954229124

`C(A035187(A008574(n)), 2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A374093

/-- `C(A035187(A008574(n)), 2)` -/
def P11725955277954229124.Spec : Prop :=
  ∀ n, (P11725955277954229124.a n : ℤ) = A374093 n

theorem P11725955277954229124.correct : P11725955277954229124.Spec := by
  intro n
  simp only [A374093]

end A374093

/-! ## A374093.P6058798484377254409

`C(A035187(A028310(n)), 2)`
-/

namespace A374093.P6058798484377254409
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A035187 (A028310 n).toNat).toNat 2

end

end A374093.P6058798484377254409

namespace A374093

/-- `C(A035187(A028310(n)), 2)` -/
def P6058798484377254409.Spec : Prop :=
  ∀ n, (P6058798484377254409.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P17739049107619161425

`A374276(n)-A214284(n)`
-/

namespace A374093.P17739049107619161425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374276 n - A214284 n

end

end A374093.P17739049107619161425

namespace A374093

/-- `A374276(n)-A214284(n)` -/
def P17739049107619161425.Spec : Prop :=
  ∀ n, P17739049107619161425.a n = A374093 n

/-- Found by the tactic `unfold_references`. -/
theorem P17739049107619161425.correct : P17739049107619161425.Spec := by
  intro n
  simp only [A374093, Nat.add_sub_cancel, A374093.P17739049107619161425.a, A374093.P11725955277954229124.a, A008574, A008574.P1300280032690682112.a, A035187, A035187.P4441846657332739051.a, A214284, A214284.P5212717974546388228.a, A374276, A374276.P15801528438707414755.a, A001878, A001878.P13516976986806296717.f1, A001878.P13516976986806296717.a, A001899, A001899.P11284131779432279770.f1, A001899.P11284131779432279770.a, A028310, A028310.P18130301328277559831.a, A373335, A373335.P16851351623866250956.a, A001876, A001876.P1528332183595955459.f1, A001876.P1528332183595955459.a, A001877, A001877.P11806035189121010381.f1, A001877.P11806035189121010381.a, A079998, A079998.P5984370107414098605.a, A047412, A047412.P4762915060399373107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A374093

/-! ## A374093.P9805054960476629838

`C(A035187(A022144(2*n)), 2)`
-/

namespace A374093.P9805054960476629838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A035187 (A022144 (2 * n)).toNat).toNat 2

end

end A374093.P9805054960476629838

namespace A374093

/-- `C(A035187(A022144(2*n)), 2)` -/
def P9805054960476629838.Spec : Prop :=
  ∀ n, (P9805054960476629838.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P8955419282799533321

`C(A035187(A008486(3*n)), 2)`
-/

namespace A374093.P8955419282799533321
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A035187 (A008486 (3 * n)).toNat).toNat 2

end

end A374093.P8955419282799533321

namespace A374093

/-- `C(A035187(A008486(3*n)), 2)` -/
def P8955419282799533321.Spec : Prop :=
  ∀ n, (P8955419282799533321.a n : ℤ) = A374093 n

end A374093

/-! ## A374093.P13225504537725394198

`∑{e}[A374089(n)+A049084(2*(n+1)), 2-#]`
-/

namespace A374093.P13225504537725394198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374089 n + A049084 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (2 - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A374093.P13225504537725394198

namespace A374093

/-- `∑{e}[A374089(n)+A049084(2*(n+1)), 2-#]` -/
def P13225504537725394198.Spec : Prop :=
  ∀ n, P13225504537725394198.a n = A374093 n

end A374093

/-! ## A374093.P4525714132906340887

`A063725(A374089(n)+A049084(2*(n+1)))`
-/

namespace A374093.P4525714132906340887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (A374089 n + A049084 (2 * (n + 1))).toNat

end

end A374093.P4525714132906340887

namespace A374093

/-- `A063725(A374089(n)+A049084(2*(n+1)))` -/
def P4525714132906340887.Spec : Prop :=
  ∀ n, P4525714132906340887.a n = A374093 n

end A374093

/-! ## A374093.P12425384383254326615

`A374100(n*A374276(n))`
-/

namespace A374093.P12425384383254326615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374100 ((n : ℤ) * A374276 n).toNat

end

end A374093.P12425384383254326615

namespace A374093

/-- `A374100(n*A374276(n))` -/
def P12425384383254326615.Spec : Prop :=
  ∀ n, P12425384383254326615.a n = A374093 n

end A374093

/-!
# A374094: a(n) is the smallest nonnegative integer k where there are exactly n solutions to x^2 + x*y + y^2 = k with 0 < x < y.

The programs for A374094, there is no canonical definition to state claims against.
-/

/-! ## A374094.P9516233393252196987

`A374090(2*n)`
-/

namespace A374094.P9516233393252196987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374090 (2 * n)

end

end A374094.P9516233393252196987

/-!
# A374095: a(n) is the smallest nonnegative integer k where there are exactly n solutions to x^2 + 3*x*y + y^2 = k with 0 < x < y.

The programs for A374095, there is no canonical definition to state claims against.
-/

/-! ## A374095.P14609681566530869768

`A374091(2*n)`
-/

namespace A374095.P14609681566530869768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374091 (2 * n)

end

end A374095.P14609681566530869768

/-! ## A374095.P3397238563860296944

`A374091(A004277(n))%A091030(A004277(n))`
-/

namespace A374095.P3397238563860296944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A374091 (A004277 n).toNat) (A091030 (A004277 n).toNat)

end

end A374095.P3397238563860296944

/-!
# A374096: Number of edge covers of fan graph F_{1,n}.

The programs for A374096, the canonical program `A374096.P7248213782110803812` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374096 has offset 1).

The definition of A374096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A374096.P12812761118061387624

`ogf(1/(1-4x+5x^3+2x^4))`
-/

namespace A374096.P12812761118061387624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 0, 5, 2] n

end

end A374096.P12812761118061387624

namespace A374096

/-- `ogf(1/(1-4x+5x^3+2x^4))` -/
def P12812761118061387624.Spec : Prop :=
  ∀ n, P12812761118061387624.a n = A374096 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12812761118061387624.correct : P12812761118061387624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A374096, Nat.add_sub_cancel, A374096.P12812761118061387624.a, A374096.P7248213782110803812.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A374096

/-! ## A374096.P5689058488422062876

`A007483(n)-A212804(n+1)`
-/

namespace A374096.P5689058488422062876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 n - A212804 (n + 1)

end

end A374096.P5689058488422062876

namespace A374096

/-- `A007483(n)-A212804(n+1)` -/
def P5689058488422062876.Spec : Prop :=
  ∀ n, P5689058488422062876.a n = A374096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5689058488422062876.correct : P5689058488422062876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374096] [A374096.P5689058488422062876.a, A374096.P7248213782110803812.a] [A007483, A007483.P17623370902993254309.a, A212804, A212804.P11720252403142705008.a]

end A374096

/-! ## A374096.P7248213782110803812

`4*a(n-1)-5*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=59`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A374096

/-- `4*a(n-1)-5*a(n-3)-2*a(n-4)` -/
def P7248213782110803812.Spec : Prop :=
  ∀ n, P7248213782110803812.a n = A374096 (n + 1)

theorem P7248213782110803812.correct : P7248213782110803812.Spec := by
  intro n
  simp only [A374096, Nat.add_sub_cancel]

end A374096

/-! ## A374096.P6908816816400246028

`A007483(n)-A000045(n)`
-/

namespace A374096.P6908816816400246028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 n - A000045 n

end

end A374096.P6908816816400246028

namespace A374096

/-- `A007483(n)-A000045(n)` -/
def P6908816816400246028.Spec : Prop :=
  ∀ n, P6908816816400246028.a n = A374096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6908816816400246028.correct : P6908816816400246028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374096] [A374096.P6908816816400246028.a, A374096.P7248213782110803812.a] [A000045, A000045.P11838749114346432762.a, A007483, A007483.P17623370902993254309.a]

end A374096

/-! ## A374096.P5410873227694797727

`A007483(n)-A103609(2*n)`
-/

namespace A374096.P5410873227694797727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 n - A103609 (2 * n)

end

end A374096.P5410873227694797727

namespace A374096

/-- `A007483(n)-A103609(2*n)` -/
def P5410873227694797727.Spec : Prop :=
  ∀ n, P5410873227694797727.a n = A374096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5410873227694797727.correct : P5410873227694797727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A374096] [A374096.P5410873227694797727.a, A374096.P7248213782110803812.a] [A007483, A007483.P17623370902993254309.a, A103609, A103609.P15544429394990847361.a]

end A374096

/-! ## A374096.P2037665585106186657

`A007483(n)-Δ[A000071(n+1)]`
-/

namespace A374096.P2037665585106186657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 n - (f1 (n + 1) - f1 n)

end

end A374096.P2037665585106186657

namespace A374096

/-- `A007483(n)-Δ[A000071(n+1)]` -/
def P2037665585106186657.Spec : Prop :=
  ∀ n, P2037665585106186657.a n = A374096 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2037665585106186657.correct : P2037665585106186657.Spec := by
  sequence_tactic Tactics.window7_closers_references [A374096] [A374096.P2037665585106186657.f1, A374096.P2037665585106186657.a, A374096.P7248213782110803812.a] [A000071, A000071.P17543778731970887199.a, A007483, A007483.P17623370902993254309.a, A000045, A000045.P11838749114346432762.a]

end A374096

/-!
# A374097: a(n) = A196563(n)*A196564(n).

The programs for A374097, the canonical program `A374097.P1036587398955420288` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374097 has offset 0).

The definition of A374097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A374097.P1036587398955420288

`A196563(n)*A196564(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A374097

/-- `A196563(n)*A196564(n)` -/
def P1036587398955420288.Spec : Prop :=
  ∀ n, P1036587398955420288.a n = A374097 n

theorem P1036587398955420288.correct : P1036587398955420288.Spec := by
  intro n
  simp only [A374097]

end A374097

/-! ## A374097.P8870726138118021798

`∑{digits}[n, log2(gcd(2, #))]*∑{digits}[n, #%2]`
-/

namespace A374097.P8870726138118021798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.logb 2 (Nat.gcd 2 x : ℝ)).sum * ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x % 2).sum : ℕ) : ℝ)

end

end A374097.P8870726138118021798

namespace A374097

/-- `∑{digits}[n, log2(gcd(2, #))]*∑{digits}[n, #%2]` -/
def P8870726138118021798.Spec : Prop :=
  ∀ n, P8870726138118021798.a n = (A374097 n : ℝ)

end A374097

/-! ## A374097.P6944695398984682227

`∑{digits}[n, #%2]*A196563(n)`
-/

namespace A374097.P6944695398984682227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x % 2).sum : ℕ) : ℤ) * A196563 n

end

end A374097.P6944695398984682227

namespace A374097

/-- `∑{digits}[n, #%2]*A196563(n)` -/
def P6944695398984682227.Spec : Prop :=
  ∀ n, P6944695398984682227.a n = A374097 n

end A374097

/-! ## A374097.P6207300712661420282

`A171797(n)%5*∑{digits}[n, log2(gcd(2, #))]`
-/

namespace A374097.P6207300712661420282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A171797 n) 5 : ℝ) * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.logb 2 (Nat.gcd 2 x : ℝ)).sum

end

end A374097.P6207300712661420282

namespace A374097

/-- `A171797(n)%5*∑{digits}[n, log2(gcd(2, #))]` -/
def P6207300712661420282.Spec : Prop :=
  ∀ n, P6207300712661420282.a n = (A374097 n : ℝ)

end A374097

/-! ## A374097.P16531939607850576867

`A010874(A171797(n))*A196563(n)`
-/

namespace A374097.P16531939607850576867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A171797 n).toNat * A196563 n

end

end A374097.P16531939607850576867

namespace A374097

/-- `A010874(A171797(n))*A196563(n)` -/
def P16531939607850576867.Spec : Prop :=
  ∀ n, P16531939607850576867.a n = A374097 n

end A374097

/-! ## A374097.P9097284477767959701

`A196564(A061601(n))*A196564(n)`
-/

namespace A374097.P9097284477767959701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 (A061601 n).toNat * A196564 n

end

end A374097.P9097284477767959701

namespace A374097

/-- `A196564(A061601(n))*A196564(n)` -/
def P9097284477767959701.Spec : Prop :=
  ∀ n, P9097284477767959701.a n = A374097 n

end A374097

/-! ## A374097.P6846584221927135583

`(A055642(n)-A196563(n))*A196563(n)`
-/

namespace A374097.P6846584221927135583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055642 n - A196563 n) * A196563 n

end

end A374097.P6846584221927135583

namespace A374097

/-- `(A055642(n)-A196563(n))*A196563(n)` -/
def P6846584221927135583.Spec : Prop :=
  ∀ n, P6846584221927135583.a n = A374097 n

/-- Found by the tactic `unfold_references`. -/
theorem P6846584221927135583.correct : P6846584221927135583.Spec := by
  intro n
  simp only [A374097, Nat.add_sub_cancel, A374097.P6846584221927135583.a, A374097.P1036587398955420288.a, A055642, A055642.P2478179801723442865.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A374097

/-! ## A374097.P1493410984726344120

`A102675(5*n)*A196563(n)`
-/

namespace A374097.P1493410984726344120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102675 (5 * n) * A196563 n

end

end A374097.P1493410984726344120

namespace A374097

/-- `A102675(5*n)*A196563(n)` -/
def P1493410984726344120.Spec : Prop :=
  ∀ n, P1493410984726344120.a n = A374097 n

end A374097

/-! ## A374097.P7388413316544813058

`A196563(n)*A196563(A355504(n))`
-/

namespace A374097.P7388413316544813058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 n * A196563 (A355504 n).toNat

end

end A374097.P7388413316544813058

namespace A374097

/-- `A196563(n)*A196563(A355504(n))` -/
def P7388413316544813058.Spec : Prop :=
  ∀ n, P7388413316544813058.a n = A374097 n

end A374097

/-! ## A374097.P5727848204117911264

`A007418(n)%A371384(n)`
-/

namespace A374097.P5727848204117911264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007418 n) (A371384 n)

end

end A374097.P5727848204117911264

namespace A374097

/-- `A007418(n)%A371384(n)` -/
def P5727848204117911264.Spec : Prop :=
  ∀ n, P5727848204117911264.a n = A374097 n

end A374097

/-! ## A374097.P7614740740039046728

`A088357(n)%A371384(n)`
-/

namespace A374097.P7614740740039046728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088357 n) (A371384 n)

end

end A374097.P7614740740039046728

namespace A374097

/-- `A088357(n)%A371384(n)` -/
def P7614740740039046728.Spec : Prop :=
  ∀ n, P7614740740039046728.a n = A374097 n

end A374097

/-! ## A374097.P10891526646215187508

`((A273005(n)-A007953(n))*A053392(n))%A055642(n)`
-/

namespace A374097.P10891526646215187508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A273005 n - A007953 n) * A053392 n) (A055642 n)

end

end A374097.P10891526646215187508

namespace A374097

/-- `((A273005(n)-A007953(n))*A053392(n))%A055642(n)` -/
def P10891526646215187508.Spec : Prop :=
  ∀ n, P10891526646215187508.a n = A374097 n

end A374097

/-!
# A374098: a(n) = A112387(n)^2.

The programs for A374098, the canonical program `A374098.P6447697488558684965` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374098 has offset 0).

The definition of A374098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A374098.P6447697488558684965

`A112387(n)²`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A374098

/-- `A112387(n)²` -/
def P6447697488558684965.Spec : Prop :=
  ∀ n, P6447697488558684965.a n = A374098 n

theorem P6447697488558684965.correct : P6447697488558684965.Spec := by
  intro n
  simp only [A374098]

end A374098

/-! ## A374098.P14953932760528131428

`A374927(xor(1, n))`
-/

namespace A374098.P14953932760528131428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374927 (Nat.xor 1 n)

end

end A374098.P14953932760528131428

namespace A374098

/-- `A374927(xor(1, n))` -/
def P14953932760528131428.Spec : Prop :=
  ∀ n, P14953932760528131428.a n = A374098 n

end A374098

/-! ## A374098.P16072778686175660314

`A135318(xor(1, n))²`
-/

namespace A374098.P16072778686175660314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135318 (Nat.xor 1 n) ^ 2

end

end A374098.P16072778686175660314

namespace A374098

/-- `A135318(xor(1, n))²` -/
def P16072778686175660314.Spec : Prop :=
  ∀ n, P16072778686175660314.a n = A374098 n

end A374098

/-! ## A374098.P1833284079805772580

`Δ[A112447(n+1)/2]²`
-/

namespace A374098.P1833284079805772580
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112447 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A374098.P1833284079805772580

namespace A374098

/-- `Δ[A112447(n+1)/2]²` -/
def P1833284079805772580.Spec : Prop :=
  ∀ n, P1833284079805772580.a n = (A374098 n : ℚ)

end A374098

/-! ## A374098.P9564217134032993574

`A135318(n+(-1)^n)²`
-/

namespace A374098.P9564217134032993574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135318 ((n : ℤ) + (-1) ^ n).toNat ^ 2

end

end A374098.P9564217134032993574

namespace A374098

/-- `A135318(n+(-1)^n)²` -/
def P9564217134032993574.Spec : Prop :=
  ∀ n, P9564217134032993574.a n = A374098 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9564217134032993574.correct : P9564217134032993574.Spec := by
  sequence_tactic Tactics.offset_window_closers [A374098] [A374098.P9564217134032993574.a, A374098.P6447697488558684965.a] []

end A374098

/-! ## A374098.P17457424264277927656

`and(A112447(n), A285828(n))²`
-/

namespace A374098.P17457424264277927656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112447 n) (A285828 n) ^ 2

end

end A374098.P17457424264277927656

namespace A374098

/-- `and(A112447(n), A285828(n))²` -/
def P17457424264277927656.Spec : Prop :=
  ∀ n, P17457424264277927656.a n = A374098 n

end A374098

/-! ## A374098.P6569249805867885829

`and(A112447(n), A285559(n))²`
-/

namespace A374098.P6569249805867885829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112447 n) (A285559 n) ^ 2

end

end A374098.P6569249805867885829

namespace A374098

/-- `and(A112447(n), A285559(n))²` -/
def P6569249805867885829.Spec : Prop :=
  ∀ n, P6569249805867885829.a n = A374098 n

end A374098

/-! ## A374098.P2692533381887518750

`and(A112447(n), A285835(n))²`
-/

namespace A374098.P2692533381887518750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112447 n) (A285835 n) ^ 2

end

end A374098.P2692533381887518750

namespace A374098

/-- `and(A112447(n), A285835(n))²` -/
def P2692533381887518750.Spec : Prop :=
  ∀ n, P2692533381887518750.a n = A374098 n

end A374098

/-! ## A374098.P18123553254332486816

`and(A112447(n), A285840(n))²`
-/

namespace A374098.P18123553254332486816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112447 n) (A285840 n) ^ 2

end

end A374098.P18123553254332486816

namespace A374098

/-- `and(A112447(n), A285840(n))²` -/
def P18123553254332486816.Spec : Prop :=
  ∀ n, P18123553254332486816.a n = A374098 n

end A374098

/-! ## A374098.P2831021853621764958

`and(A112447(n), A285844(n))²`
-/

namespace A374098.P2831021853621764958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112447 n) (A285844 n) ^ 2

end

end A374098.P2831021853621764958

namespace A374098

/-- `and(A112447(n), A285844(n))²` -/
def P2831021853621764958.Spec : Prop :=
  ∀ n, P2831021853621764958.a n = A374098 n

end A374098

/-!
# A374099: Number of solutions to n^2 = x^2 + x*y + y^2 with 0 < x < y.

The programs for A374099, the canonical program `A374099.P14562873253265136696` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A374099 has offset 0).

The definition of A374099 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A374099.P14562873253265136696

`A088534(n²)-1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A374099

/-- `A088534(n²)-1` -/
def P14562873253265136696.Spec : Prop :=
  ∀ n, P14562873253265136696.a n = A374099 n

theorem P14562873253265136696.correct : P14562873253265136696.Spec := by
  intro n
  simp only [A374099]

end A374099

/-! ## A374099.P17447665624343936300

`A374088(n²)/2`
-/

namespace A374099.P17447665624343936300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A374088 (n ^ 2) : ℚ) / 2

end

end A374099.P17447665624343936300

namespace A374099

/-- `A374088(n²)/2` -/
def P17447665624343936300.Spec : Prop :=
  ∀ n, P17447665624343936300.a n = (A374099 n : ℚ)

end A374099

/-! ## A374099.P8106437834133284709

`floor(abs(A180318(n²)/12))`
-/

namespace A374099.P8106437834133284709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(A180318 (n ^ 2) : ℚ) / 12|⌋

end

end A374099.P8106437834133284709

namespace A374099

/-- `floor(abs(A180318(n²)/12))` -/
def P8106437834133284709.Spec : Prop :=
  ∀ n, P8106437834133284709.a n = A374099 n

end A374099

/-! ## A374099.P10555166894329447653

`ceil(A004016(n²)/11)-1`
-/

namespace A374099.P10555166894329447653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004016 (n ^ 2) : ℚ) / 11⌉ - 1

end

end A374099.P10555166894329447653

namespace A374099

/-- `ceil(A004016(n²)/11)-1` -/
def P10555166894329447653.Spec : Prop :=
  ∀ n, P10555166894329447653.a n = A374099 n

end A374099

/-! ## A374099.P16495408995350771394

`A092573(A191871(n))`
-/

namespace A374099.P16495408995350771394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092573 (A191871 n).toNat

end

end A374099.P16495408995350771394

namespace A374099

/-- `A092573(A191871(n))` -/
def P16495408995350771394.Spec : Prop :=
  ∀ n, P16495408995350771394.a n = A374099 n

end A374099

/-! ## A374099.P15459122274242149996

`A387908(A093411(n))`
-/

namespace A374099.P15459122274242149996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387908 (A093411 n).toNat

end

end A374099.P15459122274242149996

namespace A374099

/-- `A387908(A093411(n))` -/
def P15459122274242149996.Spec : Prop :=
  ∀ n, P15459122274242149996.a n = A374099 n

end A374099

/-! ## A374099.P10903188675196384377

`A064458(A004016(n²))`
-/

namespace A374099.P10903188675196384377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064458 (A004016 (n ^ 2)).toNat

end

end A374099.P10903188675196384377

namespace A374099

/-- `A064458(A004016(n²))` -/
def P10903188675196384377.Spec : Prop :=
  ∀ n, P10903188675196384377.a n = A374099 n

end A374099

/-! ## A374099.P1090710189963543634

`A237050(A004016(n²)+1)`
-/

namespace A374099.P1090710189963543634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237050 (A004016 (n ^ 2) + 1).toNat

end

end A374099.P1090710189963543634

namespace A374099

/-- `A237050(A004016(n²)+1)` -/
def P1090710189963543634.Spec : Prop :=
  ∀ n, P1090710189963543634.a n = A374099 n

end A374099

/-! ## A374099.P18386937356666834833

`A260944(A004016((2*n)²))`
-/

namespace A374099.P18386937356666834833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260944 (A004016 ((2 * n) ^ 2)).toNat

end

end A374099.P18386937356666834833

namespace A374099

/-- `A260944(A004016((2*n)²))` -/
def P18386937356666834833.Spec : Prop :=
  ∀ n, P18386937356666834833.a n = A374099 n

end A374099

/-! ## A374099.P12642429224131661694

`A025428(A092573((2*n)²)²)`
-/

namespace A374099.P12642429224131661694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 (A092573 ((2 * n) ^ 2) ^ 2).toNat

end

end A374099.P12642429224131661694

namespace A374099

/-- `A025428(A092573((2*n)²)²)` -/
def P12642429224131661694.Spec : Prop :=
  ∀ n, P12642429224131661694.a n = A374099 n

end A374099

