import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B006.C000
import Seq.B008.C000
import Seq.B009.C000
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
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A207100: T(n,k)=Number of 0..k arrays x(0..n-1) of n elements with each no smaller than the sum of its two previous neighbors modulo (k+1).

The programs for A207100, there is no canonical definition to state claims against.
-/

/-! ## A207100.P13929047633067198663

`or(A025459(A270882(n)), A200668(n+1))`
-/

namespace A207100.P13929047633067198663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025459 (A270882 n).toNat) (A200668 (n + 1))

end

end A207100.P13929047633067198663

/-! ## A207100.P4275146503114730102

`or(A200668(n+1), A352516(A144228(n)))`
-/

namespace A207100.P4275146503114730102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A200668 (n + 1)) (A352516 (A144228 n).toNat)

end

end A207100.P4275146503114730102

/-! ## A207100.P1450180705281644739

`A212619(A213954(n+6))+A200668(n+1)`
-/

namespace A207100.P1450180705281644739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212619 (A213954 (n + 6)).toNat + A200668 (n + 1)

end

end A207100.P1450180705281644739

/-! ## A207100.P4665074011312988324

`A200668(n+1)+A025459(n)*A025459(A270882(n))`
-/

namespace A207100.P4665074011312988324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200668 (n + 1) + A025459 n * A025459 (A270882 n).toNat

end

end A207100.P4665074011312988324

/-!
# A207101: Number of 0..n arrays x(0..3) of 4 elements with each no smaller than the sum of its two previous neighbors modulo (n+1).

The programs for A207101, the canonical program `A207101.P6876930306639565697` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207101 has offset 1).

The definition of A207101 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207101.P6876930306639565697

`ogf((8+26x+44x^2+46x^3+42x^4+32x^5+18x^6+4x^7-2x^8-3x^9+x^11)/(1-3x^2-2x^3+3x^4+6x^5-6x^7-3x^8+2x^9+3x^10-x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207101

/-- `ogf((8+26x+44x^2+46x^3+42x^4+32x^5+18x^6+4x^7-2x^8-3x^9+x^11)/(1-3x^2-2x^3+3x^4+6x^5-6x^7-3x^8+2x^9+3x^10-x^12))` -/
def P6876930306639565697.Spec : Prop :=
  ∀ n, P6876930306639565697.a n = A207101 (n + 1)

theorem P6876930306639565697.correct : P6876930306639565697.Spec := by
  intro n
  simp only [A207101, Nat.add_sub_cancel]

end A207101

/-! ## A207101.P12017448418545340803

`A207100(∑[n+3]+7)`
-/

namespace A207101.P12017448418545340803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207100 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207101.P12017448418545340803

namespace A207101

/-- `A207100(∑[n+3]+7)` -/
def P12017448418545340803.Spec : Prop :=
  ∀ n, P12017448418545340803.a n = A207101 (n + 1)

end A207101

/-!
# A207102: Number of 0..n arrays x(0..4) of 5 elements with each no smaller than the sum of its two previous neighbors modulo (n+1).

The programs for A207102, there is no canonical definition to state claims against.
-/

/-! ## A207102.P18365329721061686746

`A207100(A167499(n+3))`
-/

namespace A207102.P18365329721061686746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207100 (A167499 (n + 3)).toNat

end

end A207102.P18365329721061686746

/-!
# A207103: Number of 0..n arrays x(0..5) of 6 elements with each no smaller than the sum of its two previous neighbors modulo (n+1).

The programs for A207103, there is no canonical definition to state claims against.
-/

/-! ## A207103.P10029770987316095907

`A207100(A167614(n+4)+3)`
-/

namespace A207103.P10029770987316095907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207100 (A167614 (n + 4) + 3).toNat

end

end A207103.P10029770987316095907

/-!
# A207104: Number of 0..n arrays x(0..6) of 7 elements with each no smaller than the sum of its two previous neighbors modulo (n+1).

The programs for A207104, there is no canonical definition to state claims against.
-/

/-! ## A207104.P7176889434190044587

`A207100(A167487(n+5))`
-/

namespace A207104.P7176889434190044587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207100 (A167487 (n + 5)).toNat

end

end A207104.P7176889434190044587

/-!
# A207105: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207105, there is no canonical definition to state claims against.
-/

/-! ## A207105.P11217617575422607905

`A207111(∑[4*n]+1)`
-/

namespace A207105.P11217617575422607905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207105.P11217617575422607905

/-! ## A207105.P14978039516088575942

`record[A207111(A330613(n+1))]`
-/

namespace A207105.P14978039516088575942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207105.P14978039516088575942

/-! ## A207105.P10553594131068989370

`record[A003982(n)*A207111(n+1)]`
-/

namespace A207105.P10553594131068989370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207105.P10553594131068989370

/-! ## A207105.P16297518394027953717

`record[gcd(A114327(n), A207111(n+1))]`
-/

namespace A207105.P16297518394027953717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A207111 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207105.P16297518394027953717

/-!
# A207106: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207106, the canonical program `A207106.P3919217549556758509` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207106 has offset 1).

The definition of A207106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207106.P11964443596787230783

`ogf((6+12x-10x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A207106.P11964443596787230783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 12, -10] [1, -4, 6, -4, 1] n

end

end A207106.P11964443596787230783

namespace A207106

/-- `ogf((6+12x-10x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P11964443596787230783.Spec : Prop :=
  ∀ n, P11964443596787230783.a n = A207106 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11964443596787230783.correct : P11964443596787230783.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207106, Nat.add_sub_cancel, A207106.P11964443596787230783.a, A207106.P3919217549556758509.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207106

/-! ## A207106.P8430548723737949405

`4/3*(n+1)^3+8*(n+1)²-10/3*(n+1)`
-/

namespace A207106.P8430548723737949405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) + (8 * (n + 1) ^ 2 : ℚ) - (10 : ℚ) / 3 * (n + 1 : ℚ)

end

end A207106.P8430548723737949405

namespace A207106

/-- `4/3*(n+1)^3+8*(n+1)²-10/3*(n+1)` -/
def P8430548723737949405.Spec : Prop :=
  ∀ n, P8430548723737949405.a n = (A207106 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8430548723737949405.correct : P8430548723737949405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A207106, Nat.add_sub_cancel, A207106.P8430548723737949405.a, A207106.P3919217549556758509.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A207106, Nat.add_sub_cancel, A207106.P8430548723737949405.a, A207106.P3919217549556758509.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A207106

/-! ## A207106.P3919217549556758509

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=6, a(1)=36, a(2)=98, a(3)=200`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207106

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P3919217549556758509.Spec : Prop :=
  ∀ n, P3919217549556758509.a n = A207106 (n + 1)

theorem P3919217549556758509.correct : P3919217549556758509.Spec := by
  intro n
  simp only [A207106, Nat.add_sub_cancel]

end A207106

/-! ## A207106.P15288124761558654781

`2*∑[xor(3, 2*n*(n+5))]`
-/

namespace A207106.P15288124761558654781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * (n * (n + 5)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207106.P15288124761558654781

namespace A207106

/-- `2*∑[xor(3, 2*n*(n+5))]` -/
def P15288124761558654781.Spec : Prop :=
  ∀ n, (P15288124761558654781.a n : ℤ) = A207106 (n + 1)

end A207106

/-! ## A207106.P12825785211271195588

`∑[a(n-1)+8*(n+2)]` with `a(0)=6`
-/

namespace A207106.P12825785211271195588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) + 8 * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207106.P12825785211271195588

namespace A207106

/-- `∑[a(n-1)+8*(n+2)]` -/
def P12825785211271195588.Spec : Prop :=
  ∀ n, (P12825785211271195588.a n : ℤ) = A207106 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12825785211271195588.correct : P12825785211271195588.Spec := by
  sequence_tactic Tactics.keepers_merged [A207106] [A207106.P12825785211271195588.f1, A207106.P12825785211271195588.a, A207106.P3919217549556758509.a] []

end A207106

/-! ## A207106.P2999963690523285551

`2*∑[A152813(n)]`
-/

namespace A207106.P2999963690523285551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207106.P2999963690523285551

namespace A207106

/-- `2*∑[A152813(n)]` -/
def P2999963690523285551.Spec : Prop :=
  ∀ n, P2999963690523285551.a n = A207106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2999963690523285551.correct : P2999963690523285551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207106] [A207106.P2999963690523285551.f1, A207106.P2999963690523285551.a, A207106.P3919217549556758509.a] [A152813, A152813.P6849465060171849523.a]

end A207106

/-! ## A207106.P14277337984349063408

`2*∑[n*(2*n+1)+A008592(n)+3-n]`
-/

namespace A207106.P14277337984349063408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (2 * n + 1) : ℤ) + (A008592 n + 3) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207106.P14277337984349063408

namespace A207106

/-- `2*∑[n*(2*n+1)+A008592(n)+3-n]` -/
def P14277337984349063408.Spec : Prop :=
  ∀ n, P14277337984349063408.a n = A207106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14277337984349063408.correct : P14277337984349063408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207106] [A207106.P14277337984349063408.f1, A207106.P14277337984349063408.a, A207106.P3919217549556758509.a] [A008592, A008592.P4981059802862696142.a]

end A207106

/-! ## A207106.P2786780514266186162

`2*∑[A046092(n+2)-9]`
-/

namespace A207106.P2786780514266186162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 (n + 2) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207106.P2786780514266186162

namespace A207106

/-- `2*∑[A046092(n+2)-9]` -/
def P2786780514266186162.Spec : Prop :=
  ∀ n, P2786780514266186162.a n = A207106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2786780514266186162.correct : P2786780514266186162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207106] [A207106.P2786780514266186162.f1, A207106.P2786780514266186162.a, A207106.P3919217549556758509.a] [A046092, A046092.P16411658895297056450.a]

end A207106

/-!
# A207107: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207107, the canonical program `A207107.P15544332676950102871` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207107 has offset 1).

The definition of A207107 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207107.P9490328375788866179

`ogf((9+36x-44x^2+8x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A207107.P9490328375788866179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 36, -44, 8, 1] [1, -5, 10, -10, 5, -1] n

end

end A207107.P9490328375788866179

namespace A207107

/-- `ogf((9+36x-44x^2+8x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P9490328375788866179.Spec : Prop :=
  ∀ n, P9490328375788866179.a n = A207107 (n + 1)

end A207107

/-! ## A207107.P15544332676950102871

`5/12*(n+1)^4+13/2*(n+1)^3+115/12*(n+1)²-17/2*(n+1)+1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207107

/-- `5/12*(n+1)^4+13/2*(n+1)^3+115/12*(n+1)²-17/2*(n+1)+1` -/
def P15544332676950102871.Spec : Prop :=
  ∀ n, P15544332676950102871.a n = (A207107 (n + 1) : ℚ)

end A207107

/-! ## A207107.P4801895439151245104

`A207111(∑[n+4]+3)`
-/

namespace A207107.P4801895439151245104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A207107.P4801895439151245104

namespace A207107

/-- `A207111(∑[n+4]+3)` -/
def P4801895439151245104.Spec : Prop :=
  ∀ n, P4801895439151245104.a n = A207107 (n + 1)

end A207107

/-! ## A207107.P4488073912321539836

`A207938(A141214(n+1))`
-/

namespace A207107.P4488073912321539836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (A141214 (n + 1)).toNat

end

end A207107.P4488073912321539836

namespace A207107

/-- `A207938(A141214(n+1))` -/
def P4488073912321539836.Spec : Prop :=
  ∀ n, P4488073912321539836.a n = A207107 (n + 1)

end A207107

/-! ## A207107.P14152557920628739874

`A207305(A141214(n+1))`
-/

namespace A207107.P14152557920628739874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A141214 (n + 1)).toNat

end

end A207107.P14152557920628739874

namespace A207107

/-- `A207305(A141214(n+1))` -/
def P14152557920628739874.Spec : Prop :=
  ∀ n, P14152557920628739874.a n = A207107 (n + 1)

end A207107

/-!
# A207108: Number of n X 5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207108, the canonical program `A207108.P3272346236067839363` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207108 has offset 1).

The definition of A207108 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207108.P3272346236067839363

`ogf((13+91x-142x^2+48x^3+7x^4-3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207108

/-- `ogf((13+91x-142x^2+48x^3+7x^4-3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3272346236067839363.Spec : Prop :=
  ∀ n, P3272346236067839363.a n = A207108 (n + 1)

theorem P3272346236067839363.correct : P3272346236067839363.Spec := by
  intro n
  simp only [A207108, Nat.add_sub_cancel]

end A207108

/-! ## A207108.P14893886078653225298

`A207111(∑[n+5]+6)`
-/

namespace A207108.P14893886078653225298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A207108.P14893886078653225298

namespace A207108

/-- `A207111(∑[n+5]+6)` -/
def P14893886078653225298.Spec : Prop :=
  ∀ n, P14893886078653225298.a n = A207108 (n + 1)

end A207108

/-!
# A207109: Number of n X 6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207109, the canonical program `A207109.P2284097546437280983` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207109 has offset 1).

The definition of A207109 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207109.P2284097546437280983

`ogf((18+198x-386x^2+180x^3+34x^4-36x^5+6x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207109

/-- `ogf((18+198x-386x^2+180x^3+34x^4-36x^5+6x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P2284097546437280983.Spec : Prop :=
  ∀ n, P2284097546437280983.a n = A207109 (n + 1)

theorem P2284097546437280983.correct : P2284097546437280983.Spec := by
  intro n
  simp only [A207109, Nat.add_sub_cancel]

end A207109

/-! ## A207109.P15919176977393478901

`A207111(A052905(n+3))`
-/

namespace A207109.P15919176977393478901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A052905 (n + 3)).toNat

end

end A207109.P15919176977393478901

namespace A207109

/-- `A207111(A052905(n+3))` -/
def P15919176977393478901.Spec : Prop :=
  ∀ n, P15919176977393478901.a n = A207109 (n + 1)

end A207109

/-!
# A207110: Number of n X 7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207110, the canonical program `A207110.P8806281505529495411` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207110 has offset 1).

The definition of A207110 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207110.P8806281505529495411

`ogf((25+425x-901x^2+419x^3+249x^4-269x^5+79x^6-9x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207110

/-- `ogf((25+425x-901x^2+419x^3+249x^4-269x^5+79x^6-9x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P8806281505529495411.Spec : Prop :=
  ∀ n, P8806281505529495411.a n = A207110 (n + 1)

theorem P8806281505529495411.correct : P8806281505529495411.Spec := by
  intro n
  simp only [A207110, Nat.add_sub_cancel]

end A207110

/-! ## A207110.P16509985618617717702

`A207111(A055999(n+4))`
-/

namespace A207110.P16509985618617717702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A055999 (n + 4)).toNat

end

end A207110.P16509985618617717702

namespace A207110

/-- `A207111(A055999(n+4))` -/
def P16509985618617717702.Spec : Prop :=
  ∀ n, P16509985618617717702.a n = A207110 (n + 1)

end A207110

/-!
# A207111: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207111, there is no canonical definition to state claims against.
-/

/-! ## A207111.P1200326146707123117

`A207305(n+1)-A016389(A119502(n))`
-/

namespace A207111.P1200326146707123117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (n + 1) - A016389 (A119502 n).toNat

end

end A207111.P1200326146707123117

/-! ## A207111.P6399520319150648624

`A207305(n+1)-A016389(A152656(n))`
-/

namespace A207111.P6399520319150648624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (n + 1) - A016389 (A152656 n).toNat

end

end A207111.P6399520319150648624

/-! ## A207111.P3359605346765434787

`A207305(n+1)-A070204(A126331(n))`
-/

namespace A207111.P3359605346765434787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (n + 1) - A070204 (A126331 n).toNat

end

end A207111.P3359605346765434787

/-! ## A207111.P4579138576962297429

`A207305(n+1)-A014083(A017991(n))`
-/

namespace A207111.P4579138576962297429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (n + 1) - A014083 (A017991 n).toNat

end

end A207111.P4579138576962297429

/-! ## A207111.P12682718792733918495

`A207305(A242474(n+1))-A014083(n)`
-/

namespace A207111.P12682718792733918495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A242474 (n + 1)).toNat - A014083 n

end

end A207111.P12682718792733918495

/-!
# A207112: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207112, there is no canonical definition to state claims against.
-/

/-! ## A207112.P13836466102232320219

`A207111(∑[n+2]+4)`
-/

namespace A207112.P13836466102232320219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207112.P13836466102232320219

/-! ## A207112.P10502382839533784234

`record[A207111(A008795(n)+3)]`
-/

namespace A207112.P10502382839533784234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207112.P10502382839533784234

/-! ## A207112.P1624649345421916890

`A207467(A167614(n+1))`
-/

namespace A207112.P1624649345421916890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A167614 (n + 1)).toNat

end

end A207112.P1624649345421916890

/-!
# A207113: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207113, there is no canonical definition to state claims against.
-/

/-! ## A207113.P10904325170505622587

`A207111(∑[n+3]+7)`
-/

namespace A207113.P10904325170505622587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207113.P10904325170505622587

/-!
# A207114: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207114, there is no canonical definition to state claims against.
-/

/-! ## A207114.P16214941677684310961

`A207111(∑[n+4]+11)`
-/

namespace A207114.P16214941677684310961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A207114.P16214941677684310961

/-!
# A207115: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207115, there is no canonical definition to state claims against.
-/

/-! ## A207115.P14843412744844763463

`A207111(A056115(n)+21)`
-/

namespace A207115.P14843412744844763463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A056115 n + 21).toNat

end

end A207115.P14843412744844763463

/-!
# A207116: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207116, there is no canonical definition to state claims against.
-/

/-! ## A207116.P10165975618038477137

`A207111(A167487(n+5))`
-/

namespace A207116.P10165975618038477137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (A167487 (n + 5)).toNat

end

end A207116.P10165975618038477137

/-!
# A207117: Number of n X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207117, there is no canonical definition to state claims against.
-/

/-! ## A207117.P13721713652177991850

`A207123(∑[4*n]+1)`
-/

namespace A207117.P13721713652177991850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207117.P13721713652177991850

/-! ## A207117.P16231724876972368052

`record[A003982(n)*A207123(n+1)]`
-/

namespace A207117.P16231724876972368052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207117.P16231724876972368052

/-! ## A207117.P10935575924721855392

`record[A207123(n+1)*A214505(n)]`
-/

namespace A207117.P10935575924721855392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (n + 1) * A214505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207117.P10935575924721855392

/-! ## A207117.P12074609359623527320

`record[root(A207123(n+1), A027420(n))]`
-/

namespace A207117.P12074609359623527320
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A207123 (n + 1) : ℝ) ^ (1 / (A027420 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207117.P12074609359623527320

/-! ## A207117.P2158004015636802103

`record[gcd(A114327(n), A207123(n+1))]`
-/

namespace A207117.P2158004015636802103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A207123 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207117.P2158004015636802103

/-!
# A207118: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207118, the canonical program `A207118.P13697213145258039840` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207118 has offset 1).

The definition of A207118 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207118.P13697213145258039840

`ogf((6+24x+6x^2+x^3+16x^4-4x^5-20x^6+6x^7+10x^8-4x^9-2x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207118

/-- `ogf((6+24x+6x^2+x^3+16x^4-4x^5-20x^6+6x^7+10x^8-4x^9-2x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))` -/
def P13697213145258039840.Spec : Prop :=
  ∀ n, P13697213145258039840.a n = A207118 (n + 1)

theorem P13697213145258039840.correct : P13697213145258039840.Spec := by
  intro n
  simp only [A207118, Nat.add_sub_cancel]

end A207118

/-! ## A207118.P17471276244335091470

`A207403(∑[n+2]+4)`
-/

namespace A207118.P17471276244335091470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207118.P17471276244335091470

namespace A207118

/-- `A207403(∑[n+2]+4)` -/
def P17471276244335091470.Spec : Prop :=
  ∀ n, P17471276244335091470.a n = A207118 (n + 1)

end A207118

/-! ## A207118.P7102416944504455065

`A207752(A167614(n+1))`
-/

namespace A207118.P7102416944504455065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207752 (A167614 (n + 1)).toNat

end

end A207118.P7102416944504455065

namespace A207118

/-- `A207752(A167614(n+1))` -/
def P7102416944504455065.Spec : Prop :=
  ∀ n, P7102416944504455065.a n = A207118 (n + 1)

end A207118

/-! ## A207118.P3908134270430977413

`A207123(A034856(n+2))`
-/

namespace A207118.P3908134270430977413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A034856 (n + 2)).toNat

end

end A207118.P3908134270430977413

namespace A207118

/-- `A207123(A034856(n+2))` -/
def P3908134270430977413.Spec : Prop :=
  ∀ n, P3908134270430977413.a n = A207118 (n + 1)

end A207118

/-!
# A207119: Number of nX4 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207119, there is no canonical definition to state claims against.
-/

/-! ## A207119.P11465237347689906919

`A207123(A141214(n+1))`
-/

namespace A207119.P11465237347689906919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A141214 (n + 1)).toNat

end

end A207119.P11465237347689906919

/-!
# A207120: Number of nX5 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207120, there is no canonical definition to state claims against.
-/

/-! ## A207120.P2618667777553443636

`A207123(A046691(n+3))`
-/

namespace A207120.P2618667777553443636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A046691 (n + 3)).toNat

end

end A207120.P2618667777553443636

/-!
# A207121: Number of nX6 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207121, there is no canonical definition to state claims against.
-/

/-! ## A207121.P13091136533458408167

`A207123(A052905(n+3))`
-/

namespace A207121.P13091136533458408167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A052905 (n + 3)).toNat

end

end A207121.P13091136533458408167

/-!
# A207122: Number of n X 7 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207122, there is no canonical definition to state claims against.
-/

/-! ## A207122.P11689434269476872059

`A207123(A055999(n+4))`
-/

namespace A207122.P11689434269476872059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A055999 (n + 4)).toNat

end

end A207122.P11689434269476872059

/-!
# A207123: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207123, there is no canonical definition to state claims against.
-/

/-! ## A207123.P11163696653768478299

`A207752(A161953(A038722(n+1)))`
-/

namespace A207123.P11163696653768478299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207752 (A161953 (A038722 (n + 1)).toNat).toNat

end

end A207123.P11163696653768478299

/-! ## A207123.P12822740404415978430

`A207908(n+1)-A107846(A036422(n))`
-/

namespace A207123.P12822740404415978430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207908 (n + 1) - A107846 (A036422 n).toNat

end

end A207123.P12822740404415978430

/-! ## A207123.P15809441210445799499

`A208039(n+1)-A107846(A036422(n))`
-/

namespace A207123.P15809441210445799499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (n + 1) - A107846 (A036422 n).toNat

end

end A207123.P15809441210445799499

/-! ## A207123.P15482820724445205440

`or(A120648(A101479(n)), A267719(n+1))`
-/

namespace A207123.P15482820724445205440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A120648 (A101479 n).toNat) (A267719 (n + 1))

end

end A207123.P15482820724445205440

/-! ## A207123.P16407617638824387576

`A207960(n+1)+A101605(A000051(n))`
-/

namespace A207123.P16407617638824387576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207960 (n + 1) + A101605 (A000051 n).toNat

end

end A207123.P16407617638824387576

/-!
# A207124: Number of 4Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207124, there is no canonical definition to state claims against.
-/

/-! ## A207124.P7803406339667071069

`(A207070(n+1)/A038718(n+3))²`
-/

namespace A207124.P7803406339667071069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207070 (n + 1) : ℚ) / (A038718 (n + 3) : ℚ)) ^ 2

end

end A207124.P7803406339667071069

/-! ## A207124.P10617126369107706051

`A207070(n+1)/A207069(n+1)*A207070(n+1)`
-/

namespace A207124.P10617126369107706051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207070 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A207070 (n + 1) : ℚ)

end

end A207124.P10617126369107706051

/-! ## A207124.P6549408447452732862

`A207125(n+1)/A207126(n+1)*A207125(n+1)`
-/

namespace A207124.P6549408447452732862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207125 (n + 1) : ℚ) / (A207126 (n + 1) : ℚ) * (A207125 (n + 1) : ℚ)

end

end A207124.P6549408447452732862

/-! ## A207124.P15127218096705988951

`A207070(n+1)²/A207069(n+1)`
-/

namespace A207124.P15127218096705988951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207070 (n + 1) ^ 2 : ℚ) / (A207069 (n + 1) : ℚ)

end

end A207124.P15127218096705988951

/-! ## A207124.P8009574566382431668

`A207125(n+1)²/A207126(n+1)`
-/

namespace A207124.P8009574566382431668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207125 (n + 1) ^ 2 : ℚ) / (A207126 (n + 1) : ℚ)

end

end A207124.P8009574566382431668

/-!
# A207125: Number of 5 X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207125, there is no canonical definition to state claims against.
-/

/-! ## A207125.P3978656614897115808

`sqrt(A207124(n+1))*sqrt(A207126(n+1))`
-/

namespace A207125.P3978656614897115808
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207124 (n + 1) : ℝ) * Real.sqrt (A207126 (n + 1) : ℝ)

end

end A207125.P3978656614897115808

/-! ## A207125.P15774393756815002931

`sqrt(A207124(n+1)*A207126(n+1))`
-/

namespace A207125.P15774393756815002931
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207124 (n + 1) * A207126 (n + 1) : ℝ)

end

end A207125.P15774393756815002931

/-! ## A207125.P1150876783719304623

`A207123(A167499(n+3))`
-/

namespace A207125.P1150876783719304623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A167499 (n + 3)).toNat

end

end A207125.P1150876783719304623

/-!
# A207126: Number of 6Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207126, there is no canonical definition to state claims against.
-/

/-! ## A207126.P13950390587741246894

`A207071(n+1)/A207069(n+1)*A207071(n+1)`
-/

namespace A207126.P13950390587741246894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207071 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A207071 (n + 1) : ℚ)

end

end A207126.P13950390587741246894

/-! ## A207126.P15214161154729853087

`A207125(n+1)/A207124(n+1)*A207125(n+1)`
-/

namespace A207126.P15214161154729853087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207125 (n + 1) : ℚ) / (A207124 (n + 1) : ℚ) * (A207125 (n + 1) : ℚ)

end

end A207126.P15214161154729853087

/-! ## A207126.P4221691775546020815

`(A207125(n+1)/A207070(n+1))²*A207069(n+1)`
-/

namespace A207126.P4221691775546020815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207125 (n + 1) : ℚ) / (A207070 (n + 1) : ℚ)) ^ 2 * (A207069 (n + 1) : ℚ)

end

end A207126.P4221691775546020815

/-! ## A207126.P7588935739616083217

`A207071(n+1)²/A207069(n+1)`
-/

namespace A207126.P7588935739616083217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207071 (n + 1) ^ 2 : ℚ) / (A207069 (n + 1) : ℚ)

end

end A207126.P7588935739616083217

/-! ## A207126.P5075347327642902052

`A207125(n+1)²/A207124(n+1)`
-/

namespace A207126.P5075347327642902052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207125 (n + 1) ^ 2 : ℚ) / (A207124 (n + 1) : ℚ)

end

end A207126.P5075347327642902052

/-!
# A207127: Number of 7Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207127, there is no canonical definition to state claims against.
-/

/-! ## A207127.P4475216270502561435

`A207123(A167487(n+5))`
-/

namespace A207127.P4475216270502561435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207123 (A167487 (n + 5)).toNat

end

end A207127.P4475216270502561435

/-!
# A207128: Number of n X n 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207128, there is no canonical definition to state claims against.
-/

/-! ## A207128.P9429027314091511454

`A207134(∑[4*n]+1)`
-/

namespace A207128.P9429027314091511454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207128.P9429027314091511454

/-!
# A207129: Number of n X 3 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207129, there is no canonical definition to state claims against.
-/

/-! ## A207129.P992486255668473669

`A207134(∑[n+2]+4)`
-/

namespace A207129.P992486255668473669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207129.P992486255668473669

/-!
# A207130: Number of nX4 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207130, there is no canonical definition to state claims against.
-/

/-! ## A207130.P15951633893071726949

`A207134(A052905(n)+9)`
-/

namespace A207130.P15951633893071726949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (A052905 n + 9).toNat

end

end A207130.P15951633893071726949

/-!
# A207131: Number of nX5 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207131, there is no canonical definition to state claims against.
-/

/-! ## A207131.P11028975451986567576

`A207134(A374005(n+1))`
-/

namespace A207131.P11028975451986567576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (A374005 (n + 1)).toNat

end

end A207131.P11028975451986567576

/-!
# A207132: Number of nX6 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207132, there is no canonical definition to state claims against.
-/

/-! ## A207132.P1522597652599909475

`A207134(A000096(n+4)+7)`
-/

namespace A207132.P1522597652599909475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (A000096 (n + 4) + 7).toNat

end

end A207132.P1522597652599909475

/-!
# A207133: Number of nX7 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207133, there is no canonical definition to state claims against.
-/

/-! ## A207133.P18192120013826199365

`A207134(A055999(n+4))`
-/

namespace A207133.P18192120013826199365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207134 (A055999 (n + 4)).toNat

end

end A207133.P18192120013826199365

/-!
# A207134: T(n,k)=Number of nXk 0..3 arrays avoiding the pattern z z+1 z in any row or column.

The programs for A207134, there is no canonical definition to state claims against.
-/

/-! ## A207134.P16207223126419332215

`A207057(n+1)+A020987(A110148(n+1))`
-/

namespace A207134.P16207223126419332215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (n + 1) + A020987 (A110148 (n + 1)).toNat

end

end A207134.P16207223126419332215

/-! ## A207134.P2712195350716161733

`A207057(n+1)+A010054(A207050(n+1))`
-/

namespace A207134.P2712195350716161733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (n + 1) + A010054 (A207050 (n + 1)).toNat

end

end A207134.P2712195350716161733

/-! ## A207134.P2008985239206559716

`A207057(A246086(n+1))+A047999(A207050(n+1))`
-/

namespace A207134.P2008985239206559716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (A246086 (n + 1)).toNat + A047999 (A207050 (n + 1)).toNat

end

end A207134.P2008985239206559716

/-! ## A207134.P10474960107413098705

`A207057(n+1)+A101605(A000051(n))`
-/

namespace A207134.P10474960107413098705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (n + 1) + A101605 (A000051 n).toNat

end

end A207134.P10474960107413098705

/-! ## A207134.P7750425952952893094

`A207057(n+1)+A101605(A002219(n+3))`
-/

namespace A207134.P7750425952952893094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207057 (n + 1) + A101605 (A002219 (n + 3)).toNat

end

end A207134.P7750425952952893094

/-!
# A207135: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k*(n-k)) ).

The programs for A207135, there is no canonical definition to state claims against.
-/

/-! ## A207135.P7823812964091439915

`A240311(2^(n+1)-∑[n])`
-/

namespace A207135.P7823812964091439915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240311 (2 ^ (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207135.P7823812964091439915

/-!
# A207136: a(n) = Sum_{k=0..n} binomial(n^2, k*(n-k)).

The programs for A207136, the canonical program `A207136.P1248286368496291875` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207136 has offset 0).

The definition of A207136 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n², #*(n-#))]` (program `A207136.P1248286368496291875`, by `A207136.P1248286368496291875.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A207136.P1248286368496291875

`∑{#}[n, C(n², #*(n-#))]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207136

/-- `∑{#}[n, C(n², #*(n-#))]` -/
def P1248286368496291875.Spec : Prop :=
  ∀ n, (P1248286368496291875.a n : ℤ) = A207136 n

theorem P1248286368496291875.correct : P1248286368496291875.Spec := by
  intro n
  simp only [A207136]

end A207136

/-!
# A207137: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k*(n-k))*x^k ).

The programs for A207137, there is no canonical definition to state claims against.
-/

/-! ## A207137.P15779931833509681421

`floor(sqrt(A250001(n)/γ))`
-/

namespace A207137.P15779931833509681421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((A250001 n : ℝ) / Real.eulerMascheroniConstant)⌋

end

end A207137.P15779931833509681421

/-! ## A207137.P501069748512335585

`A394183(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=17`
-/

namespace A207137.P501069748512335585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4, 17] fun n a =>
  A394183 (a (n - 1)).toNat

end

end A207137.P501069748512335585

/-!
# A207138: L.g.f.: Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k*(n-k))*x^k = Sum_{n>=1} a(n)*x^n/n.

The programs for A207138, there is no canonical definition to state claims against.
-/

/-! ## A207138.P8202050486150643406

`A160544(or(1, ∏[or(1, 2^n-1)+n%2]))`
-/

namespace A207138.P8202050486150643406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((2 ^ n : ℤ) - 1) + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160544 (Int.lor 1 (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A207138.P8202050486150643406

/-!
# A207139: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n,k) * binomial(n^2,k^2) ).

The programs for A207139, there is no canonical definition to state claims against.
-/

/-! ## A207139.P12811354141986582140

`A074761(2*(n+2))*A177407(A216785(2*n+1))`
-/

namespace A207139.P12811354141986582140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074761 (2 * (n + 2)) * A177407 (A216785 (2 * n + 1)).toNat

end

end A207139.P12811354141986582140

/-!
# A207140: a(n) = Sum_{k=0..n} binomial(n,k) * binomial(n^2,k^2).

The programs for A207140, the canonical program `A207140.P13809703918249305095` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207140 has offset 0).

The definition of A207140 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(n², #²)]` (program `A207140.P13809703918249305095`, by `A207140.P13809703918249305095.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A207140.P13809703918249305095

`∑{#}[n, C(n, #)*C(n², #²)]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207140

/-- `∑{#}[n, C(n, #)*C(n², #²)]` -/
def P13809703918249305095.Spec : Prop :=
  ∀ n, (P13809703918249305095.a n : ℤ) = A207140 n

theorem P13809703918249305095.correct : P13809703918249305095.Spec := by
  intro n
  simp only [A207140]

end A207140

/-!
# A207141: Number of (n+1)X(n+1) 0..2 arrays with every 2X2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207141, there is no canonical definition to state claims against.
-/

/-! ## A207141.P12357386799578981967

`A207149(∑[4*n]+1)`
-/

namespace A207141.P12357386799578981967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207141.P12357386799578981967

/-!
# A207142: Number of (n+1) X 2 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207142, the canonical program `A207142.P2778123340469660026` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207142 has offset 1).

The definition of A207142 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 654 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207142.P9714835465398978053

`ogf((50-20x-50x^2+22x^3-3x^4-x^5-x^6+x^7)/(1-x-2x^2+2x^3))`
-/

namespace A207142.P9714835465398978053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [50, -20, -50, 22, -3, -1, -1, 1] [1, -1, -2, 2] n

end

end A207142.P9714835465398978053

namespace A207142

/-- `ogf((50-20x-50x^2+22x^3-3x^4-x^5-x^6+x^7)/(1-x-2x^2+2x^3))` -/
def P9714835465398978053.Spec : Prop :=
  ∀ n, P9714835465398978053.a n = A207142 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9714835465398978053.correct : P9714835465398978053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207142, Nat.add_sub_cancel, A207142.P9714835465398978053.a, A207142.P2778123340469660026.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207142

/-! ## A207142.P2778123340469660026

`2*a(n-2)-2` with `a(0)=50, a(1)=30, a(2)=80, a(3)=62, a(4)=159, a(5)=122, a(6)=315`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207142

/-- `2*a(n-2)-2` -/
def P2778123340469660026.Spec : Prop :=
  ∀ n, P2778123340469660026.a n = A207142 (n + 1)

theorem P2778123340469660026.correct : P2778123340469660026.Spec := by
  intro n
  simp only [A207142, Nat.add_sub_cancel]

end A207142

/-! ## A207142.P10597696173994374182

`A207149(∑[n]+1)`
-/

namespace A207142.P10597696173994374182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207142.P10597696173994374182

namespace A207142

/-- `A207149(∑[n]+1)` -/
def P10597696173994374182.Spec : Prop :=
  ∀ n, P10597696173994374182.a n = A207142 (n + 1)

end A207142

/-!
# A207143: Number of (n+1) X 3 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207143, the canonical program `A207143.P2079377569716092655` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207143 has offset 1).

The definition of A207143 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 655 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207143.P354098679771753681

`ogf((30+18x-52x^2+3x^3-x^4-x^5+x^6-x^7+x^8)/(1-x-2x^2+2x^3))`
-/

namespace A207143.P354098679771753681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [30, 18, -52, 3, -1, -1, 1, -1, 1] [1, -1, -2, 2] n

end

end A207143.P354098679771753681

namespace A207143

/-- `ogf((30+18x-52x^2+3x^3-x^4-x^5+x^6-x^7+x^8)/(1-x-2x^2+2x^3))` -/
def P354098679771753681.Spec : Prop :=
  ∀ n, P354098679771753681.a n = A207143 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P354098679771753681.correct : P354098679771753681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207143, Nat.add_sub_cancel, A207143.P354098679771753681.a, A207143.P2079377569716092655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207143

/-! ## A207143.P2079377569716092655

`2*a(n-2)-2` with `a(0)=30, a(1)=48, a(2)=56, a(3)=95, a(4)=110, a(5)=187, a(6)=218, a(7)=371`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207143

/-- `2*a(n-2)-2` -/
def P2079377569716092655.Spec : Prop :=
  ∀ n, P2079377569716092655.a n = A207143 (n + 1)

theorem P2079377569716092655.correct : P2079377569716092655.Spec := by
  intro n
  simp only [A207143, Nat.add_sub_cancel]

end A207143

/-! ## A207143.P13359312922972590118

`A207149(∑[n+1]+2)`
-/

namespace A207143.P13359312922972590118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A207143.P13359312922972590118

namespace A207143

/-- `A207149(∑[n+1]+2)` -/
def P13359312922972590118.Spec : Prop :=
  ∀ n, P13359312922972590118.a n = A207143 (n + 1)

end A207143

/-! ## A207143.P2940368184498322021

`record[A207149(A133263(round(lcm(2, n+3)/6)))]`
-/

namespace A207143.P2940368184498322021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (A133263 (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 3) : ℚ) / 6)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207143.P2940368184498322021

namespace A207143

/-- `record[A207149(A133263(round(lcm(2, n+3)/6)))]` -/
def P2940368184498322021.Spec : Prop :=
  ∀ n, P2940368184498322021.a n = A207143 (n + 1)

end A207143

/-!
# A207144: Number of (n+1) X 4 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207144, the canonical program `A207144.P6371245125674701355` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207144 has offset 1).

The definition of A207144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 652 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207144.P6371245125674701355

`ogf((80-24x-59x^2+x^3-x^4+x^5-x^6+x^7-x^8+x^9)/(1-x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207144

/-- `ogf((80-24x-59x^2+x^3-x^4+x^5-x^6+x^7-x^8+x^9)/(1-x-2x^2+2x^3))` -/
def P6371245125674701355.Spec : Prop :=
  ∀ n, P6371245125674701355.a n = A207144 (n + 1)

theorem P6371245125674701355.correct : P6371245125674701355.Spec := by
  intro n
  simp only [A207144, Nat.add_sub_cancel]

end A207144

/-! ## A207144.P12738070662706229434

`A207149(∑[n+2]+4)`
-/

namespace A207144.P12738070662706229434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207144.P12738070662706229434

namespace A207144

/-- `A207149(∑[n+2]+4)` -/
def P12738070662706229434.Spec : Prop :=
  ∀ n, P12738070662706229434.a n = A207144 (n + 1)

end A207144

/-!
# A207145: Number of (n+1) X 5 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207145, the canonical program `A207145.P14472146300898610320` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207145 has offset 1).

The definition of A207145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 653 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207145.P14472146300898610320

`ogf((62+33x-109x^2+14x^3-2x^4-4x^5+4x^6-4x^7+4x^8-4x^9+4x^10)/(1-x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207145

/-- `ogf((62+33x-109x^2+14x^3-2x^4-4x^5+4x^6-4x^7+4x^8-4x^9+4x^10)/(1-x-2x^2+2x^3))` -/
def P14472146300898610320.Spec : Prop :=
  ∀ n, P14472146300898610320.a n = A207145 (n + 1)

theorem P14472146300898610320.correct : P14472146300898610320.Spec := by
  intro n
  simp only [A207145, Nat.add_sub_cancel]

end A207145

/-! ## A207145.P7468521058496792909

`A207149(∑[n+3]+7)`
-/

namespace A207145.P7468521058496792909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207145.P7468521058496792909

namespace A207145

/-- `A207149(∑[n+3]+7)` -/
def P7468521058496792909.Spec : Prop :=
  ∀ n, P7468521058496792909.a n = A207145 (n + 1)

end A207145

/-!
# A207146: Number of (n+1) X 6 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207146, the canonical program `A207146.P10847861599443613729` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207146 has offset 1).

The definition of A207146 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 650 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207146.P10847861599443613729

`ogf((159-49x-117x^2+5x^3+2x^4-2x^5-4x^6+4x^7-4x^8+4x^9-4x^10+4x^11)/(1-x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207146

/-- `ogf((159-49x-117x^2+5x^3+2x^4-2x^5-4x^6+4x^7-4x^8+4x^9-4x^10+4x^11)/(1-x-2x^2+2x^3))` -/
def P10847861599443613729.Spec : Prop :=
  ∀ n, P10847861599443613729.a n = A207146 (n + 1)

theorem P10847861599443613729.correct : P10847861599443613729.Spec := by
  intro n
  simp only [A207146, Nat.add_sub_cancel]

end A207146

/-! ## A207146.P10233230255706422889

`A207149(∑[n+4]+11)`
-/

namespace A207146.P10233230255706422889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A207146.P10233230255706422889

namespace A207146

/-- `A207149(∑[n+4]+11)` -/
def P10233230255706422889.Spec : Prop :=
  ∀ n, P10233230255706422889.a n = A207146 (n + 1)

end A207146

/-!
# A207147: Number of (n+1) X 7 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207147, the canonical program `A207147.P2830992638762137911` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207147 has offset 1).

The definition of A207147 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 651 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207147.P2830992638762137911

`ogf((122+65x-213x^2+26x^3-2x^4+8x^5-8x^6-16x^7+16x^8-16x^9+16x^10-16x^11+16x^12)/(1-x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207147

/-- `ogf((122+65x-213x^2+26x^3-2x^4+8x^5-8x^6-16x^7+16x^8-16x^9+16x^10-16x^11+16x^12)/(1-x-2x^2+2x^3))` -/
def P2830992638762137911.Spec : Prop :=
  ∀ n, P2830992638762137911.a n = A207147 (n + 1)

theorem P2830992638762137911.correct : P2830992638762137911.Spec := by
  intro n
  simp only [A207147, Nat.add_sub_cancel]

end A207147

/-! ## A207147.P11389384892923401424

`A207149(C(n+7, 2)-n)`
-/

namespace A207147.P11389384892923401424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (Nat.choose (n + 7) 2 - n)

end

end A207147.P11389384892923401424

namespace A207147

/-- `A207149(C(n+7, 2)-n)` -/
def P11389384892923401424.Spec : Prop :=
  ∀ n, P11389384892923401424.a n = A207147 (n + 1)

end A207147

/-!
# A207148: Number of (n+1) X 8 0..2 arrays with every 2 X 2 subblock having nonzero determinant and commuting with every horizontal or vertical neighbor.

The programs for A207148, the canonical program `A207148.P9522857688629136058` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207148 has offset 1).

The definition of A207148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 648 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207148.P9522857688629136058

`ogf((315-97x-229x^2+9x^3+2x^4-2x^5+8x^6-8x^7-16x^8+16x^9-16x^10+16x^11-16x^12+16x^13)/(1-x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207148

/-- `ogf((315-97x-229x^2+9x^3+2x^4-2x^5+8x^6-8x^7-16x^8+16x^9-16x^10+16x^11-16x^12+16x^13)/(1-x-2x^2+2x^3))` -/
def P9522857688629136058.Spec : Prop :=
  ∀ n, P9522857688629136058.a n = A207148 (n + 1)

theorem P9522857688629136058.correct : P9522857688629136058.Spec := by
  intro n
  simp only [A207148, Nat.add_sub_cancel]

end A207148

/-! ## A207148.P7462314594804234815

`A207149(A056119(n)+28)`
-/

namespace A207148.P7462314594804234815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (A056119 n + 28).toNat

end

end A207148.P7462314594804234815

namespace A207148

/-- `A207149(A056119(n)+28)` -/
def P7462314594804234815.Spec : Prop :=
  ∀ n, P7462314594804234815.a n = A207148 (n + 1)

end A207148

/-! ## A207148.P12101336372679446810

`A207149(A374008(n+1))`
-/

namespace A207148.P12101336372679446810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207149 (A374008 (n + 1)).toNat

end

end A207148.P12101336372679446810

namespace A207148

/-- `A207149(A374008(n+1))` -/
def P12101336372679446810.Spec : Prop :=
  ∀ n, P12101336372679446810.a n = A207148 (n + 1)

end A207148

/-!
# A207151: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 6,3,2,0,2,0,2 for x=0,1,2,3,4,5,6.

The programs for A207151, there is no canonical definition to state claims against.
-/

/-! ## A207151.P14680536493447469806

`or(A390105(n), A390108(A002110(n)))`
-/

namespace A207151.P14680536493447469806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A390105 n) (A390108 (A002110 n).toNat)

end

end A207151.P14680536493447469806

/-!
# A207153: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 5,0,0,2,1,1,1 for x=0,1,2,3,4,5,6.

The programs for A207153, there is no canonical definition to state claims against.
-/

/-! ## A207153.P7775656693366153546

`A318286(A038883(n+1)-A318293(2*n))`
-/

namespace A207153.P7775656693366153546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318286 (A038883 (n + 1) - A318293 (2 * n)).toNat

end

end A207153.P7775656693366153546

/-!
# A207155: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 5,5,2,0,0,1,0 for x=0,1,2,3,4,5,6.

The programs for A207155, there is no canonical definition to state claims against.
-/

/-! ## A207155.P15902716743642611024

`A247815(A000182(n+1))+A003557(n+1)`
-/

namespace A207155.P15902716743642611024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247815 (A000182 (n + 1)).toNat + A003557 (n + 1)

end

end A207155.P15902716743642611024

/-!
# A207156: Number of n X n X n 0..6 triangular arrays with each element x equal to the number its neighbors equal to 5,0,1,0,0,1,1 for x=0,1,2,3,4,5,6.

The programs for A207156, there is no canonical definition to state claims against.
-/

/-! ## A207156.P8148654777553758402

`A340745(A007051(n))+A319559(3*n)`
-/

namespace A207156.P8148654777553758402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340745 (A007051 n).toNat + A319559 (3 * n)

end

end A207156.P8148654777553758402

/-!
# A207157: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 3,3,2,2,0,2,0 for x=0,1,2,3,4,5,6.

The programs for A207157, there is no canonical definition to state claims against.
-/

/-! ## A207157.P11568542362031772177

`A065114(a(n-1))-3` with `a(0)=1`
-/

namespace A207157.P11568542362031772177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A065114 (a (n - 1)).toNat - 3

end

end A207157.P11568542362031772177

/-!
# A207158: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 3,0,0,2,2,1,0 for x=0,1,2,3,4,5,6.

The programs for A207158, there is no canonical definition to state claims against.
-/

/-! ## A207158.P17752865824511908119

`A214028(A056464(3*n+2)-C(n, 2)+2)-1`
-/

namespace A207158.P17752865824511908119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214028 (A056464 (3 * n + 2) - (Nat.choose n 2 : ℤ) + 2).toNat - 1

end

end A207158.P17752865824511908119

/-!
# A207159: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 6,0,3,0,1,1,1 for x=0,1,2,3,4,5,6.

The programs for A207159, there is no canonical definition to state claims against.
-/

/-! ## A207159.P6521853314698835217

`A125140(A137099(n+1))`
-/

namespace A207159.P6521853314698835217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125140 (A137099 (n + 1)).toNat

end

end A207159.P6521853314698835217

/-!
# A207160: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 3,0,1,1,1,1,1 for x=0,1,2,3,4,5,6.

The programs for A207160, there is no canonical definition to state claims against.
-/

/-! ## A207160.P17722097394259800255

`A071335(A005258(n))+A008578(A295084(3*n+2))`
-/

namespace A207160.P17722097394259800255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071335 (A005258 n).toNat + A008578 (A295084 (3 * n + 2)).toNat

end

end A207160.P17722097394259800255

/-!
# A207161: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 3,3,0,2,0,0,0 for x=0,1,2,3,4,5,6.

The programs for A207161, there is no canonical definition to state claims against.
-/

/-! ## A207161.P15061121585937895859

`∑[or(n, n*A271078(2*n+3)+1)]`
-/

namespace A207161.P15061121585937895859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) * A271078 (2 * n + 3) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207161.P15061121585937895859

/-!
# A207162: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 1,3,2,2,0,0,0 for x=0,1,2,3,4,5,6.

The programs for A207162, there is no canonical definition to state claims against.
-/

/-! ## A207162.P9592290748994264685

`A157227((n+1)*(n^n+1)+1)`
-/

namespace A207162.P9592290748994264685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157227 ((n + 1) * (n ^ n + 1) + 1)

end

end A207162.P9592290748994264685

/-!
# A207163: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 3,5,0,2,0,0,0 for x=0,1,2,3,4,5,6.

The programs for A207163, there is no canonical definition to state claims against.
-/

/-! ## A207163.P1644204085109837140

`A287106(C(∑[n*a(n-1)], 2)+1)` with `a(0)=1`
-/

namespace A207163.P1644204085109837140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287106 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + 1)

end

end A207163.P1644204085109837140

/-!
# A207164: Number of n X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207164, there is no canonical definition to state claims against.
-/

/-! ## A207164.P8910562133870856099

`A207169((n+1)²+n²)`
-/

namespace A207164.P8910562133870856099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 ((n + 1) ^ 2 + n ^ 2)

end

end A207164.P8910562133870856099

/-! ## A207164.P4648232904848842214

`record[A207169(A003602((n+1)²))]`
-/

namespace A207164.P4648232904848842214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A003602 ((n + 1) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207164.P4648232904848842214

/-! ## A207164.P15985735787726801324

`record[A003982(n)*A207169(n+1)]`
-/

namespace A207164.P15985735787726801324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207169 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207164.P15985735787726801324

/-! ## A207164.P1142064860118174033

`record[gcd(A049581(n), A207169(n+1))]`
-/

namespace A207164.P1142064860118174033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A207169 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207164.P1142064860118174033

/-!
# A207165: Number of n X 4 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207165, the canonical program `A207165.P13083579432290033482` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207165 has offset 1).

The definition of A207165 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207165.P3001851762619366351

`ogf((9+45x-9x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A207165.P3001851762619366351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 45, -9, 9] [1, -4, 6, -4, 1] n

end

end A207165.P3001851762619366351

namespace A207165

/-- `ogf((9+45x-9x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3001851762619366351.Spec : Prop :=
  ∀ n, P3001851762619366351.a n = A207165 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3001851762619366351.correct : P3001851762619366351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207165, Nat.add_sub_cancel, A207165.P3001851762619366351.a, A207165.P13083579432290033482.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207165

/-! ## A207165.P2584039449262997924

`9*(n+1)^3+9*(n+1)-9`
-/

namespace A207165.P2584039449262997924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * (n + 1) ^ 3 + 9 * (n + 1) : ℤ) - 9

end

end A207165.P2584039449262997924

namespace A207165

/-- `9*(n+1)^3+9*(n+1)-9` -/
def P2584039449262997924.Spec : Prop :=
  ∀ n, P2584039449262997924.a n = A207165 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2584039449262997924.correct : P2584039449262997924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A207165, Nat.add_sub_cancel, A207165.P2584039449262997924.a, A207165.P13083579432290033482.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A207165, Nat.add_sub_cancel, A207165.P2584039449262997924.a, A207165.P13083579432290033482.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A207165

/-! ## A207165.P13083579432290033482

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=9, a(1)=81, a(2)=261, a(3)=603`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207165

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13083579432290033482.Spec : Prop :=
  ∀ n, P13083579432290033482.a n = A207165 (n + 1)

theorem P13083579432290033482.correct : P13083579432290033482.Spec := by
  intro n
  simp only [A207165, Nat.add_sub_cancel]

end A207165

/-! ## A207165.P13156493549408419787

`((n+1)^3+n)/tan(acot(9))`
-/

namespace A207165.P13156493549408419787
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 + n : ℝ) / Real.tan (SequenceMachineLib.acot (9 : ℝ))

end

end A207165.P13156493549408419787

namespace A207165

/-- `((n+1)^3+n)/tan(acot(9))` -/
def P13156493549408419787.Spec : Prop :=
  ∀ n, P13156493549408419787.a n = (A207165 (n + 1) : ℝ)

end A207165

/-! ## A207165.P12153549926867923528

`9*lcm(n+1, (n+1)²+1)-9`
-/

namespace A207165.P12153549926867923528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * Nat.lcm (n + 1) ((n + 1) ^ 2 + 1) : ℤ) - 9

end

end A207165.P12153549926867923528

namespace A207165

/-- `9*lcm(n+1, (n+1)²+1)-9` -/
def P12153549926867923528.Spec : Prop :=
  ∀ n, P12153549926867923528.a n = A207165 (n + 1)

end A207165

/-! ## A207165.P11783257153995804887

`lcm(3, 9*((n+1)*(n+1)²+n))`
-/

namespace A207165.P11783257153995804887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (9 * ((n + 1) * (n + 1) ^ 2 + n))

end

end A207165.P11783257153995804887

namespace A207165

/-- `lcm(3, 9*((n+1)*(n+1)²+n))` -/
def P11783257153995804887.Spec : Prop :=
  ∀ n, (P11783257153995804887.a n : ℤ) = A207165 (n + 1)

end A207165

/-! ## A207165.P15330736275917747592

`or(1, 9*((n+1)*(n+1)²+n))`
-/

namespace A207165.P15330736275917747592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (9 * ((n + 1) * (n + 1) ^ 2 + n))

end

end A207165.P15330736275917747592

namespace A207165

/-- `or(1, 9*((n+1)*(n+1)²+n))` -/
def P15330736275917747592.Spec : Prop :=
  ∀ n, (P15330736275917747592.a n : ℤ) = A207165 (n + 1)

end A207165

/-!
# A207166: Number of n X 5 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207166, the canonical program `A207166.P3474687207536709266` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207166 has offset 1).

The definition of A207166 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207166.P3474687207536709266

`ogf((13+104x-91x^2+52x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207166

/-- `ogf((13+104x-91x^2+52x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3474687207536709266.Spec : Prop :=
  ∀ n, P3474687207536709266.a n = A207166 (n + 1)

theorem P3474687207536709266.correct : P3474687207536709266.Spec := by
  intro n
  simp only [A207166, Nat.add_sub_cancel]

end A207166

/-! ## A207166.P11822868969645669488

`13/4*(n+1)^4+13/2*(n+1)^3+117/4*(n+1)²-26*(n+1)`
-/

namespace A207166.P11822868969645669488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 : ℚ) / 4 * ((n + 1) ^ 4 : ℚ) + (13 : ℚ) / 2 * ((n + 1) ^ 3 : ℚ) + (117 : ℚ) / 4 * ((n + 1) ^ 2 : ℚ) - (26 * (n + 1) : ℚ)

end

end A207166.P11822868969645669488

namespace A207166

/-- `13/4*(n+1)^4+13/2*(n+1)^3+117/4*(n+1)²-26*(n+1)` -/
def P11822868969645669488.Spec : Prop :=
  ∀ n, P11822868969645669488.a n = (A207166 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11822868969645669488.correct : P11822868969645669488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207166, Nat.add_sub_cancel, A207166.P11822868969645669488.a, A207166.P3474687207536709266.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207166

/-! ## A207166.P3744090723237496232

`A207169(∑[n+5]+6)`
-/

namespace A207166.P3744090723237496232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A207166.P3744090723237496232

namespace A207166

/-- `A207169(∑[n+5]+6)` -/
def P3744090723237496232.Spec : Prop :=
  ∀ n, P3744090723237496232.a n = A207166 (n + 1)

end A207166

/-!
# A207167: Number of n X 6 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207167, the canonical program `A207167.P5271499395511050161` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207167 has offset 1).

The definition of A207167 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207167.P3965181927733416567

`ogf((19+266x-133x^2-38x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A207167.P3965181927733416567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [19, 266, -133, -38] [1, -5, 10, -10, 5, -1] n

end

end A207167.P3965181927733416567

namespace A207167

/-- `ogf((19+266x-133x^2-38x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3965181927733416567.Spec : Prop :=
  ∀ n, P3965181927733416567.a n = A207167 (n + 1)

end A207167

/-! ## A207167.P5271499395511050161

`19/4*(n+1)^4+95/2*(n+1)^3-57/4*(n+1)²-19*(n+1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207167

/-- `19/4*(n+1)^4+95/2*(n+1)^3-57/4*(n+1)²-19*(n+1)` -/
def P5271499395511050161.Spec : Prop :=
  ∀ n, P5271499395511050161.a n = (A207167 (n + 1) : ℚ)

end A207167

/-! ## A207167.P176114999111687110

`A207169(A052905(n+3))`
-/

namespace A207167.P176114999111687110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A052905 (n + 3)).toNat

end

end A207167.P176114999111687110

namespace A207167

/-- `A207169(A052905(n+3))` -/
def P176114999111687110.Spec : Prop :=
  ∀ n, P176114999111687110.a n = A207167 (n + 1)

end A207167

/-!
# A207168: Number of n X 7 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207168, the canonical program `A207168.P5864783168302044448` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207168 has offset 1).

The definition of A207168 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207168.P1978875228971498934

`ogf((28+644x+168x^2-28x^3+28x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A207168.P1978875228971498934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [28, 644, 168, -28, 28] [1, -5, 10, -10, 5, -1] n

end

end A207168.P1978875228971498934

namespace A207168

/-- `ogf((28+644x+168x^2-28x^3+28x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1978875228971498934.Spec : Prop :=
  ∀ n, P1978875228971498934.a n = A207168 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1978875228971498934.correct : P1978875228971498934.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207168, Nat.add_sub_cancel, A207168.P1978875228971498934.a, A207168.P5864783168302044448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207168

/-! ## A207168.P5864783168302044448

`35*(n+1)^4+42*(n+1)^3+7*(n+1)²-84*(n+1)+28`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207168

/-- `35*(n+1)^4+42*(n+1)^3+7*(n+1)²-84*(n+1)+28` -/
def P5864783168302044448.Spec : Prop :=
  ∀ n, P5864783168302044448.a n = A207168 (n + 1)

theorem P5864783168302044448.correct : P5864783168302044448.Spec := by
  intro n
  simp only [A207168, Nat.add_sub_cancel]

end A207168

/-! ## A207168.P12001022986429619423

`A207169(A055999(n+4))`
-/

namespace A207168.P12001022986429619423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A055999 (n + 4)).toNat

end

end A207168.P12001022986429619423

namespace A207168

/-- `A207169(A055999(n+4))` -/
def P12001022986429619423.Spec : Prop :=
  ∀ n, P12001022986429619423.a n = A207168 (n + 1)

end A207168

/-!
# A207169: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207169, there is no canonical definition to state claims against.
-/

/-! ## A207169.P10223735689804421010

`A207024(n+1)+A184955(n)%3`
-/

namespace A207169.P10223735689804421010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207024 (n + 1) + Int.tmod (A184955 n) 3

end

end A207169.P10223735689804421010

/-! ## A207169.P15426839799334106328

`A207024(n+1)+A055641(A005246(n))`
-/

namespace A207169.P15426839799334106328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207024 (n + 1) + A055641 (A005246 n).toNat

end

end A207169.P15426839799334106328

/-! ## A207169.P16627233313023234559

`A207024(n+1)+A102683(A001629(n))`
-/

namespace A207169.P16627233313023234559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207024 (n + 1) + A102683 (A001629 n).toNat

end

end A207169.P16627233313023234559

/-! ## A207169.P3556848067631241325

`A207024(n+1)+A102683(A030239(n))`
-/

namespace A207169.P3556848067631241325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207024 (n + 1) + A102683 (A030239 n).toNat

end

end A207169.P3556848067631241325

/-! ## A207169.P17557509455957794254

`A207024(n+1)+A101637(A046630(n))`
-/

namespace A207169.P17557509455957794254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207024 (n + 1) + A101637 (A046630 n).toNat

end

end A207169.P17557509455957794254

/-!
# A207170: Number of 2 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207170, the canonical program `A207170.P11924759969179906070` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207170 has offset 1).

The definition of A207170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A207170.P11924759969179906070

`ogf((4+12x+16x^2+17x^3-9x^5-5x^6)/(1-x-x^2-3x^3-x^4+x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207170

/-- `ogf((4+12x+16x^2+17x^3-9x^5-5x^6)/(1-x-x^2-3x^3-x^4+x^5+x^6))` -/
def P11924759969179906070.Spec : Prop :=
  ∀ n, P11924759969179906070.a n = A207170 (n + 1)

theorem P11924759969179906070.correct : P11924759969179906070.Spec := by
  intro n
  simp only [A207170, Nat.add_sub_cancel]

end A207170

/-! ## A207170.P6521229310725427396

`a(n-1)+a(n-2)+3*a(n-3)+a(n-4)-a(n-5)-a(n-6)` with `a(0)=4, a(1)=16, a(2)=36, a(3)=81, a(4)=169, a(5)=361, a(6)=784`
-/

namespace A207170.P6521229310725427396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 16, 36, 81, 169, 361, 784] fun n a =>
  a (n - 1) + a (n - 2) + 3 * a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6)

end

end A207170.P6521229310725427396

namespace A207170

/-- `a(n-1)+a(n-2)+3*a(n-3)+a(n-4)-a(n-5)-a(n-6)` -/
def P6521229310725427396.Spec : Prop :=
  ∀ n, P6521229310725427396.a n = A207170 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6521229310725427396.correct : P6521229310725427396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207170, Nat.add_sub_cancel, A207170.P6521229310725427396.a, A207170.P11924759969179906070.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207170

/-! ## A207170.P18342951190791344645

`∑[a(n-1)+a(n-3)]²` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A207170.P18342951190791344645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2, 3, 4] fun n f1 =>
  f1 (n - 1) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207170.P18342951190791344645

namespace A207170

/-- `∑[a(n-1)+a(n-3)]²` -/
def P18342951190791344645.Spec : Prop :=
  ∀ n, (P18342951190791344645.a n : ℤ) = A207170 (n + 1)

end A207170

/-! ## A207170.P5192619162589337940

`(1-A128424(n+3))²`
-/

namespace A207170.P5192619162589337940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A128424 (n + 3)) ^ 2

end

end A207170.P5192619162589337940

namespace A207170

/-- `(1-A128424(n+3))²` -/
def P5192619162589337940.Spec : Prop :=
  ∀ n, P5192619162589337940.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P15255860167436162057

`Δ[A257442(n+2)/3]²`
-/

namespace A207170.P15255860167436162057
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257442 (n + 2) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A207170.P15255860167436162057

namespace A207170

/-- `Δ[A257442(n+2)/3]²` -/
def P15255860167436162057.Spec : Prop :=
  ∀ n, P15255860167436162057.a n = (A207170 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15255860167436162057.correct : P15255860167436162057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207170] [A207170.P15255860167436162057.f1, A207170.P15255860167436162057.a, A207170.P11924759969179906070.a] [A257442, A257442.P4188754951773174610.a]

end A207170

/-! ## A207170.P12877356613645018981

`(A000930(n+4)-floor(acot(n)))²`
-/

namespace A207170.P12877356613645018981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000930 (n + 4) - ⌊SequenceMachineLib.acot (n : ℝ)⌋) ^ 2

end

end A207170.P12877356613645018981

namespace A207170

/-- `(A000930(n+4)-floor(acot(n)))²` -/
def P12877356613645018981.Spec : Prop :=
  ∀ n, P12877356613645018981.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P12387737539742946356

`A233247(A009005(n+1))`
-/

namespace A207170.P12387737539742946356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233247 (A009005 (n + 1)).toNat

end

end A207170.P12387737539742946356

namespace A207170

/-- `A233247(A009005(n+1))` -/
def P12387737539742946356.Spec : Prop :=
  ∀ n, P12387737539742946356.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P9081073335542735977

`∑[A068921(A233583(n+1))]²`
-/

namespace A207170.P9081073335542735977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (A233583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207170.P9081073335542735977

namespace A207170

/-- `∑[A068921(A233583(n+1))]²` -/
def P9081073335542735977.Spec : Prop :=
  ∀ n, P9081073335542735977.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P10745016427155300900

`∑[A068921(A289207(n)+2)]²`
-/

namespace A207170.P10745016427155300900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (A289207 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207170.P10745016427155300900

namespace A207170

/-- `∑[A068921(A289207(n)+2)]²` -/
def P10745016427155300900.Spec : Prop :=
  ∀ n, P10745016427155300900.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P5603137016299243388

`Δ[A020721(n)-A057427(n)]²`
-/

namespace A207170.P5603137016299243388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020721 n - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A207170.P5603137016299243388

namespace A207170

/-- `Δ[A020721(n)-A057427(n)]²` -/
def P5603137016299243388.Spec : Prop :=
  ∀ n, P5603137016299243388.a n = A207170 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5603137016299243388.correct : P5603137016299243388.Spec := by
  sequence_tactic Tactics.window7_closers_references [A207170] [A207170.P5603137016299243388.f1, A207170.P5603137016299243388.a, A207170.P11924759969179906070.a] [A020721, A020721.P2221786006227013851.a, A057427, A057427.P17645173493419391152.a, A020711, A020711.P16790827519031027951.a]

end A207170

/-! ## A207170.P3905549147455148359

`(A003410(n)+A000930(n+2))²`
-/

namespace A207170.P3905549147455148359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003410 n + A000930 (n + 2)) ^ 2

end

end A207170.P3905549147455148359

namespace A207170

/-- `(A003410(n)+A000930(n+2))²` -/
def P3905549147455148359.Spec : Prop :=
  ∀ n, P3905549147455148359.a n = A207170 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3905549147455148359.correct : P3905549147455148359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207170] [A207170.P3905549147455148359.a, A207170.P11924759969179906070.a] [A000930, A000930.P1809025983395262284.a, A003410, A003410.P14524727469238702388.a]

end A207170

/-! ## A207170.P17521953197305833648

`(A036453(n+1)+∑[A000930(n+1)])²`
-/

namespace A207170.P17521953197305833648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036453 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207170.P17521953197305833648

namespace A207170

/-- `(A036453(n+1)+∑[A000930(n+1)])²` -/
def P17521953197305833648.Spec : Prop :=
  ∀ n, P17521953197305833648.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P2784078195809357825

`Δ[A091225(2*(n+1))+A020721(n)]²`
-/

namespace A207170.P2784078195809357825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1)) + A020721 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A207170.P2784078195809357825

namespace A207170

/-- `Δ[A091225(2*(n+1))+A020721(n)]²` -/
def P2784078195809357825.Spec : Prop :=
  ∀ n, P2784078195809357825.a n = A207170 (n + 1)

end A207170

/-! ## A207170.P12434749288412252283

`A208496(n+1)/A209220(n+1)*A208496(n+1)`
-/

namespace A207170.P12434749288412252283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208496 (n + 1) : ℚ) / (A209220 (n + 1) : ℚ) * (A208496 (n + 1) : ℚ)

end

end A207170.P12434749288412252283

namespace A207170

/-- `A208496(n+1)/A209220(n+1)*A208496(n+1)` -/
def P12434749288412252283.Spec : Prop :=
  ∀ n, P12434749288412252283.a n = (A207170 (n + 1) : ℚ)

end A207170

/-! ## A207170.P7631128070628770702

`A208496(n+1)/A209221(n+1)*A208497(n+1)`
-/

namespace A207170.P7631128070628770702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208496 (n + 1) : ℚ) / (A209221 (n + 1) : ℚ) * (A208497 (n + 1) : ℚ)

end

end A207170.P7631128070628770702

namespace A207170

/-- `A208496(n+1)/A209221(n+1)*A208497(n+1)` -/
def P7631128070628770702.Spec : Prop :=
  ∀ n, P7631128070628770702.a n = (A207170 (n + 1) : ℚ)

end A207170

/-! ## A207170.P11455642178118346563

`A208497(n+1)/A209222(n+1)*A208497(n+1)`
-/

namespace A207170.P11455642178118346563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208497 (n + 1) : ℚ) / (A209222 (n + 1) : ℚ) * (A208497 (n + 1) : ℚ)

end

end A207170.P11455642178118346563

namespace A207170

/-- `A208497(n+1)/A209222(n+1)*A208497(n+1)` -/
def P11455642178118346563.Spec : Prop :=
  ∀ n, P11455642178118346563.a n = (A207170 (n + 1) : ℚ)

end A207170

/-! ## A207170.P10263116598108261459

`(A208496(n+1)/A209221(n+1))²*A209222(n+1)`
-/

namespace A207170.P10263116598108261459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A208496 (n + 1) : ℚ) / (A209221 (n + 1) : ℚ)) ^ 2 * (A209222 (n + 1) : ℚ)

end

end A207170.P10263116598108261459

namespace A207170

/-- `(A208496(n+1)/A209221(n+1))²*A209222(n+1)` -/
def P10263116598108261459.Spec : Prop :=
  ∀ n, P10263116598108261459.a n = (A207170 (n + 1) : ℚ)

end A207170

/-! ## A207170.P11528720916173031120

`A208496(n+1)*A208496(n+1)/A209220(n+1)`
-/

namespace A207170.P11528720916173031120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208496 (n + 1) * A208496 (n + 1) : ℚ) / (A209220 (n + 1) : ℚ)

end

end A207170.P11528720916173031120

namespace A207170

/-- `A208496(n+1)*A208496(n+1)/A209220(n+1)` -/
def P11528720916173031120.Spec : Prop :=
  ∀ n, P11528720916173031120.a n = (A207170 (n + 1) : ℚ)

end A207170

/-!
# A207171: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207171, the canonical program `A207171.P16350690852176843373` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207171 has offset 1).

The definition of A207171 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207171.P16350690852176843373

`ogf((6+30x+54x^2+117x^3+27x^4-36x^5-203x^6-134x^7+28x^8+120x^9+16x^10)/(1-x-9x^3-2x^4-2x^5+12x^6+8x^7-8x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207171

/-- `ogf((6+30x+54x^2+117x^3+27x^4-36x^5-203x^6-134x^7+28x^8+120x^9+16x^10)/(1-x-9x^3-2x^4-2x^5+12x^6+8x^7-8x^9))` -/
def P16350690852176843373.Spec : Prop :=
  ∀ n, P16350690852176843373.a n = A207171 (n + 1)

theorem P16350690852176843373.correct : P16350690852176843373.Spec := by
  intro n
  simp only [A207171, Nat.add_sub_cancel]

end A207171

/-! ## A207171.P3671279805593224391

`sqrt(A207170(n+1))*sqrt(A208014(n+1))`
-/

namespace A207171.P3671279805593224391
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207170 (n + 1) : ℝ) * Real.sqrt (A208014 (n + 1) : ℝ)

end

end A207171.P3671279805593224391

namespace A207171

/-- `sqrt(A207170(n+1))*sqrt(A208014(n+1))` -/
def P3671279805593224391.Spec : Prop :=
  ∀ n, P3671279805593224391.a n = (A207171 (n + 1) : ℝ)

end A207171

/-! ## A207171.P11448939072956319248

`sqrt(A207170(n+1)*A208014(n+1))`
-/

namespace A207171.P11448939072956319248
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207170 (n + 1) * A208014 (n + 1) : ℝ)

end

end A207171.P11448939072956319248

namespace A207171

/-- `sqrt(A207170(n+1)*A208014(n+1))` -/
def P11448939072956319248.Spec : Prop :=
  ∀ n, P11448939072956319248.a n = (A207171 (n + 1) : ℝ)

end A207171

/-! ## A207171.P4094453396557924401

`A207169(∑[n+2]+4)`
-/

namespace A207171.P4094453396557924401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207171.P4094453396557924401

namespace A207171

/-- `A207169(∑[n+2]+4)` -/
def P4094453396557924401.Spec : Prop :=
  ∀ n, P4094453396557924401.a n = A207171 (n + 1)

end A207171

/-! ## A207171.P3283456294114713001

`A208013(A167614(n+1))`
-/

namespace A207171.P3283456294114713001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A167614 (n + 1)).toNat

end

end A207171.P3283456294114713001

namespace A207171

/-- `A208013(A167614(n+1))` -/
def P3283456294114713001.Spec : Prop :=
  ∀ n, P3283456294114713001.a n = A207171 (n + 1)

end A207171

/-!
# A207172: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207172, the canonical program `A207172.P3374080424736171214` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207172 has offset 1).

The definition of A207172 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 225 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207172.P3374080424736171214

`ogf((8+56x+104x^2+331x^3+153x^4-60x^5-819x^6-828x^7-54x^8+837x^9+324x^10)/(1-x-13x^3-3x^4-3x^5+27x^6+18x^7-27x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207172

/-- `ogf((8+56x+104x^2+331x^3+153x^4-60x^5-819x^6-828x^7-54x^8+837x^9+324x^10)/(1-x-13x^3-3x^4-3x^5+27x^6+18x^7-27x^9))` -/
def P3374080424736171214.Spec : Prop :=
  ∀ n, P3374080424736171214.a n = A207172 (n + 1)

theorem P3374080424736171214.correct : P3374080424736171214.Spec := by
  intro n
  simp only [A207172, Nat.add_sub_cancel]

end A207172

/-! ## A207172.P12439089794122139027

`A207170(n+1)/A207171(n+1)*A208015(n+1)`
-/

namespace A207172.P12439089794122139027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207170 (n + 1) : ℚ) / (A207171 (n + 1) : ℚ) * (A208015 (n + 1) : ℚ)

end

end A207172.P12439089794122139027

namespace A207172

/-- `A207170(n+1)/A207171(n+1)*A208015(n+1)` -/
def P12439089794122139027.Spec : Prop :=
  ∀ n, P12439089794122139027.a n = (A207172 (n + 1) : ℚ)

end A207172

/-! ## A207172.P2053288468169589242

`sqrt(A207170(n+1))*sqrt(A208016(n+1))`
-/

namespace A207172.P2053288468169589242
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207170 (n + 1) : ℝ) * Real.sqrt (A208016 (n + 1) : ℝ)

end

end A207172.P2053288468169589242

namespace A207172

/-- `sqrt(A207170(n+1))*sqrt(A208016(n+1))` -/
def P2053288468169589242.Spec : Prop :=
  ∀ n, P2053288468169589242.a n = (A207172 (n + 1) : ℝ)

end A207172

/-! ## A207172.P10845073768940368519

`sqrt(A207170(n+1)*A208016(n+1))`
-/

namespace A207172.P10845073768940368519
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207170 (n + 1) * A208016 (n + 1) : ℝ)

end

end A207172.P10845073768940368519

namespace A207172

/-- `sqrt(A207170(n+1)*A208016(n+1))` -/
def P10845073768940368519.Spec : Prop :=
  ∀ n, P10845073768940368519.a n = (A207172 (n + 1) : ℝ)

end A207172

/-! ## A207172.P12884292697659514917

`A207169(∑[n+3]+7)`
-/

namespace A207172.P12884292697659514917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207172.P12884292697659514917

namespace A207172

/-- `A207169(∑[n+3]+7)` -/
def P12884292697659514917.Spec : Prop :=
  ∀ n, P12884292697659514917.a n = A207172 (n + 1)

end A207172

/-!
# A207173: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207173, there is no canonical definition to state claims against.
-/

/-! ## A207173.P7188310629650059296

`A207169(A167499(n+3))`
-/

namespace A207173.P7188310629650059296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A167499 (n + 3)).toNat

end

end A207173.P7188310629650059296

/-!
# A207174: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207174, there is no canonical definition to state claims against.
-/

/-! ## A207174.P17945018498223970979

`A207169(A166136(4+n))`
-/

namespace A207174.P17945018498223970979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A166136 (4 + n)).toNat

end

end A207174.P17945018498223970979

/-!
# A207175: Number of 7 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207175, there is no canonical definition to state claims against.
-/

/-! ## A207175.P753577840384063500

`A207169(A056119(n)+28)`
-/

namespace A207175.P753577840384063500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207169 (A056119 n + 28).toNat

end

end A207175.P753577840384063500

/-!
# A207176: Number of n X n 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207176, there is no canonical definition to state claims against.
-/

/-! ## A207176.P14726052840070509564

`A207182(∑[4*n]+1)`
-/

namespace A207176.P14726052840070509564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207176.P14726052840070509564

/-! ## A207176.P17736186189542102162

`record[A003982(n)*A207182(n+1)]`
-/

namespace A207176.P17736186189542102162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207176.P17736186189542102162

/-! ## A207176.P14073248661090633878

`record[root(A207182(n+1), A331886(n))]`
-/

namespace A207176.P14073248661090633878
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A207182 (n + 1) : ℝ) ^ (1 / (A331886 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207176.P14073248661090633878

/-! ## A207176.P5068600684602612529

`record[gcd(A037012(n), A207182(n+1))]`
-/

namespace A207176.P5068600684602612529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A207182 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207176.P5068600684602612529

/-! ## A207176.P8110646754987545005

`record[A077606(n+1)*A207182(n+1)]`
-/

namespace A207176.P8110646754987545005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A207182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207176.P8110646754987545005

/-!
# A207177: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207177, the canonical program `A207177.P11735086119938843775` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207177 has offset 1).

The definition of A207177 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207177.P11735086119938843775

`ogf((7+21x+31x^2+25x^3+2x^4-4x^5-3x^6-x^7)/(1-4x-2x^2-12x^3-23x^4-6x^5+x^6+2x^7+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207177

/-- `ogf((7+21x+31x^2+25x^3+2x^4-4x^5-3x^6-x^7)/(1-4x-2x^2-12x^3-23x^4-6x^5+x^6+2x^7+x^8))` -/
def P11735086119938843775.Spec : Prop :=
  ∀ n, P11735086119938843775.a n = A207177 (n + 1)

theorem P11735086119938843775.correct : P11735086119938843775.Spec := by
  intro n
  simp only [A207177, Nat.add_sub_cancel]

end A207177

/-! ## A207177.P12038610123697563685

`A207182(∑[n+3]+1)`
-/

namespace A207177.P12038610123697563685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207177.P12038610123697563685

namespace A207177

/-- `A207182(∑[n+3]+1)` -/
def P12038610123697563685.Spec : Prop :=
  ∀ n, P12038610123697563685.a n = A207177 (n + 1)

end A207177

/-!
# A207178: Number of nX4 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207178, there is no canonical definition to state claims against.
-/

/-! ## A207178.P13917634136220639580

`A207182(A141214(n+1))`
-/

namespace A207178.P13917634136220639580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A141214 (n + 1)).toNat

end

end A207178.P13917634136220639580

/-!
# A207179: Number of nX5 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207179, there is no canonical definition to state claims against.
-/

/-! ## A207179.P1560557779861401188

`A207182(Δ[A264443(n)])`
-/

namespace A207179.P1560557779861401188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (f1 (n + 1) - f1 n).toNat

end

end A207179.P1560557779861401188

/-!
# A207180: Number of nX6 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207180, there is no canonical definition to state claims against.
-/

/-! ## A207180.P11977602399006239965

`A207182(A052905(n+3))`
-/

namespace A207180.P11977602399006239965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A052905 (n + 3)).toNat

end

end A207180.P11977602399006239965

/-!
# A207181: Number of nX7 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207181, there is no canonical definition to state claims against.
-/

/-! ## A207181.P2853071419497313770

`A207182(eq[4, A219347(n)])`
-/

namespace A207181.P2853071419497313770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207181.P2853071419497313770

/-!
# A207182: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207182, there is no canonical definition to state claims against.
-/

/-! ## A207182.P2289258951403850458

`A207088(n+1)+A025465(A276658(n))`
-/

namespace A207182.P2289258951403850458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1) + A025465 (A276658 n).toNat

end

end A207182.P2289258951403850458

/-! ## A207182.P3596947144107386758

`A207088(n+1)+A186747(A156565(n))`
-/

namespace A207182.P3596947144107386758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1) + A186747 (A156565 n).toNat

end

end A207182.P3596947144107386758

/-! ## A207182.P15700942154718950236

`A207088(n+1)+A186747(A156582(n))`
-/

namespace A207182.P15700942154718950236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1) + A186747 (A156582 n).toNat

end

end A207182.P15700942154718950236

/-! ## A207182.P18049435354411507609

`A207088(n+1)+A172534(A344391(n))`
-/

namespace A207182.P18049435354411507609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1) + A172534 (A344391 n).toNat

end

end A207182.P18049435354411507609

/-! ## A207182.P13512139078944325609

`A207088(n+1)-A178798(A100861(n))`
-/

namespace A207182.P13512139078944325609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207088 (n + 1) - A178798 (A100861 n).toNat

end

end A207182.P13512139078944325609

/-!
# A207183: Number of 4Xn 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207183, there is no canonical definition to state claims against.
-/

/-! ## A207183.P10561462454226320226

`A207182(A141214(n)+7)`
-/

namespace A207183.P10561462454226320226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A141214 n + 7).toNat

end

end A207183.P10561462454226320226

/-!
# A207184: Number of 5Xn 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207184, there is no canonical definition to state claims against.
-/

/-! ## A207184.P5509602229925799669

`A207182(A155212(n)+13)`
-/

namespace A207184.P5509602229925799669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A155212 n + 13).toNat

end

end A207184.P5509602229925799669

/-!
# A207185: Number of 6Xn 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207185, there is no canonical definition to state claims against.
-/

/-! ## A207185.P14481767800073083559

`A207182(A166136(n+4))`
-/

namespace A207185.P14481767800073083559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A166136 (n + 4)).toNat

end

end A207185.P14481767800073083559

/-!
# A207186: Number of 7Xn 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically.

The programs for A207186, there is no canonical definition to state claims against.
-/

/-! ## A207186.P16833998693740370758

`A207182(A056119(n)+28)`
-/

namespace A207186.P16833998693740370758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207182 (A056119 n + 28).toNat

end

end A207186.P16833998693740370758

/-!
# A207187: Numbers matching polynomials y(k,x) that have x+1 as a factor; see Comments.

The programs for A207187, there is no canonical definition to state claims against.
-/

/-! ## A207187.P15786225641065191164

`or(A285530(A067982(n)), A285531(2*(n+1)))`
-/

namespace A207187.P15786225641065191164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A285530 (A067982 n).toNat) (A285531 (2 * (n + 1)))

end

end A207187.P15786225641065191164

/-! ## A207187.P15884949304593234750

`or(A065333(A309505(n+2)), A285531(2*(n+1)))`
-/

namespace A207187.P15884949304593234750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A065333 (A309505 (n + 2)).toNat) (A285531 (2 * (n + 1)))

end

end A207187.P15884949304593234750

/-! ## A207187.P6840721434575591086

`or(A131929(A002182(2*n+1)), A285531(2*(n+1)))`
-/

namespace A207187.P6840721434575591086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A131929 (A002182 (2 * n + 1)).toNat) (A285531 (2 * (n + 1)))

end

end A207187.P6840721434575591086

/-!
# A207188: Numbers matching polynomials y(k,x) that have x as a factor; see Comments.

The programs for A207188, there is no canonical definition to state claims against.
-/

/-! ## A207188.P8442505613227109086

`comp[∑[2*T(n-1,k)]]+n+2` with `a(0)=3`
-/

namespace A207188.P8442505613227109086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  2 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + (n + 2)

end

end A207188.P8442505613227109086

/-! ## A207188.P3793469106677154610

`comp[∑[3*2^n]]+n+2`
-/

namespace A207188.P3793469106677154610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * 2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + (n + 2)

end

end A207188.P3793469106677154610

/-! ## A207188.P3692912083072887461

`∑[char[∑[A015915(n+1)]]+2]`
-/

namespace A207188.P3692912083072887461
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207188.P3692912083072887461

/-! ## A207188.P17672270387010509274

`∑[char[∑[A056874(1+n)]]+2]`
-/

namespace A207188.P17672270387010509274
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056874 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207188.P17672270387010509274

/-! ## A207188.P6250729590032106956

`A003056(A336426(2*n+3)*n+5)`
-/

namespace A207188.P6250729590032106956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A336426 (2 * n + 3) * (n : ℤ) + 5).toNat

end

end A207188.P6250729590032106956

/-!
# A207189: Numbers matching polynomials y(k,x) that have x-1 as a factor; see Comments.

The programs for A207189, there is no canonical definition to state claims against.
-/

/-! ## A207189.P1503774220821901836

`∑[gcd(2*T(n-1,k-1), T(n-1,k))]+2` with `a(0)=3, a(1)=1`
-/

namespace A207189.P1503774220821901836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  Nat.gcd (2 * SequenceMachineLib.triUpLeft f1 n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A207189.P1503774220821901836

/-! ## A207189.P4515986343803862835

`A083058(A136318(2+n))`
-/

namespace A207189.P4515986343803862835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083058 (A136318 (2 + n)).toNat

end

end A207189.P4515986343803862835

/-! ## A207189.P7029947455613940208

`A140513(1+n)+∑[A059268(n)]`
-/

namespace A207189.P7029947455613940208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 (1 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207189.P7029947455613940208

/-! ## A207189.P3357970755145672086

`A288349(1+n)+A140513(n+1)`
-/

namespace A207189.P3357970755145672086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288349 (1 + n) + A140513 (n + 1)

end

end A207189.P3357970755145672086

/-! ## A207189.P3818692619825855761

`A288349(n+2)+A130328(n+1)`
-/

namespace A207189.P3818692619825855761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288349 (n + 2) + A130328 (n + 1)

end

end A207189.P3818692619825855761

/-! ## A207189.P16978412519855898482

`A271709(n+1)+∑[A130321(n+1)]`
-/

namespace A207189.P16978412519855898482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271709 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207189.P16978412519855898482

/-! ## A207189.P13126580221558339251

`∑[A130321(n+1)]+A131816(n+1)+1`
-/

namespace A207189.P13126580221558339251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A131816 (n + 1) + 1)

end

end A207189.P13126580221558339251

/-! ## A207189.P17274110266255454585

`A140513(n+1)+∑[A000079(A002262(n))]`
-/

namespace A207189.P17274110266255454585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207189.P17274110266255454585

/-! ## A207189.P10760496715116970535

`A140513(n+1)+∑[A013609(n)/A007318(n)]`
-/

namespace A207189.P10760496715116970535
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013609 n : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140513 (n + 1) : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207189.P10760496715116970535

/-! ## A207189.P12668313211280864518

`A173786(n+1)+A288349(n+1)+A173787(n+1)`
-/

namespace A207189.P12668313211280864518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 (n + 1) + (A288349 (n + 1) + A173787 (n + 1))

end

end A207189.P12668313211280864518

/-!
# A207191: Numbers that match even polynomials among the monic polynomials over {-1,0,1}, ordered as at A206821.

The programs for A207191, there is no canonical definition to state claims against.
-/

/-! ## A207191.P1582745895464541000

`A109964(A207192(n+1))`
-/

namespace A207191.P1582745895464541000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109964 (A207192 (n + 1)).toNat

end

end A207191.P1582745895464541000

/-!
# A207192: Numbers that match odd polynomials among the monic polynomials over {-1,0,1}, ordered as at A206821.

The programs for A207192, there is no canonical definition to state claims against.
-/

/-! ## A207192.P9067160156936696440

`A207188(A207191(n+1)+ceil(sin(n)²))`
-/

namespace A207192.P9067160156936696440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207188 (A207191 (n + 1) + ⌈Real.sin (n : ℝ) ^ 2⌉).toNat

end

end A207192.P9067160156936696440

/-!
# A207193: Auxiliary function for computing the Carmichael lambda function (A002322).

The programs for A207193, there is no canonical definition to state claims against.
-/

/-! ## A207193.P7413307435453300294

`A002322(A000961(1+n))`
-/

namespace A207193.P7413307435453300294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (A000961 (1 + n)).toNat

end

end A207193.P7413307435453300294

/-! ## A207193.P11731628213338333327

`A328925(A000961(n+1))`
-/

namespace A207193.P11731628213338333327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328925 (A000961 (n + 1)).toNat

end

end A207193.P11731628213338333327

/-!
# A207195: Number of n X n 0..2 arrays avoiding the pattern z-1 z-1 z in any row or column.

The programs for A207195, there is no canonical definition to state claims against.
-/

/-! ## A207195.P5018284840289936608

`A207201((n+1)²+n²)`
-/

namespace A207195.P5018284840289936608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 ((n + 1) ^ 2 + n ^ 2)

end

end A207195.P5018284840289936608

/-!
# A207196: Number of nX3 0..2 arrays avoiding the pattern z-1 z-1 z in any row or column.

The programs for A207196, there is no canonical definition to state claims against.
-/

/-! ## A207196.P9518378418825272626

`A207201(∑[n+2]+4)`
-/

namespace A207196.P9518378418825272626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207196.P9518378418825272626

/-!
# A207197: Number of nX4 0..2 arrays avoiding the pattern z-1 z-1 z in any row or column.

The programs for A207197, there is no canonical definition to state claims against.
-/

/-! ## A207197.P1471693103854579758

`A207201(A141214(n)+7)`
-/

namespace A207197.P1471693103854579758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 (A141214 n + 7).toNat

end

end A207197.P1471693103854579758

/-! ## A207197.P13580287654280480400

`A207201(A141214(n+1))`
-/

namespace A207197.P13580287654280480400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 (A141214 (n + 1)).toNat

end

end A207197.P13580287654280480400

/-!
# A207198: Number of nX5 0..2 arrays avoiding the pattern z-1 z-1 z in any row or column.

The programs for A207198, there is no canonical definition to state claims against.
-/

/-! ## A207198.P12110154125826430699

`A207201(Δ[A264443(n)])`
-/

namespace A207198.P12110154125826430699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 (f1 (n + 1) - f1 n).toNat

end

end A207198.P12110154125826430699

/-!
# A207199: Number of nX6 0..2 arrays avoiding the pattern z-1 z-1 z in any row or column.

The programs for A207199, there is no canonical definition to state claims against.
-/

/-! ## A207199.P18343641301280556305

`A207201(A374007(n+1))`
-/

namespace A207199.P18343641301280556305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207201 (A374007 (n + 1)).toNat

end

end A207199.P18343641301280556305

