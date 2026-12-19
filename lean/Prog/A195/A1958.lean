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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C009
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A195800: Number of triangular nXnXn 0..3 arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195800, there is no canonical definition to state claims against.
-/

/-! ## A195800.P6063062142410504586

`A195805(∑[n+3]+1)`
-/

namespace A195800.P6063062142410504586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A195800.P6063062142410504586

/-!
# A195801: Number of triangular nXnXn 0..4 arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195801, there is no canonical definition to state claims against.
-/

/-! ## A195801.P14999070546844768143

`A195805((n+7)*(n+2)/2)`
-/

namespace A195801.P14999070546844768143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (SequenceMachineLib.roundAway (((n + 7) * (n + 2) : ℚ) / 2)).toNat

end

end A195801.P14999070546844768143

/-!
# A195802: Number of triangular nXnXn 0..5 arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195802, there is no canonical definition to state claims against.
-/

/-! ## A195802.P5226605514975995268

`A195805(∑[n+5]+6)`
-/

namespace A195802.P5226605514975995268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A195802.P5226605514975995268

/-!
# A195803: Number of triangular nXnXn 0..6 arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195803, there is no canonical definition to state claims against.
-/

/-! ## A195803.P6382859749877204333

`A195805(A052905(n+3))`
-/

namespace A195803.P6382859749877204333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (A052905 (n + 3)).toNat

end

end A195803.P6382859749877204333

/-!
# A195804: Number of triangular nXnXn 0..7 arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195804, there is no canonical definition to state claims against.
-/

/-! ## A195804.P10851756036243755050

`A279029(A220181(n)-A055941(n))`
-/

namespace A195804.P10851756036243755050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279029 (A220181 n - A055941 n).toNat

end

end A195804.P10851756036243755050

/-!
# A195806: Number of triangular of a 5 X 5 X 5 0..n arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195806, there is no canonical definition to state claims against.
-/

/-! ## A195806.P4295645260417438713

`A195805(∑[n+4]+11)`
-/

namespace A195806.P4295645260417438713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A195806.P4295645260417438713

/-!
# A195807: Number of triangular of a 6X6X6 0..n arrays with all rows and diagonals having the same length having the same sum, with corners zero.

The programs for A195807, there is no canonical definition to state claims against.
-/

/-! ## A195807.P13052082644162042973

`A195805(A166136(n+4))`
-/

namespace A195807.P13052082644162042973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195805 (A166136 (n + 4)).toNat

end

end A195807.P13052082644162042973

/-!
# A195814: Numbers k which use half of the ten digits such that they have at least one factorization k=p*q that uses remaining half of the digits that are not in k.

The programs for A195814, there is no canonical definition to state claims against.
-/

/-! ## A195814.P1291916715210962744

`∩[A253172(n+1), A370970(n+1)]`
-/

namespace A195814.P1291916715210962744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195814.P1291916715210962744

/-! ## A195814.P7022168203423353863

`∩[A253172(n+1), A372259(n+1)]`
-/

namespace A195814.P7022168203423353863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195814.P7022168203423353863

/-! ## A195814.P13945854822767836219

`∩[A253173(n+1), A370970(n+1)]`
-/

namespace A195814.P13945854822767836219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253173 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195814.P13945854822767836219

/-! ## A195814.P8970048639378561624

`∩[A253173(n+1), A372259(n+1)]`
-/

namespace A195814.P8970048639378561624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253173 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195814.P8970048639378561624

/-! ## A195814.P12594420361337767290

`A253173(A077168(n))`
-/

namespace A195814.P12594420361337767290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253173 (A077168 n).toNat

end

end A195814.P12594420361337767290

/-!
# A195815: Numbers k such that 2*(3^k-2*k)+1 is prime.

The programs for A195815, there is no canonical definition to state claims against.
-/

/-! ## A195815.P8989706871314239444

`∑[A100664(A003242(n))]`
-/

namespace A195815.P8989706871314239444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100664 (A003242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195815.P8989706871314239444

/-! ## A195815.P9848529067511858272

`∑[A100664(A050342(n))]`
-/

namespace A195815.P9848529067511858272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100664 (A050342 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195815.P9848529067511858272

/-!
# A195817: Multiples of 10 and odd numbers interleaved.

The programs for A195817, the canonical program `A195817.P10868073384841186219` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195817 has offset 0).

The definition of A195817 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195817.P10868073384841186219

`(2*(-1)^n+3)*n`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195817

/-- `(2*(-1)^n+3)*n` -/
def P10868073384841186219.Spec : Prop :=
  ∀ n, P10868073384841186219.a n = A195817 n

theorem P10868073384841186219.correct : P10868073384841186219.Spec := by
  intro n
  simp only [A195817]

end A195817

/-! ## A195817.P16779220086309054929

`ogf((x+10x^2+x^3)/(1-2x^2+x^4))`
-/

namespace A195817.P16779220086309054929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 10, 1] [1, 0, -2, 0, 1] n

end

end A195817.P16779220086309054929

namespace A195817

/-- `ogf((x+10x^2+x^3)/(1-2x^2+x^4))` -/
def P16779220086309054929.Spec : Prop :=
  ∀ n, P16779220086309054929.a n = A195817 n

/-- Found by the tactic `generating_function`. -/
theorem P16779220086309054929.correct : P16779220086309054929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195817, Nat.add_sub_cancel, A195817.P16779220086309054929.a, A195817.P10868073384841186219.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195817

/-! ## A195817.P8463678486141846838

`a(n-2)*n/(n-2)` with `a(0)=0, a(1)=1, a(2)=10`
-/

namespace A195817.P8463678486141846838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 10] fun n a =>
  a (n - 2) * (n : ℚ) / ((n : ℤ) - 2 : ℚ)

end

end A195817.P8463678486141846838

namespace A195817

/-- `a(n-2)*n/(n-2)` -/
def P8463678486141846838.Spec : Prop :=
  ∀ n, P8463678486141846838.a n = (A195817 n : ℚ)

end A195817

/-! ## A195817.P13141203332247587207

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=10, a(3)=3`
-/

namespace A195817.P13141203332247587207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 10, 3] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A195817.P13141203332247587207

namespace A195817

/-- `2*a(n-2)-a(n-4)` -/
def P13141203332247587207.Spec : Prop :=
  ∀ n, P13141203332247587207.a n = A195817 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13141203332247587207.correct : P13141203332247587207.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A195817, Nat.add_sub_cancel, A195817.P13141203332247587207.a, A195817.P10868073384841186219.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h2 := ih (m + 2) (by omega)
      have h4 := ih m (by omega)
      simp only [A195817, Nat.add_sub_cancel, A195817.P13141203332247587207.a, A195817.P10868073384841186219.a, SequenceMachineLib.memo_apply] at h2 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega, show m + 2 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h2 h4 ⊢
      rw [h2, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195817

/-! ## A195817.P14237614361331273989

`gcd(5, n%2)*n`
-/

namespace A195817.P14237614361331273989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 5 (n % 2) * n

end

end A195817.P14237614361331273989

namespace A195817

/-- `gcd(5, n%2)*n` -/
def P14237614361331273989.Spec : Prop :=
  ∀ n, (P14237614361331273989.a n : ℤ) = A195817 n

end A195817

/-! ## A195817.P5013630445113344870

`n*or(1, gcd(2, n)²)`
-/

namespace A195817.P5013630445113344870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 1 (Nat.gcd 2 n ^ 2)

end

end A195817.P5013630445113344870

namespace A195817

/-- `n*or(1, gcd(2, n)²)` -/
def P5013630445113344870.Spec : Prop :=
  ∀ n, (P5013630445113344870.a n : ℤ) = A195817 n

end A195817

/-! ## A195817.P14687551343663383781

`n*(4-Δ[xor(1, n)])`
-/

namespace A195817.P14687551343663383781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (4 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A195817.P14687551343663383781

namespace A195817

/-- `n*(4-Δ[xor(1, n)])` -/
def P14687551343663383781.Spec : Prop :=
  ∀ n, P14687551343663383781.a n = A195817 n

end A195817

/-! ## A195817.P10857421349028543174

`Δ[or(1, -n)²]+n`
-/

namespace A195817.P10857421349028543174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A195817.P10857421349028543174

namespace A195817

/-- `Δ[or(1, -n)²]+n` -/
def P10857421349028543174.Spec : Prop :=
  ∀ n, P10857421349028543174.a n = A195817 n

end A195817

/-! ## A195817.P3196759023040500641

`n*5^((n+1)%2)`
-/

namespace A195817.P3196759023040500641
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 5 ^ ((n + 1) % 2)

end

end A195817.P3196759023040500641

namespace A195817

/-- `n*5^((n+1)%2)` -/
def P3196759023040500641.Spec : Prop :=
  ∀ n, (P3196759023040500641.a n : ℤ) = A195817 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3196759023040500641.correct : P3196759023040500641.Spec := by
  sequence_tactic Tactics.keepers_merged [A195817] [A195817.P3196759023040500641.a, A195817.P10868073384841186219.a] []

end A195817

/-! ## A195817.P2424851116460461115

`n/5^((1-n)%2)`
-/

namespace A195817.P2424851116460461115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (5 : ℚ) ^ (Int.tmod (1 - (n : ℤ)) 2 : ℤ)

end

end A195817.P2424851116460461115

namespace A195817

/-- `n/5^((1-n)%2)` -/
def P2424851116460461115.Spec : Prop :=
  ∀ n, P2424851116460461115.a n = (A195817 n : ℚ)

end A195817

/-! ## A195817.P3127846685971519764

`n*5^and(1, n+1)`
-/

namespace A195817.P3127846685971519764
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 5 ^ Nat.land 1 (n + 1)

end

end A195817.P3127846685971519764

namespace A195817

/-- `n*5^and(1, n+1)` -/
def P3127846685971519764.Spec : Prop :=
  ∀ n, (P3127846685971519764.a n : ℤ) = A195817 n

end A195817

/-! ## A195817.P4013187644734377634

`n/5^(and(1, n)-1)`
-/

namespace A195817.P4013187644734377634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (5 : ℚ) ^ ((Nat.land 1 n : ℤ) - 1 : ℤ)

end

end A195817.P4013187644734377634

namespace A195817

/-- `n/5^(and(1, n)-1)` -/
def P4013187644734377634.Spec : Prop :=
  ∀ n, P4013187644734377634.a n = (A195817 n : ℚ)

end A195817

/-! ## A195817.P11204089064861738668

`n*C(5, (n+3)%2)`
-/

namespace A195817.P11204089064861738668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose 5 ((n + 3) % 2)

end

end A195817.P11204089064861738668

namespace A195817

/-- `n*C(5, (n+3)%2)` -/
def P11204089064861738668.Spec : Prop :=
  ∀ n, (P11204089064861738668.a n : ℤ) = A195817 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11204089064861738668.correct : P11204089064861738668.Spec := by
  sequence_tactic Tactics.keepers_merged [A195817] [A195817.P11204089064861738668.a, A195817.P10868073384841186219.a] []

end A195817

/-! ## A195817.P12594044868695632734

`n*C(5, and(1, n+1))`
-/

namespace A195817.P12594044868695632734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose 5 (Nat.land 1 (n + 1))

end

end A195817.P12594044868695632734

namespace A195817

/-- `n*C(5, and(1, n+1))` -/
def P12594044868695632734.Spec : Prop :=
  ∀ n, (P12594044868695632734.a n : ℤ) = A195817 n

end A195817

/-! ## A195817.P8938401212372815726

`n/5^-and(1, n+1)`
-/

namespace A195817.P8938401212372815726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (5 : ℚ) ^ (-(Nat.land 1 (n + 1) : ℤ) : ℤ)

end

end A195817.P8938401212372815726

namespace A195817

/-- `n/5^-and(1, n+1)` -/
def P8938401212372815726.Spec : Prop :=
  ∀ n, P8938401212372815726.a n = (A195817 n : ℚ)

end A195817

/-! ## A195817.P16243247998660660685

`n*∏[1/a(n-1)]` with `a(0)=5`
-/

namespace A195817.P16243247998660660685
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [5] fun n f1 =>
  1 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A195817.P16243247998660660685

namespace A195817

/-- `n*∏[1/a(n-1)]` -/
def P16243247998660660685.Spec : Prop :=
  ∀ n, P16243247998660660685.a n = (A195817 n : ℚ)

end A195817

/-! ## A195817.P14980223331012974576

`abs(n*or(-5, (2*n)²))`
-/

namespace A195817.P14980223331012974576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * Int.lor (-5) ((2 * n) ^ 2 : ℤ)|

end

end A195817.P14980223331012974576

namespace A195817

/-- `abs(n*or(-5, (2*n)²))` -/
def P14980223331012974576.Spec : Prop :=
  ∀ n, P14980223331012974576.a n = A195817 n

end A195817

/-! ## A195817.P2134436677438367211

`-(n*or(-5, (2*n)²))`
-/

namespace A195817.P2134436677438367211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n : ℤ) * Int.lor (-5) ((2 * n) ^ 2 : ℤ))

end

end A195817.P2134436677438367211

namespace A195817

/-- `-(n*or(-5, (2*n)²))` -/
def P2134436677438367211.Spec : Prop :=
  ∀ n, P2134436677438367211.a n = A195817 n

end A195817

/-! ## A195817.P3301569934252919060

`n-Δ[-or(1, n-1)²]`
-/

namespace A195817.P3301569934252919060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.lor 1 ((n : ℤ) - 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A195817.P3301569934252919060

namespace A195817

/-- `n-Δ[-or(1, n-1)²]` -/
def P3301569934252919060.Spec : Prop :=
  ∀ n, P3301569934252919060.a n = A195817 n

end A195817

/-! ## A195817.P16848691522358451300

`n*∑[-a(n-1)]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A195817.P16848691522358451300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195817.P16848691522358451300

namespace A195817

/-- `n*∑[-a(n-1)]` -/
def P16848691522358451300.Spec : Prop :=
  ∀ n, P16848691522358451300.a n = A195817 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16848691522358451300.correct : P16848691522358451300.Spec := by
  sequence_tactic Tactics.keepers_merged [A195817] [A195817.P16848691522358451300.f1, A195817.P16848691522358451300.a, A195817.P10868073384841186219.a] []

end A195817

/-!
# A195818: Generalized 14-gonal numbers: m*(6*m-5), m = 0,+1,-1,+2,-2,+3,-3,...

The programs for A195818, the canonical program `A195818.P14363076419104856052` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195818 has offset 0).

The definition of A195818 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195818.P14363076419104856052

`ogf((x+10x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195818

/-- `ogf((x+10x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14363076419104856052.Spec : Prop :=
  ∀ n, P14363076419104856052.a n = A195818 n

theorem P14363076419104856052.correct : P14363076419104856052.Spec := by
  intro n
  simp only [A195818]

end A195818

/-! ## A195818.P7135348003811503779

`(3*n*(n+1)+(2*n+1)*(-1)^n-1)/2`
-/

namespace A195818.P7135348003811503779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n * (n + 1) : ℤ) + (2 * n + 1 : ℤ) * (-1) ^ n - 1 : ℚ) / 2

end

end A195818.P7135348003811503779

namespace A195818

/-- `(3*n*(n+1)+(2*n+1)*(-1)^n-1)/2` -/
def P7135348003811503779.Spec : Prop :=
  ∀ n, P7135348003811503779.a n = (A195818 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7135348003811503779.correct : P7135348003811503779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195818, Nat.add_sub_cancel, A195818.P7135348003811503779.a, A195818.P14363076419104856052.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195818

/-! ## A195818.P7272110073636987978

`∑[gcd(5, n%2)*n]`
-/

namespace A195818.P7272110073636987978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 5 (n % 2) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P7272110073636987978

namespace A195818

/-- `∑[gcd(5, n%2)*n]` -/
def P7272110073636987978.Spec : Prop :=
  ∀ n, (P7272110073636987978.a n : ℤ) = A195818 n

end A195818

/-! ## A195818.P2825019307695553100

`or(1, n)²+∑[n]-1`
-/

namespace A195818.P2825019307695553100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 n ^ 2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A195818.P2825019307695553100

namespace A195818

/-- `or(1, n)²+∑[n]-1` -/
def P2825019307695553100.Spec : Prop :=
  ∀ n, P2825019307695553100.a n = A195818 n

end A195818

/-! ## A195818.P74607698987216875

`∑[n*or(1, gcd(2, n)²)]`
-/

namespace A195818.P74607698987216875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 1 (Nat.gcd 2 n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P74607698987216875

namespace A195818

/-- `∑[n*or(1, gcd(2, n)²)]` -/
def P74607698987216875.Spec : Prop :=
  ∀ n, (P74607698987216875.a n : ℤ) = A195818 n

end A195818

/-! ## A195818.P6251607426031976469

`∑[n*5^and(1, n+1)]`
-/

namespace A195818.P6251607426031976469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 5 ^ Nat.land 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P6251607426031976469

namespace A195818

/-- `∑[n*5^and(1, n+1)]` -/
def P6251607426031976469.Spec : Prop :=
  ∀ n, (P6251607426031976469.a n : ℤ) = A195818 n

end A195818

/-! ## A195818.P2118453968662773703

`or(1, n)*comp[3*n]-1`
-/

namespace A195818.P2118453968662773703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 1

end

end A195818.P2118453968662773703

namespace A195818

/-- `or(1, n)*comp[3*n]-1` -/
def P2118453968662773703.Spec : Prop :=
  ∀ n, P2118453968662773703.a n = A195818 n

end A195818

/-! ## A195818.P2896785058913675260

`∑[n*(∑[2-a(n-1)]-n)]` with `a(0)=5`
-/

namespace A195818.P2896785058913675260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f2 =>
  2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P2896785058913675260

namespace A195818

/-- `∑[n*(∑[2-a(n-1)]-n)]` -/
def P2896785058913675260.Spec : Prop :=
  ∀ n, P2896785058913675260.a n = A195818 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2896785058913675260.correct : P2896785058913675260.Spec := by
  sequence_tactic Tactics.keepers_merged [A195818] [A195818.P2896785058913675260.f2, A195818.P2896785058913675260.f1, A195818.P2896785058913675260.a, A195818.P14363076419104856052.a] []

end A195818

/-! ## A195818.P16975170208607000373

`∑[A195817(n)]`
-/

namespace A195818.P16975170208607000373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195817 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P16975170208607000373

namespace A195818

/-- `∑[A195817(n)]` -/
def P16975170208607000373.Spec : Prop :=
  ∀ n, P16975170208607000373.a n = A195818 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16975170208607000373.correct : P16975170208607000373.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195818, Nat.add_sub_cancel, A195818.P16975170208607000373.f1, A195818.P16975170208607000373.a, A195818.P14363076419104856052.a, A195817, A195817.P10868073384841186219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 10, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195818

/-! ## A195818.P4960947358936624749

`∑[n*A176260(n)]`
-/

namespace A195818.P4960947358936624749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A176260 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195818.P4960947358936624749

namespace A195818

/-- `∑[n*A176260(n)]` -/
def P4960947358936624749.Spec : Prop :=
  ∀ n, P4960947358936624749.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4960947358936624749.correct : P4960947358936624749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P4960947358936624749.f1, A195818.P4960947358936624749.a, A195818.P14363076419104856052.a] [A176260, A176260.P750230549755017519.a]

end A195818

/-! ## A195818.P10586273628041239214

`A036499(n+1)-1`
-/

namespace A195818.P10586273628041239214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036499 (n + 1) - 1

end

end A195818.P10586273628041239214

namespace A195818

/-- `A036499(n+1)-1` -/
def P10586273628041239214.Spec : Prop :=
  ∀ n, P10586273628041239214.a n = A195818 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10586273628041239214.correct : P10586273628041239214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195818, Nat.add_sub_cancel, A195818.P10586273628041239214.a, A195818.P14363076419104856052.a, A036499, A036499.P1326911873480367785.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 10, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195818

/-! ## A195818.P5888428125821032040

`∑[A035877(n)-n]-1`
-/

namespace A195818.P5888428125821032040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035877 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A195818.P5888428125821032040

namespace A195818

/-- `∑[A035877(n)-n]-1` -/
def P5888428125821032040.Spec : Prop :=
  ∀ n, P5888428125821032040.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5888428125821032040.correct : P5888428125821032040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P5888428125821032040.f1, A195818.P5888428125821032040.a, A195818.P14363076419104856052.a] [A035877, A035877.P6331753513219580889.a]

end A195818

/-! ## A195818.P235283863721749203

`2*A074377(n)-∑[n]`
-/

namespace A195818.P235283863721749203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074377 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A195818.P235283863721749203

namespace A195818

/-- `2*A074377(n)-∑[n]` -/
def P235283863721749203.Spec : Prop :=
  ∀ n, P235283863721749203.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P235283863721749203.correct : P235283863721749203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P235283863721749203.f1, A195818.P235283863721749203.a, A195818.P14363076419104856052.a] [A074377, A074377.P7456188805974773570.a]

end A195818

/-! ## A195818.P12031929686999999850

`A195143(n)-a(n-1)` with `a(0)=0`
-/

namespace A195818.P12031929686999999850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A195143 n - a (n - 1)

end

end A195818.P12031929686999999850

namespace A195818

/-- `A195143(n)-a(n-1)` -/
def P12031929686999999850.Spec : Prop :=
  ∀ n, P12031929686999999850.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12031929686999999850.correct : P12031929686999999850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P12031929686999999850.a, A195818.P14363076419104856052.a] [A195143, A195143.P2466939833330599990.a]

end A195818

/-! ## A195818.P12003935863106061897

`A014493(n+1)-(∑[n]+1)`
-/

namespace A195818.P12003935863106061897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014493 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A195818.P12003935863106061897

namespace A195818

/-- `A014493(n+1)-(∑[n]+1)` -/
def P12003935863106061897.Spec : Prop :=
  ∀ n, P12003935863106061897.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12003935863106061897.correct : P12003935863106061897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P12003935863106061897.f1, A195818.P12003935863106061897.a, A195818.P14363076419104856052.a] [A014493, A014493.P3969749634927987271.a]

end A195818

/-! ## A195818.P7334050924148974262

`A193868(n+1)-(∑[n]+2)`
-/

namespace A195818.P7334050924148974262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193868 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℕ) : ℤ)

end

end A195818.P7334050924148974262

namespace A195818

/-- `A193868(n+1)-(∑[n]+2)` -/
def P7334050924148974262.Spec : Prop :=
  ∀ n, P7334050924148974262.a n = A195818 n

end A195818

/-! ## A195818.P336745456265060669

`comp[3*n]*A109613(n)-1`
-/

namespace A195818.P336745456265060669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) * A109613 n - 1

end

end A195818.P336745456265060669

namespace A195818

/-- `comp[3*n]*A109613(n)-1` -/
def P336745456265060669.Spec : Prop :=
  ∀ n, P336745456265060669.a n = A195818 n

end A195818

/-! ## A195818.P13808499712214320621

`a(n-1)+n*A021070(n)` with `a(0)=0`
-/

namespace A195818.P13808499712214320621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℤ) * A021070 n

end

end A195818.P13808499712214320621

namespace A195818

/-- `a(n-1)+n*A021070(n)` -/
def P13808499712214320621.Spec : Prop :=
  ∀ n, P13808499712214320621.a n = A195818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13808499712214320621.correct : P13808499712214320621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195818] [A195818.P13808499712214320621.a, A195818.P14363076419104856052.a] [A021070, A021070.P5480795898501616420.a]

end A195818

/-! ## A195818.P3504623721024999366

`A195162(n)+A110660(n)`
-/

namespace A195818.P3504623721024999366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195162 n + A110660 n

end

end A195818.P3504623721024999366

namespace A195818

/-- `A195162(n)+A110660(n)` -/
def P3504623721024999366.Spec : Prop :=
  ∀ n, P3504623721024999366.a n = A195818 n

end A195818

/-! ## A195818.P17221572473935241113

`A024966(n)-A014494(n)`
-/

namespace A195818.P17221572473935241113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024966 n - A014494 n

end

end A195818.P17221572473935241113

namespace A195818

/-- `A024966(n)-A014494(n)` -/
def P17221572473935241113.Spec : Prop :=
  ∀ n, P17221572473935241113.a n = A195818 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17221572473935241113.correct : P17221572473935241113.Spec := by
  sequence_tactic Tactics.window7_closers_references [A195818] [A195818.P17221572473935241113.a, A195818.P14363076419104856052.a] [A014494, A014494.P4970245120649333827.a, A024966, A024966.P13655130601022367739.a]

end A195818

/-!
# A195819: Multiples of 29.

The programs for A195819, the canonical program `A195819.P17425551630920011679` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195819 has offset 0).

The definition of A195819 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A195819.anchor (n : ℕ) : A195819 n = 29 * n` in `Proof.A195.A195819`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195819.P17425551630920011679

`29*n`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195819

/-- `29*n` -/
def P17425551630920011679.Spec : Prop :=
  ∀ n, (P17425551630920011679.a n : ℤ) = A195819 n

theorem P17425551630920011679.correct : P17425551630920011679.Spec := by
  intro n
  simp only [A195819]

end A195819

/-!
# A195820: Total number of smallest parts in all partitions of n that do not contain 1 as a part.

The programs for A195820, there is no canonical definition to state claims against.
-/

/-! ## A195820.P1392726540829279862

`A092269(n+1)-A000070(n)`
-/

namespace A195820.P1392726540829279862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - A000070 n

end

end A195820.P1392726540829279862

/-! ## A195820.P12009458336802759714

`A092269(1+n)-∑[A000041(n)]`
-/

namespace A195820.P12009458336802759714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195820.P12009458336802759714

/-! ## A195820.P12709791087727873993

`A220479(n+1)+Δ[A000041(n)]`
-/

namespace A195820.P12709791087727873993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220479 (n + 1) + (f1 (n + 1) - f1 n)

end

end A195820.P12709791087727873993

/-! ## A195820.P11889676296598380821

`Δ[A096541(n)]-A195821(n+1)`
-/

namespace A195820.P11889676296598380821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A195821 (n + 1)

end

end A195820.P11889676296598380821

/-! ## A195820.P12340851536640863494

`A092269(n+1)%∑[A000041(n)]`
-/

namespace A195820.P12340851536640863494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092269 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195820.P12340851536640863494

/-! ## A195820.P12285107941590125264

`A220479(n+1)+A002865(n+1)`
-/

namespace A195820.P12285107941590125264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220479 (n + 1) + A002865 (n + 1)

end

end A195820.P12285107941590125264

/-! ## A195820.P13190893556031315471

`A138135(n+1)-A195821(n+1)`
-/

namespace A195820.P13190893556031315471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138135 (n + 1) - A195821 (n + 1)

end

end A195820.P13190893556031315471

/-! ## A195820.P5129729066672426974

`A194552(n+1)-A220907(n+1)`
-/

namespace A195820.P5129729066672426974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194552 (n + 1) - A220907 (n + 1)

end

end A195820.P5129729066672426974

/-! ## A195820.P15387495282789643870

`Δ[A093694(n)-A000070(n)]-A195821(n+1)`
-/

namespace A195820.P15387495282789643870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093694 n - A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A195821 (n + 1)

end

end A195820.P15387495282789643870

/-! ## A195820.P4478064583487912982

`A006128(n+1)-(A182984(n+1)+A000070(n))`
-/

namespace A195820.P4478064583487912982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - (A182984 (n + 1) + A000070 n)

end

end A195820.P4478064583487912982

/-! ## A195820.P7087852575101690963

`A000041(n+1)+A215513(n+1)-A000070(n)`
-/

namespace A195820.P7087852575101690963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A215513 (n + 1) - A000070 n)

end

end A195820.P7087852575101690963

/-! ## A195820.P798173367700921907

`A000041(n+1)+A220479(n+1)-A000041(n)`
-/

namespace A195820.P798173367700921907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A220479 (n + 1) - A000041 n)

end

end A195820.P798173367700921907

/-! ## A195820.P2627155248612823738

`A066186(n+1)-(A220907(n+1)+A000070(n))`
-/

namespace A195820.P2627155248612823738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - (A220907 (n + 1) + A000070 n)

end

end A195820.P2627155248612823738

/-! ## A195820.P9194609691143752938

`A138137(n+1)-(A195821(n+1)+A000041(n))`
-/

namespace A195820.P9194609691143752938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1) - (A195821 (n + 1) + A000041 n)

end

end A195820.P9194609691143752938

/-! ## A195820.P759620715681508003

`A182978(n+1)-(A182629(n+1)+A000070(n))`
-/

namespace A195820.P759620715681508003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182978 (n + 1) - (A182629 (n + 1) + A000070 n)

end

end A195820.P759620715681508003

/-! ## A195820.P467798137387455279

`A096541(n+1)-(A195821(n+1)+A096541(n))`
-/

namespace A195820.P467798137387455279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096541 (n + 1) - (A195821 (n + 1) + A096541 n)

end

end A195820.P467798137387455279

/-! ## A195820.P1242348166531673523

`A220483(n+1)+A220489(n+1)-A000070(n)`
-/

namespace A195820.P1242348166531673523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220483 (n + 1) + (A220489 (n + 1) - A000070 n)

end

end A195820.P1242348166531673523

/-! ## A195820.P6178988693448212965

`A220479(n+1)+A120452(n+2)-A000070(n)`
-/

namespace A195820.P6178988693448212965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220479 (n + 1) + (A120452 (n + 2) - A000070 n)

end

end A195820.P6178988693448212965

/-! ## A195820.P16200473160573673170

`A002865(n+1)+A092269(n+1)-A120452(n+2)`
-/

namespace A195820.P16200473160573673170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (n + 1) + (A092269 (n + 1) - A120452 (n + 2))

end

end A195820.P16200473160573673170

/-! ## A195820.P15079558357457536119

`A092269(n+1)+A220479(n+2)-A215513(n+2)`
-/

namespace A195820.P15079558357457536119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) + (A220479 (n + 2) - A215513 (n + 2))

end

end A195820.P15079558357457536119

/-!
# A195821: Total number of parts that are not the smallest part in all partitions of n that do not contain 1 as a part.

The programs for A195821, there is no canonical definition to state claims against.
-/

/-! ## A195821.P12721566733051029022

`A138135(n+1)-A195820(n+1)`
-/

namespace A195821.P12721566733051029022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138135 (n + 1) - A195820 (n + 1)

end

end A195821.P12721566733051029022

/-! ## A195821.P758763726927555883

`A138137(n+1)-A195820(n+1)-A000041(n)`
-/

namespace A195821.P758763726927555883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1) - A195820 (n + 1) - A000041 n

end

end A195821.P758763726927555883

/-! ## A195821.P16598900184365539768

`Δ[A096541(n)]-A195820(n+1)`
-/

namespace A195821.P16598900184365539768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A195820 (n + 1)

end

end A195821.P16598900184365539768

/-! ## A195821.P5872250025780363012

`A182699(n+1)-A220479(n+1)`
-/

namespace A195821.P5872250025780363012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182699 (n + 1) - A220479 (n + 1)

end

end A195821.P5872250025780363012

/-! ## A195821.P13367169374003954659

`Δ[A093694(n)-A000070(n)]-A195820(n+1)`
-/

namespace A195821.P13367169374003954659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093694 n - A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A195820 (n + 1)

end

end A195821.P13367169374003954659

/-! ## A195821.P2175064335906274712

`A138135(n+1)+A000070(n)-A092269(n+1)`
-/

namespace A195821.P2175064335906274712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138135 (n + 1) + (A000070 n - A092269 (n + 1))

end

end A195821.P2175064335906274712

/-! ## A195821.P541262461096903419

`A096541(n+1)-A096541(n)-A195820(n+1)`
-/

namespace A195821.P541262461096903419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096541 (n + 1) - A096541 n - A195820 (n + 1)

end

end A195821.P541262461096903419

/-! ## A195821.P17167078319014782187

`A182699(n+1)+A120452(n+2)-A092269(n+1)`
-/

namespace A195821.P17167078319014782187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182699 (n + 1) + (A120452 (n + 2) - A092269 (n + 1))

end

end A195821.P17167078319014782187

/-!
# A195824: a(n) = 24*n^2.

The programs for A195824, the canonical program `A195824.P11133924317718936141` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195824 has offset 0).

The definition of A195824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `24*n²` (program `A195824.P11133924317718936141`, by `A195824.P11133924317718936141.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195824.P11133924317718936141

`24*n²`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195824

/-- `24*n²` -/
def P11133924317718936141.Spec : Prop :=
  ∀ n, (P11133924317718936141.a n : ℤ) = A195824 n

theorem P11133924317718936141.correct : P11133924317718936141.Spec := by
  intro n
  simp only [A195824]

end A195824

/-!
# A195825: Square array T(n,k) read by antidiagonals, n>=0, k>=1, which arises from a generalization of Euler's Pentagonal Number Theorem.

The programs for A195825, there is no canonical definition to state claims against.
-/

/-! ## A195825.P17316571462220639999

`A211970(comp[∑[n]])`
-/

namespace A195825.P17316571462220639999
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211970 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A195825.P17316571462220639999

/-! ## A195825.P14258178955086645337

`A348674(A176088(n))`
-/

namespace A195825.P14258178955086645337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348674 (A176088 n).toNat

end

end A195825.P14258178955086645337

/-! ## A195825.P8329847755050883828

`A398577(A144881(n+1))`
-/

namespace A195825.P8329847755050883828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398577 (A144881 (n + 1)).toNat

end

end A195825.P8329847755050883828

/-! ## A195825.P15717553863182558616

`A318560(A393918(n+1))`
-/

namespace A195825.P15717553863182558616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318560 (A393918 (n + 1)).toNat

end

end A195825.P15717553863182558616

/-! ## A195825.P16376658629082577264

`A387704(A267401(n+2))`
-/

namespace A195825.P16376658629082577264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387704 (A267401 (n + 2)).toNat

end

end A195825.P16376658629082577264

/-!
# A195826: Triangle read by rows with T(n,k) = n - A000217(k), n>=1, k>=1, if (n - A000217(k))>=0.

The programs for A195826, there is no canonical definition to state claims against.
-/

/-! ## A195826.P8174628593013326016

`A025581(eq[2, A057945(n)])`
-/

namespace A195826.P8174628593013326016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195826.P8174628593013326016

/-! ## A195826.P3334289793942452902

`A004736(eq[2, A057945(n)])-2`
-/

namespace A195826.P3334289793942452902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 2

end

end A195826.P3334289793942452902

/-!
# A195827: Triangle read by rows with T(n,k) = n - A085787(k), n>=1, k>=1, if (n - A085787(k))>=0.

The programs for A195827, there is no canonical definition to state claims against.
-/

/-! ## A195827.P16810740576852678663

`A056974(2*A297107(n+2))`
-/

namespace A195827.P16810740576852678663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056974 (2 * A297107 (n + 2)).toNat

end

end A195827.P16810740576852678663

/-! ## A195827.P10560998900145901277

`A099751(A297107(n+2)/3)`
-/

namespace A195827.P10560998900145901277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099751 (SequenceMachineLib.roundAway ((A297107 (n + 2) : ℚ) / 3)).toNat

end

end A195827.P10560998900145901277

/-! ## A195827.P9588784226874371002

`A007814(A297107(n+2)/2)`
-/

namespace A195827.P9588784226874371002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (SequenceMachineLib.roundAway ((A297107 (n + 2) : ℚ) / 2)).toNat

end

end A195827.P9588784226874371002

/-! ## A195827.P4485915012762904708

`A099751(A297107(n+2))`
-/

namespace A195827.P4485915012762904708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099751 (A297107 (n + 2)).toNat

end

end A195827.P4485915012762904708

/-! ## A195827.P15762179229034475873

`A025638(A025638(A025678(A025734(A025694(n+1)))))`
-/

namespace A195827.P15762179229034475873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025638 (A025638 (A025678 (A025734 (A025694 (n + 1)).toNat).toNat).toNat).toNat

end

end A195827.P15762179229034475873

/-!
# A195828: Triangle read by rows with T(n,k) = n - A001082(k), n>=1, k>=1, if (n - A001082(k))>=0.

The programs for A195828, there is no canonical definition to state claims against.
-/

/-! ## A195828.P14330022424464550835

`A089263(record[A052126(2*(n+1))])`
-/

namespace A195828.P14330022424464550835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089263 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A195828.P14330022424464550835

/-! ## A195828.P8736468811430127604

`A025581(eq[2, A001285(A036561(n))])`
-/

namespace A195828.P8736468811430127604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A036561 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195828.P8736468811430127604

/-! ## A195828.P14870366089191223615

`val(A217434(A014950(n+1)), 3)`
-/

namespace A195828.P14870366089191223615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A217434 (A014950 (n + 1)).toNat).toNat 3

end

end A195828.P14870366089191223615

/-! ## A195828.P8831630419249994226

`A167971(A167973(n+1))-A167964(A122539(n))`
-/

namespace A195828.P8831630419249994226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167971 (A167973 (n + 1)).toNat - A167964 (A122539 n).toNat

end

end A195828.P8831630419249994226

/-!
# A195829: Triangle read by rows with T(n,k) = n - A118277(k), n>=1, k>=1, if (n - A118277(k))>=0.

The programs for A195829, there is no canonical definition to state claims against.
-/

/-! ## A195829.P12445309179871745213

`A007814(13*A072011(n+1))`
-/

namespace A195829.P12445309179871745213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (13 * A072011 (n + 1)).toNat

end

end A195829.P12445309179871745213

/-! ## A195829.P213136049855893652

`val(A072011(n+1), A020639(A007283(n)))`
-/

namespace A195829.P213136049855893652
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A072011 (n + 1)).toNat (A020639 (A007283 n).toNat).toNat

end

end A195829.P213136049855893652

/-!
# A195830: Triangle read by rows with T(n,k) = n - A074377(k), n>=1, k>=1, if (n - A074377(k))>=0.

The programs for A195830, there is no canonical definition to state claims against.
-/

/-! ## A195830.P3959910818926394430

`A025581(eq[1, A025581(A158405(n+1))])`
-/

namespace A195830.P3959910818926394430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A158405 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195830.P3959910818926394430

/-!
# A195831: Triangle read by rows with T(n,k) = n - A195160(k), n>=1, k>=1, if (n - A195160(k))>=0.

The programs for A195831, there is no canonical definition to state claims against.
-/

/-! ## A195831.P9609283899538636101

`A122201(eq[1, A014963(A158405(n+1))])`
-/

namespace A195831.P9609283899538636101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A158405 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122201 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195831.P9609283899538636101

/-!
# A195835: Leaders in the race of digits of Pi.

The programs for A195835, there is no canonical definition to state claims against.
-/

/-! ## A195835.P9906272895477620545

`A096567(∑[runs[A096567(n+1)]])`
-/

namespace A195835.P9906272895477620545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096567 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096567 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195835.P9906272895477620545

/-! ## A195835.P11718679460437531644

`A000796(A361434(n+1)-1)`
-/

namespace A195835.P11718679460437531644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 ((A361434 (n + 1) - 1).toNat + 1)

end

end A195835.P11718679460437531644

/-! ## A195835.P1421481360469847474

`A123152(A361434(1+n))-1`
-/

namespace A195835.P1421481360469847474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123152 (A361434 (1 + n)).toNat - 1

end

end A195835.P1421481360469847474

/-! ## A195835.P8777671895300775171

`A166931(n+1)%A123152(A361434(n+1))`
-/

namespace A195835.P8777671895300775171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166931 (n + 1)) (A123152 (A361434 (n + 1)).toNat)

end

end A195835.P8777671895300775171

/-! ## A195835.P9946917119922082146

`A176028(A361434(n+1))`
-/

namespace A195835.P9946917119922082146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176028 (A361434 (n + 1)).toNat

end

end A195835.P9946917119922082146

/-!
# A195836: Triangle read by rows which arises from A195826 in the same way as A175003 arises from A195310. Column k starts at row A000217(k).

The programs for A195836, there is no canonical definition to state claims against.
-/

/-! ## A195836.P10871869752318839319

`A195840(record[A032742(n+1)-A195830(n+1)])`
-/

namespace A195836.P10871869752318839319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) - A195830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195840 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A195836.P10871869752318839319

/-!
# A195837: Triangle read by rows which arises from A195827, in the same way as A175003 arises from A195310. Column k starts at row A085787(k).

The programs for A195837, there is no canonical definition to state claims against.
-/

/-! ## A195837.P532506573058919433

`A195840(A068585(n+2)-1)`
-/

namespace A195837.P532506573058919433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195840 (A068585 (n + 2) - 1).toNat

end

end A195837.P532506573058919433

/-! ## A195837.P6900373632403327604

`A195843(A214078(n)+n+1)`
-/

namespace A195837.P6900373632403327604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195843 (A214078 n + (n + 1 : ℤ)).toNat

end

end A195837.P6900373632403327604

/-! ## A195837.P16056846960710488121

`A195838(A172985(n)+A044917(n+1))`
-/

namespace A195837.P16056846960710488121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195838 (A172985 n + A044917 (n + 1)).toNat

end

end A195837.P16056846960710488121

/-! ## A195837.P162133483531928015

`A295875(A286740(n))+A195839(n+3)`
-/

namespace A195837.P162133483531928015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295875 (A286740 n).toNat + A195839 (n + 3)

end

end A195837.P162133483531928015

/-!
# A195838: Triangle read by rows which arises from A195828, in the same way as A175003 arises from A195310. Column k starts at row A001082(k+1).

The programs for A195838, there is no canonical definition to state claims against.
-/

/-! ## A195838.P12855872464497203643

`A195843(A096304(n+1)+2)`
-/

namespace A195838.P12855872464497203643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195843 (A096304 (n + 1) + 2).toNat

end

end A195838.P12855872464497203643

/-! ## A195838.P14399074955559443721

`A195839(lt[A264428(n), A166880(2*n+3)])`
-/

namespace A195838.P14399074955559443721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166880 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195839 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A195838.P14399074955559443721

/-! ## A195838.P12999237511381888813

`A195841(A068585(n+1))`
-/

namespace A195838.P12999237511381888813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195841 (A068585 (n + 1)).toNat

end

end A195838.P12999237511381888813

/-! ## A195838.P3916275085387195696

`A195839(A172985(n)+A077342(n+1))`
-/

namespace A195838.P3916275085387195696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195839 (A172985 n + A077342 (n + 1)).toNat

end

end A195838.P3916275085387195696

/-! ## A195838.P13775661074077247429

`A195839(n+2)+A188170(A346994(n+5))`
-/

namespace A195838.P13775661074077247429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195839 (n + 2) + A188170 (A346994 (n + 5)).toNat

end

end A195838.P13775661074077247429

/-!
# A195839: Triangle read by rows which arises from A195829, in the same way as A175003 arises from A195310. Column k starts at row A118277(k).

The programs for A195839, there is no canonical definition to state claims against.
-/

/-! ## A195839.P8491777860989495635

`gcd(A175003(n+1), A195840(3*n+2))*A195842(n+4)`
-/

namespace A195839.P8491777860989495635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A175003 (n + 1)) (A195840 (3 * n + 2)) : ℤ) * A195842 (n + 4)

end

end A195839.P8491777860989495635

/-! ## A195839.P4272259384721533956

`A195840(A077342(n+2))`
-/

namespace A195839.P4272259384721533956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195840 (A077342 (n + 2)).toNat

end

end A195839.P4272259384721533956

/-!
# A195840: Triangle read by rows which arises from A195830, in the same way as A175003 arises from A195310. Column k starts at row A074377(k).

The programs for A195840, there is no canonical definition to state claims against.
-/

/-! ## A195840.P13646561545348956870

`A195841(A243903(n+1)+1)`
-/

namespace A195840.P13646561545348956870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195841 (A243903 (n + 1) + 1).toNat

end

end A195840.P13646561545348956870

/-! ## A195840.P9186662953008808382

`A195841(A243903(n+2))`
-/

namespace A195840.P9186662953008808382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195841 (A243903 (n + 2)).toNat

end

end A195840.P9186662953008808382

/-! ## A195840.P13036330957627767755

`A210954(A153679(n+5))`
-/

namespace A195840.P13036330957627767755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210954 (A153679 (n + 5)).toNat

end

end A195840.P13036330957627767755

/-! ## A195840.P12167961412186570774

`A195843(A153679(n+5)-1)`
-/

namespace A195840.P12167961412186570774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195843 (A153679 (n + 5) - 1).toNat

end

end A195840.P12167961412186570774

/-! ## A195840.P15685835193855029406

`A195842(A153679(n+5)-2)`
-/

namespace A195840.P15685835193855029406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (A153679 (n + 5) - 2).toNat

end

end A195840.P15685835193855029406

/-!
# A195841: Triangle read by rows which arises from A195831, in the same way as A175003 arises from A195310. Column k starts at row A195160(k).

The programs for A195841, there is no canonical definition to state claims against.
-/

/-! ## A195841.P11280009406444976569

`A195842(∑[A143953(3*val(n+1, 3))]+1)`
-/

namespace A195841.P11280009406444976569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143953 (3 * SequenceMachineLib.valuation (n + 1) 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A195841.P11280009406444976569

/-! ## A195841.P10706487852063844419

`A195842(A243903(n+1)+1)`
-/

namespace A195841.P10706487852063844419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (A243903 (n + 1) + 1).toNat

end

end A195841.P10706487852063844419

/-! ## A195841.P2399253509289813857

`A195842(A243903(n+2))`
-/

namespace A195841.P2399253509289813857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (A243903 (n + 2)).toNat

end

end A195841.P2399253509289813857

/-! ## A195841.P2315054858451797282

`A195842(A153679(n+2))`
-/

namespace A195841.P2315054858451797282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (A153679 (n + 2)).toNat

end

end A195841.P2315054858451797282

/-! ## A195841.P1176676907151203513

`A195842(A090106(n+2))`
-/

namespace A195841.P1176676907151203513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195842 (A090106 (n + 2)).toNat

end

end A195841.P1176676907151203513

/-!
# A195842: Triangle read by rows which arises from A195832, in the same way as A175003 arises from A195310. Column k starts at row A195162(k).

The programs for A195842, there is no canonical definition to state claims against.
-/

/-! ## A195842.P16029485258843627613

`A195843(n+2)%A213300(n)`
-/

namespace A195842.P16029485258843627613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195843 (n + 2)) (A213300 n)

end

end A195842.P16029485258843627613

/-! ## A195842.P4981225299544898021

`A210954(n+3)%A092859(2*n+1)`
-/

namespace A195842.P4981225299544898021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210954 (n + 3)) (A092859 (2 * n + 1))

end

end A195842.P4981225299544898021

/-! ## A195842.P17353230525166326159

`A195843(n+2)+val(A250240(n+2), 9)`
-/

namespace A195842.P17353230525166326159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195843 (n + 2) + (SequenceMachineLib.valuation (A250240 (n + 2)).toNat 9 : ℤ)

end

end A195842.P17353230525166326159

/-! ## A195842.P15987312846941968478

`A210954((n+2)%A353847(2*(n+1))+1)`
-/

namespace A195842.P15987312846941968478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210954 (Int.tmod (n + 2 : ℤ) (A353847 (2 * (n + 1))) + 1).toNat

end

end A195842.P15987312846941968478

/-! ## A195842.P12860713168166155530

`A210954(n+3)+A000007(A000041(n))`
-/

namespace A195842.P12860713168166155530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210954 (n + 3) + A000007 (A000041 n).toNat

end

end A195842.P12860713168166155530

/-!
# A195843: Triangle read by rows which arises from A195833, in the same way as A175003 arises from A195310. Column k starts at row A195313(k).

The programs for A195843, there is no canonical definition to state claims against.
-/

/-! ## A195843.P16011073393827562926

`A210954(n+2)%∑[A051994(2*n+3)]`
-/

namespace A195843.P16011073393827562926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051994 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210954 (n + 2)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195843.P16011073393827562926

/-! ## A195843.P16628047937077890754

`A210954(n+2)^A161618(A161618(n+2)^3+1)`
-/

namespace A195843.P16628047937077890754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210954 (n + 2) : ℚ) ^ (A161618 (A161618 (n + 2) ^ 3 + 1).toNat : ℤ)

end

end A195843.P16628047937077890754

/-! ## A195843.P12529309224547284347

`A161618(A161618(A161618(n+5)+1)+1)*A210954(n+2)`
-/

namespace A195843.P12529309224547284347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161618 (A161618 (A161618 (n + 5) + 1).toNat + 1).toNat * A210954 (n + 2)

end

end A195843.P12529309224547284347

/-! ## A195843.P5355310229201827195

`A210954(n+2)+A010815(A007434(3*(n+1)))`
-/

namespace A195843.P5355310229201827195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210954 (n + 2) + A010815 (A007434 (3 * (n + 1))).toNat

end

end A195843.P5355310229201827195

/-!
# A195844: Leaders in the race of digits of e.

The programs for A195844, there is no canonical definition to state claims against.
-/

/-! ## A195844.P5902666243296162980

`A195138(∑[runs[A195138(n+1)]])`
-/

namespace A195844.P5902666243296162980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195138 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195138 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195844.P5902666243296162980

/-!
# A195845: Leaders in the race of digits of golden ratio phi.

The programs for A195845, there is no canonical definition to state claims against.
-/

/-! ## A195845.P16656202900533764013

`A195139(∑[runs[A195139(n+1)]])`
-/

namespace A195845.P16656202900533764013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195139 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195139 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195845.P16656202900533764013

/-!
# A195848: Expansion of 1 / f(-x^1, -x^5) in powers of x where f() is Ramanujan's two-variable theta function.

The programs for A195848, there is no canonical definition to state claims against.
-/

/-! ## A195848.P7146108555735259855

`A195851(lt[A342524(n+1), A111792(n+2)])`
-/

namespace A195848.P7146108555735259855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111792 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195851 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A195848.P7146108555735259855

/-! ## A195848.P2678272429617845703

`A195849(lt[1, A131104(3*n+4)])`
-/

namespace A195848.P2678272429617845703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131104 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195849 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A195848.P2678272429617845703

/-!
# A195849: Column 5 of array A195825. Also column 1 of triangle A195839. Also 1 together with the row sums of triangle A195839.

The programs for A195849, there is no canonical definition to state claims against.
-/

/-! ## A195849.P3170262426581253032

`A195850(eq[0, A106226(3*(n+1))])`
-/

namespace A195849.P3170262426581253032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106226 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195850 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195849.P3170262426581253032

/-!
# A195850: Column 6 of array A195825. Also column 1 of triangle A195840. Also 1 together with the row sums of triangle A195840.

The programs for A195850, there is no canonical definition to state claims against.
-/

/-! ## A195850.P12595038524467359759

`A196933(A007093(n)-A332671(2*n+5))`
-/

namespace A195850.P12595038524467359759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196933 (A007093 n - A332671 (2 * n + 5)).toNat

end

end A195850.P12595038524467359759

/-!
# A195851: Column 7 of array A195825. Also column 1 of triangle A195841. Also 1 together with the row sums of triangle A195841.

The programs for A195851, there is no canonical definition to state claims against.
-/

/-! ## A195851.P12397310796525528161

`A195852(A057366(3*n+2)%A374632(n))`
-/

namespace A195851.P12397310796525528161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195852 (Int.tmod (A057366 (3 * n + 2)) (A374632 n)).toNat

end

end A195851.P12397310796525528161

/-!
# A195852: Column 8 of array A195825. Also column 1 of triangle A195842. Also 1 together with the row sums of triangle A195842.

The programs for A195852, there is no canonical definition to state claims against.
-/

/-! ## A195852.P11627337619296139484

`A196933(lt[A005657(2*n+1), A356842(n+1)])`
-/

namespace A195852.P11627337619296139484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005657 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196933 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A195852.P11627337619296139484

/-! ## A195852.P10164258937847229524

`A196933(A007095(n)%∑[A350528(n+1)])`
-/

namespace A195852.P10164258937847229524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196933 (Int.tmod (A007095 n) (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A195852.P10164258937847229524

/-! ## A195852.P16977590956154445698

`A210964(A039255(n+1)%A270865(n+1))`
-/

namespace A195852.P16977590956154445698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210964 (Int.tmod (A039255 (n + 1)) (A270865 (n + 1))).toNat

end

end A195852.P16977590956154445698

/-!
# A195855: a(n) = T(9,n), array T given by A048505.

The programs for A195855, the canonical program `A195855.P1777044152181202590` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195855 has offset 0).

The definition of A195855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195855.P7137702860130382807

`(n²+37*n+324)*2^(n-2)-80`
-/

namespace A195855.P7137702860130382807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 37 * n + 324 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 80

end

end A195855.P7137702860130382807

namespace A195855

/-- `(n²+37*n+324)*2^(n-2)-80` -/
def P7137702860130382807.Spec : Prop :=
  ∀ n, P7137702860130382807.a n = (A195855 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7137702860130382807.correct : P7137702860130382807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A195855, Nat.add_sub_cancel, A195855.P7137702860130382807.a, A195855.P1777044152181202590.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A195855, Nat.add_sub_cancel, A195855.P7137702860130382807.a, A195855.P1777044152181202590.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A195855

/-! ## A195855.P15530632128979841964

`ogf((1+94x-367x^2+352x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A195855.P15530632128979841964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 94, -367, 352] [1, -7, 18, -20, 8] n

end

end A195855.P15530632128979841964

namespace A195855

/-- `ogf((1+94x-367x^2+352x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P15530632128979841964.Spec : Prop :=
  ∀ n, P15530632128979841964.a n = A195855 n

/-- Found by the tactic `generating_function`. -/
theorem P15530632128979841964.correct : P15530632128979841964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195855, Nat.add_sub_cancel, A195855.P15530632128979841964.a, A195855.P1777044152181202590.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195855

/-! ## A195855.P1777044152181202590

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=101, a(2)=322, a(3)=808`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195855

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P1777044152181202590.Spec : Prop :=
  ∀ n, P1777044152181202590.a n = A195855 n

theorem P1777044152181202590.correct : P1777044152181202590.Spec := by
  intro n
  simp only [A195855]

end A195855

/-! ## A195855.P13622103457835296995

`A048505(eq[9, A002262(n)])`
-/

namespace A195855.P13622103457835296995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195855.P13622103457835296995

namespace A195855

/-- `A048505(eq[9, A002262(n)])` -/
def P13622103457835296995.Spec : Prop :=
  ∀ n, P13622103457835296995.a n = A195855 n

end A195855

/-!
# A195856: a(n) = T(10,n), array T given by A048505.

The programs for A195856, the canonical program `A195856.P12724104710500858504` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195856 has offset 0).

The definition of A195856 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195856.P4221495348972399100

`(n²+41*n+400)*2^(n-2)-99`
-/

namespace A195856.P4221495348972399100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 41 * n + 400 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 99

end

end A195856.P4221495348972399100

namespace A195856

/-- `(n²+41*n+400)*2^(n-2)-99` -/
def P4221495348972399100.Spec : Prop :=
  ∀ n, P4221495348972399100.a n = (A195856 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4221495348972399100.correct : P4221495348972399100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A195856, Nat.add_sub_cancel, A195856.P4221495348972399100.a, A195856.P12724104710500858504.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A195856, Nat.add_sub_cancel, A195856.P4221495348972399100.a, A195856.P12724104710500858504.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A195856

/-! ## A195856.P7804424072864760852

`ogf((1+115x-449x^2+432x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A195856.P7804424072864760852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 115, -449, 432] [1, -7, 18, -20, 8] n

end

end A195856.P7804424072864760852

namespace A195856

/-- `ogf((1+115x-449x^2+432x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P7804424072864760852.Spec : Prop :=
  ∀ n, P7804424072864760852.a n = A195856 n

/-- Found by the tactic `generating_function`. -/
theorem P7804424072864760852.correct : P7804424072864760852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195856, Nat.add_sub_cancel, A195856.P7804424072864760852.a, A195856.P12724104710500858504.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195856

/-! ## A195856.P12724104710500858504

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=122, a(2)=387, a(3)=965`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195856

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P12724104710500858504.Spec : Prop :=
  ∀ n, P12724104710500858504.a n = A195856 n

theorem P12724104710500858504.correct : P12724104710500858504.Spec := by
  intro n
  simp only [A195856]

end A195856

/-! ## A195856.P1061674891138993289

`A048505(eq[10, A002262(n)])`
-/

namespace A195856.P1061674891138993289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195856.P1061674891138993289

namespace A195856

/-- `A048505(eq[10, A002262(n)])` -/
def P1061674891138993289.Spec : Prop :=
  ∀ n, P1061674891138993289.a n = A195856 n

end A195856

/-!
# A195857: a(n) = T(9,n), array T given by A047858.

The programs for A195857, the canonical program `A195857.P9516586569974294241` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195857 has offset 0).

The definition of A195857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195857.P4134188677297039886

`ogf((1+6x-15x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A195857.P4134188677297039886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -15] [1, -5, 8, -4] n

end

end A195857.P4134188677297039886

namespace A195857

/-- `ogf((1+6x-15x^2)/(1-5x+8x^2-4x^3))` -/
def P4134188677297039886.Spec : Prop :=
  ∀ n, P4134188677297039886.a n = A195857 n

/-- Found by the tactic `generating_function`. -/
theorem P4134188677297039886.correct : P4134188677297039886.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195857, Nat.add_sub_cancel, A195857.P4134188677297039886.a, A195857.P9516586569974294241.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195857

/-! ## A195857.P8571242274445653853

`2^(n-1)*(n+18)-8`
-/

namespace A195857.P8571242274445653853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 18 : ℚ) - 8

end

end A195857.P8571242274445653853

namespace A195857

/-- `2^(n-1)*(n+18)-8` -/
def P8571242274445653853.Spec : Prop :=
  ∀ n, P8571242274445653853.a n = (A195857 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8571242274445653853.correct : P8571242274445653853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195857, Nat.add_sub_cancel, A195857.P8571242274445653853.a, A195857.P9516586569974294241.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195857, Nat.add_sub_cancel, A195857.P8571242274445653853.a, A195857.P9516586569974294241.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A195857

/-! ## A195857.P9516586569974294241

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=11, a(2)=32`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195857

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P9516586569974294241.Spec : Prop :=
  ∀ n, P9516586569974294241.a n = A195857 n

theorem P9516586569974294241.correct : P9516586569974294241.Spec := by
  intro n
  simp only [A195857]

end A195857

/-! ## A195857.P3884154870539126306

`abs(8-A159697(n))`
-/

namespace A195857.P3884154870539126306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |8 - A159697 n|

end

end A195857.P3884154870539126306

namespace A195857

/-- `abs(8-A159697(n))` -/
def P3884154870539126306.Spec : Prop :=
  ∀ n, P3884154870539126306.a n = A195857 n

end A195857

/-! ## A195857.P7511051806153174045

`abs(A000225(n)-A195858(n))`
-/

namespace A195857.P7511051806153174045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000225 n - A195858 n|

end

end A195857.P7511051806153174045

namespace A195857

/-- `abs(A000225(n)-A195858(n))` -/
def P7511051806153174045.Spec : Prop :=
  ∀ n, P7511051806153174045.a n = A195857 n

end A195857

/-! ## A195857.P14968025035472874238

`(A195858(n)+A048469(n))/2`
-/

namespace A195857.P14968025035472874238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195858 n + A048469 n : ℚ) / 2

end

end A195857.P14968025035472874238

namespace A195857

/-- `(A195858(n)+A048469(n))/2` -/
def P14968025035472874238.Spec : Prop :=
  ∀ n, P14968025035472874238.a n = (A195857 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14968025035472874238.correct : P14968025035472874238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195857] [A195857.P14968025035472874238.a, A195857.P9516586569974294241.a] [A048469, A048469.P4286843280505245345.a, A195858, A195858.P4544665211524753311.a]

end A195857

/-! ## A195857.P14316118656912447991

`Δ[A159696(n)-A004770(n+1)]`
-/

namespace A195857.P14316118656912447991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159696 n - A004770 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195857.P14316118656912447991

namespace A195857

/-- `Δ[A159696(n)-A004770(n+1)]` -/
def P14316118656912447991.Spec : Prop :=
  ∀ n, P14316118656912447991.a n = A195857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14316118656912447991.correct : P14316118656912447991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195857] [A195857.P14316118656912447991.f1, A195857.P14316118656912447991.a, A195857.P9516586569974294241.a] [A004770, A004770.P3348596714663788795.a, A159696, A159696.P5868012659454096791.a]

end A195857

/-! ## A195857.P708207273041572768

`∑{#}[n, C(n, #)*A171891(#+1)]`
-/

namespace A195857.P708207273041572768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A171891 (k + 1)

end

end A195857.P708207273041572768

namespace A195857

/-- `∑{#}[n, C(n, #)*A171891(#+1)]` -/
def P708207273041572768.Spec : Prop :=
  ∀ n, P708207273041572768.a n = A195857 n

end A195857

/-!
# A195858: a(n) = T(10,n), array T given by A047858.

The programs for A195858, the canonical program `A195858.P4544665211524753311` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195858 has offset 0).

The definition of A195858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195858.P15491267774229505056

`ogf((1+7x-17x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A195858.P15491267774229505056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, -17] [1, -5, 8, -4] n

end

end A195858.P15491267774229505056

namespace A195858

/-- `ogf((1+7x-17x^2)/(1-5x+8x^2-4x^3))` -/
def P15491267774229505056.Spec : Prop :=
  ∀ n, P15491267774229505056.a n = A195858 n

/-- Found by the tactic `generating_function`. -/
theorem P15491267774229505056.correct : P15491267774229505056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195858, Nat.add_sub_cancel, A195858.P15491267774229505056.a, A195858.P4544665211524753311.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195858

/-! ## A195858.P4301879466863990736

`2^(n-1)*(n+20)-9`
-/

namespace A195858.P4301879466863990736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 20 : ℚ) - 9

end

end A195858.P4301879466863990736

namespace A195858

/-- `2^(n-1)*(n+20)-9` -/
def P4301879466863990736.Spec : Prop :=
  ∀ n, P4301879466863990736.a n = (A195858 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4301879466863990736.correct : P4301879466863990736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195858, Nat.add_sub_cancel, A195858.P4301879466863990736.a, A195858.P4544665211524753311.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195858, Nat.add_sub_cancel, A195858.P4301879466863990736.a, A195858.P4544665211524753311.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A195858

/-! ## A195858.P4544665211524753311

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=12, a(2)=35`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195858

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P4544665211524753311.Spec : Prop :=
  ∀ n, P4544665211524753311.a n = A195858 n

theorem P4544665211524753311.correct : P4544665211524753311.Spec := by
  intro n
  simp only [A195858]

end A195858

/-! ## A195858.P12449803369220956286

`abs(9-Δ[A195857(n)])`
-/

namespace A195858.P12449803369220956286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195857 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |9 - (f1 (n + 1) - f1 n)|

end

end A195858.P12449803369220956286

namespace A195858

/-- `abs(9-Δ[A195857(n)])` -/
def P12449803369220956286.Spec : Prop :=
  ∀ n, P12449803369220956286.a n = A195858 n

end A195858

/-! ## A195858.P3007769186293577685

`Δ[A159697(n)-A016789(A016789(n))]`
-/

namespace A195858.P3007769186293577685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159697 n - A016789 (A016789 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195858.P3007769186293577685

namespace A195858

/-- `Δ[A159697(n)-A016789(A016789(n))]` -/
def P3007769186293577685.Spec : Prop :=
  ∀ n, P3007769186293577685.a n = A195858 n

end A195858

/-! ## A195858.P5896082454692722859

`Δ[A079862(n)/2-(9*n-8)]`
-/

namespace A195858.P5896082454692722859
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079862 (n + 10) : ℚ) / 2 - ((9 * n : ℤ) - 8 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195858.P5896082454692722859

namespace A195858

/-- `Δ[A079862(n)/2-(9*n-8)]` -/
def P5896082454692722859.Spec : Prop :=
  ∀ n, P5896082454692722859.a n = (A195858 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5896082454692722859.correct : P5896082454692722859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195858] [A195858.P5896082454692722859.f1, A195858.P5896082454692722859.a, A195858.P4544665211524753311.a] [A079862, A079862.P5079929542202207342.a]

end A195858

/-!
# A195859: a(n) = n^8-n.

The programs for A195859, the canonical program `A195859.P11499926218222609454` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195859 has offset 0).

The definition of A195859 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8-n` (program `A195859.P11499926218222609454`, by `A195859.P11499926218222609454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195859.P11499926218222609454

`n^8-n`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195859

/-- `n^8-n` -/
def P11499926218222609454.Spec : Prop :=
  ∀ n, P11499926218222609454.a n = A195859 n

theorem P11499926218222609454.correct : P11499926218222609454.Spec := by
  intro n
  simp only [A195859]

end A195859

/-!
# A195861: Expansion of (psi(x) / phi(x))^5 in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A195861, there is no canonical definition to state claims against.
-/

/-! ## A195861.P5627210850778215522

`(-1)^n*A001939(n)`
-/

namespace A195861.P5627210850778215522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A001939 n

end

end A195861.P5627210850778215522

/-! ## A195861.P4933584189152498513

`A001939(n)*(-1)^n`
-/

namespace A195861.P4933584189152498513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001939 n * (-1) ^ n

end

end A195861.P4933584189152498513

/-! ## A195861.P9637416213768108209

`A001939(n)/(1-A010673(n))`
-/

namespace A195861.P9637416213768108209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001939 n : ℚ) / (1 - A010673 n : ℚ)

end

end A195861.P9637416213768108209

/-! ## A195861.P6985596948933526662

`A001939(n)/A033999(n+2)`
-/

namespace A195861.P6985596948933526662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001939 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A195861.P6985596948933526662

/-! ## A195861.P7060014367742793174

`A001939(n)/A057428(n)^n`
-/

namespace A195861.P7060014367742793174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001939 n : ℚ) / (A057428 n ^ n : ℚ)

end

end A195861.P7060014367742793174

/-! ## A195861.P5906869056667102918

`A001939(n)/A001940(n)*A320049(n)`
-/

namespace A195861.P5906869056667102918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001939 n : ℚ) / (A001940 n : ℚ) * (A320049 n : ℚ)

end

end A195861.P5906869056667102918

/-!
# A195864: Numbers k such that sigma(k) + tau(k) is a perfect number (A000396).

The programs for A195864, there is no canonical definition to state claims against.
-/

/-! ## A195864.P1995828218464512216

`A108779(n+1)+A052126(A290890(2*(n+1)))`
-/

namespace A195864.P1995828218464512216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108779 (n + 1) + A052126 (A290890 (2 * (n + 1))).toNat

end

end A195864.P1995828218464512216

/-!
# A195865: G.f. satisfies A(x) = exp( Sum_{n>=1} (A(x^n) + A(-x^n))/2 * x^n/n ).

The programs for A195865, there is no canonical definition to state claims against.
-/

/-! ## A195865.P3338324688921363379

`A094275(A222006(n))`
-/

namespace A195865.P3338324688921363379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094275 (A222006 n).toNat

end

end A195865.P3338324688921363379

/-! ## A195865.P6029717191843022478

`A098745(A258289(n))`
-/

namespace A195865.P6029717191843022478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098745 (A258289 n).toNat

end

end A195865.P6029717191843022478

/-! ## A195865.P763134341211083705

`A030223(n+1)-A037857(A006882(n))`
-/

namespace A195865.P763134341211083705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030223 (n + 1) - A037857 (A006882 n).toNat

end

end A195865.P763134341211083705

/-! ## A195865.P2815423803694527674

`A297861(A187187(n+1))+A194966(A222006(n))`
-/

namespace A195865.P2815423803694527674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297861 (A187187 (n + 1)).toNat + A194966 (A222006 n).toNat

end

end A195865.P2815423803694527674

/-!
# A195867: Positive integers c for which there is a 1-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195867, there is no canonical definition to state claims against.
-/

/-! ## A195867.P2908016821278421922

`A195795(lt[A196252(n+1), A195795(n+1)]+1)`
-/

namespace A195867.P2908016821278421922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195795 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195795 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A195867.P2908016821278421922

/-!
# A195868: Positive integers a for which there is a primitive 1-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195868, there is no canonical definition to state claims against.
-/

/-! ## A195868.P16707919728969218971

`A264827(3*n+1)%p?[A335034(n+1)]`
-/

namespace A195868.P16707919728969218971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A264827 (3 * n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A195868.P16707919728969218971

/-! ## A195868.P16087782878610617805

`A264827(3*n+1)+A000007(A264872(n))`
-/

namespace A195868.P16087782878610617805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 1) + A000007 (A264872 n).toNat

end

end A195868.P16087782878610617805

/-! ## A195868.P35864744462242879

`A323186((n+2)²-1)+A264827(A016777(n))`
-/

namespace A195868.P35864744462242879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323186 ((n + 2) ^ 2 - 1) + A264827 (A016777 n).toNat

end

end A195868.P35864744462242879

/-! ## A195868.P9126904638172963551

`A020500(A147296(n+4))*A264827(3*n+1)`
-/

namespace A195868.P9126904638172963551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020500 (A147296 (n + 4)).toNat * A264827 (3 * n + 1)

end

end A195868.P9126904638172963551

/-! ## A195868.P6942309335355480849

`A264827(A016777(n))+A264739(A194608(2*(n+2)))`
-/

namespace A195868.P6942309335355480849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (A016777 n).toNat + A264739 (A194608 (2 * (n + 2))).toNat

end

end A195868.P6942309335355480849

/-!
# A195869: Positive integers b for which there is a primitive 1-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195869, there is no canonical definition to state claims against.
-/

/-! ## A195869.P18369332103878431308

`A264827(3*n+2)%∑[A196177(2*(n+1))]`
-/

namespace A195869.P18369332103878431308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196177 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A264827 (3 * n + 2)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195869.P18369332103878431308

/-! ## A195869.P18314356651444941399

`A264827(3*n+2)+A000007(A264872(n))`
-/

namespace A195869.P18314356651444941399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 2) + A000007 (A264872 n).toNat

end

end A195869.P18314356651444941399

/-! ## A195869.P1751088300153138484

`A264827(3*n+2)+A000007(A005520(n+1))`
-/

namespace A195869.P1751088300153138484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 2) + A000007 (A005520 (n + 1)).toNat

end

end A195869.P1751088300153138484

/-! ## A195869.P15137999300131147560

`A264827(3*n+2)+A010057(A022279(n+1))`
-/

namespace A195869.P15137999300131147560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 2) + A010057 (A022279 (n + 1)).toNat

end

end A195869.P15137999300131147560

/-! ## A195869.P3292041332878209961

`A079978(A152759(n+2))*A264827(3*n+2)`
-/

namespace A195869.P3292041332878209961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A152759 (n + 2)).toNat * A264827 (3 * n + 2)

end

end A195869.P3292041332878209961

/-!
# A195870: Positive integers c for which there is a primitive 1-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195870, there is no canonical definition to state claims against.
-/

/-! ## A195870.P7692797314299531408

`A264827(3*n+3)+A000007(A264872(n))`
-/

namespace A195870.P7692797314299531408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 3) + A000007 (A264872 n).toNat

end

end A195870.P7692797314299531408

/-! ## A195870.P8627778129371456557

`A264827(3*(n+1))%A264821(A264872(n))`
-/

namespace A195870.P8627778129371456557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A264827 (3 * (n + 1))) (A264821 (A264872 n).toNat)

end

end A195870.P8627778129371456557

/-! ## A195870.P1777994961536477107

`A264827(3*n+3)+A000007(A005520(n+1))`
-/

namespace A195870.P1777994961536477107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 3) + A000007 (A005520 (n + 1)).toNat

end

end A195870.P1777994961536477107

/-! ## A195870.P17564277801607807063

`A264827(3*n+3)+A000007(A022279(n+1))`
-/

namespace A195870.P17564277801607807063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264827 (3 * n + 3) + A000007 (A022279 (n + 1)).toNat

end

end A195870.P17564277801607807063

/-! ## A195870.P13517307131348564780

`or(A090172(A285030(n+1)), A264827(3*(n+1)))`
-/

namespace A195870.P13517307131348564780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A090172 (A285030 (n + 1)).toNat) (A264827 (3 * (n + 1)))

end

end A195870.P13517307131348564780

/-!
# A195871: a(n) is the smallest prime(m) such that the interval (prime(m)*n, prime(m+1)*n) contains exactly one prime.

The programs for A195871, there is no canonical definition to state claims against.
-/

/-! ## A195871.P10171184271934141088

`A208238(A208202(n)^A208234(n+5))`
-/

namespace A195871.P10171184271934141088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208238 (SequenceMachineLib.roundAway ((A208202 n : ℚ) ^ (A208234 (n + 5) : ℤ))).toNat

end

end A195871.P10171184271934141088

/-!
# A195872: Positive integers a for which there is a (-1/2)-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195872, there is no canonical definition to state claims against.
-/

/-! ## A195872.P8472651179073244369

`A347697(∑[dr(A347695(2*n+1))])`
-/

namespace A195872.P8472651179073244369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A347695 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195872.P8472651179073244369

/-! ## A195872.P4390163624688604702

`A070941((∏[2-n²%3]-1)*round(sqrt(2*n)))`
-/

namespace A195872.P4390163624688604702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((n ^ 2 % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070941 ((∏ j ∈ Finset.range (n + 1), f1 j - 1) * SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A195872.P4390163624688604702

/-! ## A195872.P7082540938056536128

`∑[char[A228022(n)-A291375(n+1)]]`
-/

namespace A195872.P7082540938056536128
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228022 n - A291375 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195872.P7082540938056536128

/-! ## A195872.P1890685706511339520

`∑[A294935(A193286(2*(n+2)))]`
-/

namespace A195872.P1890685706511339520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294935 (A193286 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195872.P1890685706511339520

/-! ## A195872.P7718661728262081526

`∑[A053867(A001612(n))]`
-/

namespace A195872.P7718661728262081526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053867 (A001612 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195872.P7718661728262081526

/-!
# A195878: y-values in the solution to 7*x^2-6 = y^2.

The programs for A195878, the canonical program `A195878.P6848829265565215381` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195878 has offset 1).

The definition of A195878 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195878.P6848829265565215381

`ogf((1+13x+13x^2+x^3)/(1-16x^2+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195878

/-- `ogf((1+13x+13x^2+x^3)/(1-16x^2+x^4))` -/
def P6848829265565215381.Spec : Prop :=
  ∀ n, P6848829265565215381.a n = A195878 (n + 1)

theorem P6848829265565215381.correct : P6848829265565215381.Spec := by
  intro n
  simp only [A195878, Nat.add_sub_cancel]

end A195878

/-! ## A195878.P6216650662839200570

`Δ[lcm(2, 3*a(n-1))-a(n-2)]` with `a(0)=2, a(1)=3`
-/

namespace A195878.P6216650662839200570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  (Int.lcm 2 (3 * f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195878.P6216650662839200570

namespace A195878

/-- `Δ[lcm(2, 3*a(n-1))-a(n-2)]` -/
def P6216650662839200570.Spec : Prop :=
  ∀ n, P6216650662839200570.a n = A195878 (n + 1)

end A195878

/-! ## A195878.P3251145449512520557

`1+2*A077401(n)`
-/

namespace A195878.P3251145449512520557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A077401 n

end

end A195878.P3251145449512520557

namespace A195878

/-- `1+2*A077401(n)` -/
def P3251145449512520557.Spec : Prop :=
  ∀ n, P3251145449512520557.a n = A195878 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3251145449512520557.correct : P3251145449512520557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195878] [A195878.P3251145449512520557.a, A195878.P6848829265565215381.a] [A077401, A077401.P17746106980255005460.a]

end A195878

/-! ## A195878.P17654498838004531348

`or(1, A040000(n)*A077401(n))`
-/

namespace A195878.P17654498838004531348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A040000 n * A077401 n)

end

end A195878.P17654498838004531348

namespace A195878

/-- `or(1, A040000(n)*A077401(n))` -/
def P17654498838004531348.Spec : Prop :=
  ∀ n, P17654498838004531348.a n = A195878 (n + 1)

end A195878

/-! ## A195878.P399199233516742249

`A202638(n+2)-A202638(A028310(n))`
-/

namespace A195878.P399199233516742249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202638 (n + 2) - A202638 (A028310 n).toNat

end

end A195878.P399199233516742249

namespace A195878

/-- `A202638(n+2)-A202638(A028310(n))` -/
def P399199233516742249.Spec : Prop :=
  ∀ n, P399199233516742249.a n = A195878 (n + 1)

end A195878

/-! ## A195878.P273417961478081638

`Δ[A202638(n+1)+A202638(A028310(n))]`
-/

namespace A195878.P273417961478081638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202638 (n + 1) + A202638 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195878.P273417961478081638

namespace A195878

/-- `Δ[A202638(n+1)+A202638(A028310(n))]` -/
def P273417961478081638.Spec : Prop :=
  ∀ n, P273417961478081638.a n = A195878 (n + 1)

end A195878

/-! ## A195878.P12656209517450865649

`A202638(n+2)-A202638(A065033(2*n))`
-/

namespace A195878.P12656209517450865649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202638 (n + 2) - A202638 (A065033 (2 * n)).toNat

end

end A195878.P12656209517450865649

namespace A195878

/-- `A202638(n+2)-A202638(A065033(2*n))` -/
def P12656209517450865649.Spec : Prop :=
  ∀ n, P12656209517450865649.a n = A195878 (n + 1)

end A195878

/-! ## A195878.P8999952121174075147

`A202638(n+4)%A202638(n+2)`
-/

namespace A195878.P8999952121174075147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202638 (n + 4)) (A202638 (n + 2))

end

end A195878.P8999952121174075147

namespace A195878

/-- `A202638(n+4)%A202638(n+2)` -/
def P8999952121174075147.Spec : Prop :=
  ∀ n, P8999952121174075147.a n = A195878 (n + 1)

end A195878

/-!
# A195879: Positive integers a for which there is a (1/2)-Pythagorean triple (a,b,c) satisfying a<=b.

The programs for A195879, there is no canonical definition to state claims against.
-/

/-! ## A195879.P10098614177995955041

`A000194(or(6, p?[A172000(n+1)]))`
-/

namespace A195879.P10098614177995955041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (Int.lor 6 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))).toNat

end

end A195879.P10098614177995955041

/-! ## A195879.P8529545312838882040

`A001462(A359908(3*(n+1))-A359908(n+1))`
-/

namespace A195879.P8529545312838882040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A359908 (3 * (n + 1)) - A359908 (n + 1)).toNat

end

end A195879.P8529545312838882040

/-! ## A195879.P8419455671214913248

`A001462(eq[n, A131390(n+1)])`
-/

namespace A195879.P8419455671214913248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195879.P8419455671214913248

/-! ## A195879.P11409016232261899202

`A130249(A357173(n+1)+A000217(n))`
-/

namespace A195879.P11409016232261899202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130249 (A357173 (n + 1) + A000217 n).toNat

end

end A195879.P11409016232261899202

/-! ## A195879.P2221085849295168614

`A026819(A333228(3*n+5)-A061775(n+3))`
-/

namespace A195879.P2221085849295168614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A333228 (3 * n + 5) - A061775 (n + 3)).toNat

end

end A195879.P2221085849295168614

/-!
# A195885: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=2.

The programs for A195885, there is no canonical definition to state claims against.
-/

/-! ## A195885.P197898432272003036

`A195892(eq[1, T(n-2,k-1)+T(n-1,k)+(T(n-1,k-1)-T(n-2,k-1))*row(n)])` with `a(0)=-1, a(1)=0, a(2)=1, a(3)=1, a(4)=-1, a(5)=1`
-/

namespace A195885.P197898432272003036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1, 1, -1, 1] fun n f2 =>
  SequenceMachineLib.triUp2Left f2 n + SequenceMachineLib.triUp f2 n + (SequenceMachineLib.triUpLeft f2 n - SequenceMachineLib.triUp2Left f2 n) * (SequenceMachineLib.triRow n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A195885.P197898432272003036

/-!
# A195886: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=8.

The programs for A195886, there is no canonical definition to state claims against.
-/

/-! ## A195886.P14493144765596204048

`A195892(∑[2+n])`
-/

namespace A195886.P14493144765596204048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195886.P14493144765596204048

/-!
# A195887: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=18.

The programs for A195887, there is no canonical definition to state claims against.
-/

/-! ## A195887.P4187297845774737738

`A195892(∑[n+3]+1)`
-/

namespace A195887.P4187297845774737738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A195887.P4187297845774737738

/-!
# A195888: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=32.

The programs for A195888, there is no canonical definition to state claims against.
-/

/-! ## A195888.P2021720795650695209

`A195892(record[a(n-1)+n])` with `a(0)=7, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A195888.P2021720795650695209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 1, 1, 3] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A195888.P2021720795650695209

/-!
# A195889: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=50.

The programs for A195889, there is no canonical definition to state claims against.
-/

/-! ## A195889.P4744282773850427851

`A195892(record[a(n-1)+n])` with `a(0)=1, a(1)=2, a(2)=24, a(3)=2`
-/

namespace A195889.P4744282773850427851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 24, 2] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A195889.P4744282773850427851

/-!
# A195890: Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <=72.

The programs for A195890, there is no canonical definition to state claims against.
-/

/-! ## A195890.P7060517896185719750

`A195892(A052905(n+3))`
-/

namespace A195890.P7060517896185719750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (A052905 (n + 3)).toNat

end

end A195890.P7060517896185719750

/-!
# A195892: T(n,k) = Number of lower triangles of an n X n integer array with all row and column sums zero and all row and column sums of squares <= 2k^2.

The programs for A195892, there is no canonical definition to state claims against.
-/

/-! ## A195892.P5514986085961152702

`A195522(n+1)%A119714(A003714(n+2))`
-/

namespace A195892.P5514986085961152702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195522 (n + 1)) (A119714 (A003714 (n + 2)).toNat)

end

end A195892.P5514986085961152702

/-! ## A195892.P5404268774690405466

`A195522(n+1)%A217916(A217925(n))`
-/

namespace A195892.P5404268774690405466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195522 (n + 1)) (A217916 (A217925 n).toNat)

end

end A195892.P5404268774690405466

/-!
# A195893: Number of lower triangles of a 5X5 integer array with all row and column sums zero and all row and column sums of squares <= 2n^2.

The programs for A195893, there is no canonical definition to state claims against.
-/

/-! ## A195893.P2759442360911955215

`A195892(A167499(n+3))`
-/

namespace A195893.P2759442360911955215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (A167499 (n + 3)).toNat

end

end A195893.P2759442360911955215

/-!
# A195894: Number of lower triangles of a 6X6 integer array with all row and column sums zero and all row and column sums of squares <= 2n^2.

The programs for A195894, there is no canonical definition to state claims against.
-/

/-! ## A195894.P14977890311955015048

`A195892(A056115(n)+21)`
-/

namespace A195894.P14977890311955015048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195892 (A056115 n + 21).toNat

end

end A195894.P14977890311955015048

/-!
# A195895: E.g.f. satisfies: A(x) = exp(-1) * Sum_{n>=0} exp(x*A(x)^n)/n!.

The programs for A195895, there is no canonical definition to state claims against.
-/

/-! ## A195895.P10409570553791193652

`A098181(A006963(n+1)-A319189(n))`
-/

namespace A195895.P10409570553791193652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098181 (A006963 (n + 1) - A319189 n).toNat

end

end A195895.P10409570553791193652

/-!
# A195896: Numbers of the form 2*p-1 or 3*p-1 where p is 1 or a prime.

The programs for A195896, the canonical program `A195896.P14358306679495744766` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195896 has offset 1).

The definition of A195896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A195896.P14358306679495744766

`∪[A001747(n+1), A112773(n+1)]-1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A195896

/-- `∪[A001747(n+1), A112773(n+1)]-1` -/
def P14358306679495744766.Spec : Prop :=
  ∀ n, P14358306679495744766.a n = A195896 (n + 1)

theorem P14358306679495744766.correct : P14358306679495744766.Spec := by
  intro n
  simp only [A195896, Nat.add_sub_cancel]

end A195896

/-! ## A195896.P3681449376528754649

`lt[a(floor(n/A006530(n+1)))+1, 2]` with `a(0)=2, a(1)=0, a(2)=0`
-/

namespace A195896.P3681449376528754649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / (A006530 (n + 1) : ℚ)⌋.toNat + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A195896.P3681449376528754649

namespace A195896

/-- `lt[a(floor(n/A006530(n+1)))+1, 2]` -/
def P3681449376528754649.Spec : Prop :=
  ∀ n, (P3681449376528754649.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P16590247631359829135

`∩[A047255(n+1), A196127(n+1)]`
-/

namespace A195896.P16590247631359829135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047255 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195896.P16590247631359829135

namespace A195896

/-- `∩[A047255(n+1), A196127(n+1)]` -/
def P16590247631359829135.Spec : Prop :=
  ∀ n, (P16590247631359829135.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P15829711760162895656

`eq[1, 37%A068794(n+1)]`
-/

namespace A195896.P15829711760162895656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 37 (A068794 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A195896.P15829711760162895656

namespace A195896

/-- `eq[1, 37%A068794(n+1)]` -/
def P15829711760162895656.Spec : Prop :=
  ∀ n, (P15829711760162895656.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P3507338407383293605

`eq[gcd(2, n), A346698(2*(n+1))]`
-/

namespace A195896.P3507338407383293605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A195896.P3507338407383293605

namespace A195896

/-- `eq[gcd(2, n), A346698(2*(n+1))]` -/
def P3507338407383293605.Spec : Prop :=
  ∀ n, (P3507338407383293605.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P1832188689694884170

`eq[or(1, n)+1-n, A346698(n+2+n)]`
-/

namespace A195896.P1832188689694884170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) + (1 - (n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (n + 2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P1832188689694884170

namespace A195896

/-- `eq[or(1, n)+1-n, A346698(n+2+n)]` -/
def P1832188689694884170.Spec : Prop :=
  ∀ n, (P1832188689694884170.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P8944395036723482016

`eq[A060278(n+1), A232991(n)]`
-/

namespace A195896.P8944395036723482016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060278 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232991 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P8944395036723482016

namespace A195896

/-- `eq[A060278(n+1), A232991(n)]` -/
def P8944395036723482016.Spec : Prop :=
  ∀ n, (P8944395036723482016.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P17962655288906920233

`eq[A071281(n), A305804(n+1)]`
-/

namespace A195896.P17962655288906920233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305804 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P17962655288906920233

namespace A195896

/-- `eq[A071281(n), A305804(n+1)]` -/
def P17962655288906920233.Spec : Prop :=
  ∀ n, (P17962655288906920233.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P11974194415983871058

`eq[A040001(n), A346697(n+1)]`
-/

namespace A195896.P11974194415983871058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346697 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P11974194415983871058

namespace A195896

/-- `eq[A040001(n), A346697(n+1)]` -/
def P11974194415983871058.Spec : Prop :=
  ∀ n, (P11974194415983871058.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P12510702005840584975

`eq[A131718(n), A346697(n+1)]`
-/

namespace A195896.P12510702005840584975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131718 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346697 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P12510702005840584975

namespace A195896

/-- `eq[A131718(n), A346697(n+1)]` -/
def P12510702005840584975.Spec : Prop :=
  ∀ n, (P12510702005840584975.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P17165305120944434679

`eq[A176059(n), A346703(n+1)]`
-/

namespace A195896.P17165305120944434679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346703 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P17165305120944434679

namespace A195896

/-- `eq[A176059(n), A346703(n+1)]` -/
def P17165305120944434679.Spec : Prop :=
  ∀ n, (P17165305120944434679.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P14032152029735490845

`eq[A176059(n), A347043(n+1)]`
-/

namespace A195896.P14032152029735490845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347043 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P14032152029735490845

namespace A195896

/-- `eq[A176059(n), A347043(n+1)]` -/
def P14032152029735490845.Spec : Prop :=
  ∀ n, (P14032152029735490845.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P6100193186369842666

`eq[A014673(n+1), A133419(n+1)]`
-/

namespace A195896.P6100193186369842666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133419 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P6100193186369842666

namespace A195896

/-- `eq[A014673(n+1), A133419(n+1)]` -/
def P6100193186369842666.Spec : Prop :=
  ∀ n, (P6100193186369842666.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P9294046101300437362

`eq[A085392(n+1), A133419(n+1)]`
-/

namespace A195896.P9294046101300437362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133419 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P9294046101300437362

namespace A195896

/-- `eq[A085392(n+1), A133419(n+1)]` -/
def P9294046101300437362.Spec : Prop :=
  ∀ n, (P9294046101300437362.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P7443249760631961562

`eq[A101606(n+1), A123565(n+1)]`
-/

namespace A195896.P7443249760631961562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123565 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P7443249760631961562

namespace A195896

/-- `eq[A101606(n+1), A123565(n+1)]` -/
def P7443249760631961562.Spec : Prop :=
  ∀ n, (P7443249760631961562.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P2969724093377460151

`eq[A060278(n+1), A167356(n+1)]`
-/

namespace A195896.P2969724093377460151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060278 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167356 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P2969724093377460151

namespace A195896

/-- `eq[A060278(n+1), A167356(n+1)]` -/
def P2969724093377460151.Spec : Prop :=
  ∀ n, (P2969724093377460151.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P9342166244862529348

`eq[A054576(n+1), A175307(n+1)]`
-/

namespace A195896.P9342166244862529348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175307 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P9342166244862529348

namespace A195896

/-- `eq[A054576(n+1), A175307(n+1)]` -/
def P9342166244862529348.Spec : Prop :=
  ∀ n, (P9342166244862529348.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P4507061533560820827

`eq[A063928(n+1), A175307(n+1)]`
-/

namespace A195896.P4507061533560820827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063928 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175307 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P4507061533560820827

namespace A195896

/-- `eq[A063928(n+1), A175307(n+1)]` -/
def P4507061533560820827.Spec : Prop :=
  ∀ n, (P4507061533560820827.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P14410427065738708237

`eq[A122179(n+1), A123565(n+1)]`
-/

namespace A195896.P14410427065738708237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123565 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P14410427065738708237

namespace A195896

/-- `eq[A122179(n+1), A123565(n+1)]` -/
def P14410427065738708237.Spec : Prop :=
  ∀ n, (P14410427065738708237.a n : ℤ) = A195896 (n + 1)

end A195896

/-! ## A195896.P6122325668947111332

`eq[A101606(n+1), A167356(n+1)]`
-/

namespace A195896.P6122325668947111332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167356 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195896.P6122325668947111332

namespace A195896

/-- `eq[A101606(n+1), A167356(n+1)]` -/
def P6122325668947111332.Spec : Prop :=
  ∀ n, (P6122325668947111332.a n : ℤ) = A195896 (n + 1)

end A195896

/-!
# A195899: Number of nXnXn 0..6 triangular arrays with each element x equal to the number its neighbors equal to 2,0,1,0,0,0,0 for x=0,1,2,3,4,5,6.

The programs for A195899, there is no canonical definition to state claims against.
-/

/-! ## A195899.P15619104770646401150

`A074148(n+1)+A047277(A140049(n))`
-/

namespace A195899.P15619104770646401150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (n + 1) + A047277 (A140049 n).toNat

end

end A195899.P15619104770646401150

