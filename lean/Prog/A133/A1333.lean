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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C046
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C000
import Seq.B008.C000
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
# A133300: Square array read along upward antidiagonals. S(n,m) is the number of domino tilings of an n-row and m-column checkerboard with a black upper-left square, where any vertical dominoes are allowed and horizontal dominoes must be placed so that the black square is on the left.

The programs for A133300, there is no canonical definition to state claims against.
-/

/-! ## A133300.P2585955204832020841

`A000030(A155998(n)^A119467(n))`
-/

namespace A133300.P2585955204832020841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (SequenceMachineLib.roundAway ((A155998 n : ℚ) ^ (A119467 n : ℤ))).toNat

end

end A133300.P2585955204832020841

/-! ## A133300.P14438825063343553150

`A001221(A155998(n)^A119467(n)+1)`
-/

namespace A133300.P14438825063343553150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway ((A155998 n : ℚ) ^ (A119467 n : ℤ) + 1)).toNat

end

end A133300.P14438825063343553150

/-! ## A133300.P4813527036367292552

`A000217(A155998(n)^A119467(n))%4`
-/

namespace A133300.P4813527036367292552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (SequenceMachineLib.roundAway ((A155998 n : ℚ) ^ (A119467 n : ℤ))).toNat) 4

end

end A133300.P4813527036367292552

/-! ## A133300.P6504363492502569070

`A072170(n)%A123285(A099390(n+1))`
-/

namespace A133300.P6504363492502569070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072170 n) (A123285 ((A099390 (n + 1)).toNat + 21))

end

end A133300.P6504363492502569070

/-! ## A133300.P3597525254538179437

`A179010(A268944(n+2)+1)`
-/

namespace A133300.P3597525254538179437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179010 (A268944 (n + 2) + 1).toNat

end

end A133300.P3597525254538179437

/-!
# A133301: a(n) is the n-th pentagonal number which is the sum of two consecutive pentagonal numbers.

The programs for A133301, there is no canonical definition to state claims against.
-/

/-! ## A133301.P2028030316629031269

`C(3*A144941(n+1), 2)/3`
-/

namespace A133301.P2028030316629031269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * A144941 (n + 1)).toNat 2 : ℚ) / 3

end

end A133301.P2028030316629031269

/-!
# A133305: a(n) = (1/n)*Sum_{i=0..n-1} C(n,i)*C(n,i+1)*4^i*5^(n-i), a(0) = 1.

The programs for A133305, the canonical program `A133305.P1221624858866116569` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133305 has offset 0).

The definition of A133305 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133305.P1221624858866116569

`∑{#}[n, A088617(C(n+1, 2)+#)*4^#]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133305

/-- `∑{#}[n, A088617(C(n+1, 2)+#)*4^#]` -/
def P1221624858866116569.Spec : Prop :=
  ∀ n, P1221624858866116569.a n = A133305 n

theorem P1221624858866116569.correct : P1221624858866116569.Spec := by
  intro n
  simp only [A133305]

end A133305

/-! ## A133305.P16145171056111771033

`∑{#}[n, A060693(C(n+1, 2)+#)*4^(n-#)]`
-/

namespace A133305.P16145171056111771033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A060693 (Nat.choose (n + 1) 2 + k) : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133305.P16145171056111771033

namespace A133305

/-- `∑{#}[n, A060693(C(n+1, 2)+#)*4^(n-#)]` -/
def P16145171056111771033.Spec : Prop :=
  ∀ n, P16145171056111771033.a n = (A133305 n : ℚ)

end A133305

/-! ## A133305.P12043347577718014026

`A297899(∑[n])`
-/

namespace A133305.P12043347577718014026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297899 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A133305.P12043347577718014026

namespace A133305

/-- `A297899(∑[n])` -/
def P12043347577718014026.Spec : Prop :=
  ∀ n, P12043347577718014026.a n = A133305 n

end A133305

/-! ## A133305.P9919665030461352421

`record[A297899(n)]`
-/

namespace A133305.P9919665030461352421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297899 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133305.P9919665030461352421

namespace A133305

/-- `record[A297899(n)]` -/
def P9919665030461352421.Spec : Prop :=
  ∀ n, P9919665030461352421.a n = A133305 n

end A133305

/-! ## A133305.P7443377656267240671

`∑{#}[n, C(n+#, 2*#)*A000108(#)*4^#]`
-/

namespace A133305.P7443377656267240671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + k) (2 * k) : ℤ) * A000108 k * (4 ^ k : ℤ)

end

end A133305.P7443377656267240671

namespace A133305

/-- `∑{#}[n, C(n+#, 2*#)*A000108(#)*4^#]` -/
def P7443377656267240671.Spec : Prop :=
  ∀ n, P7443377656267240671.a n = A133305 n

end A133305

/-!
# A133306: a(n) = (1/n)*Sum_{i=0..n-1} C(n,i)*C(n,i+1)*5^i*6^(n-i), a(0)=1.

The programs for A133306, there is no canonical definition to state claims against.
-/

/-! ## A133306.P6974186947197648965

`∑{#}[n, A088617(C(n+1, 2)+#)*5^#]`
-/

namespace A133306.P6974186947197648965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A088617 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ)

end

end A133306.P6974186947197648965

/-! ## A133306.P5770610996328221233

`A131846(n+1)+floor(A131846(n+1)/5)`
-/

namespace A133306.P5770610996328221233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131846 (n + 1) + ⌊(A131846 (n + 1) : ℚ) / 5⌋

end

end A133306.P5770610996328221233

/-! ## A133306.P10070889688170909049

`A107702(eq[6, C(comp[∑[n]]-n, 2)-n])`
-/

namespace A133306.P10070889688170909049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133306.P10070889688170909049

/-!
# A133307: a(n) = (1/n)*Sum_{i=0..n-1} C(n,i)*C(n,i+1)*6^i*7^(n-i), a(0)=1.

The programs for A133307, the canonical program `A133307.P7602745450110270085` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133307 has offset 0).

The definition of A133307 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133307.P7602745450110270085

`∑{#}[n, A088617(C(n+1, 2)+#)*6^#]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133307

/-- `∑{#}[n, A088617(C(n+1, 2)+#)*6^#]` -/
def P7602745450110270085.Spec : Prop :=
  ∀ n, P7602745450110270085.a n = A133307 n

theorem P7602745450110270085.correct : P7602745450110270085.Spec := by
  intro n
  simp only [A133307]

end A133307

/-! ## A133307.P1431291970566748812

`∑{#}[n, A060693(C(n+1, 2)+#)*6^(n-#)]`
-/

namespace A133307.P1431291970566748812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A060693 (Nat.choose (n + 1) 2 + k) : ℚ) * (6 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133307.P1431291970566748812

namespace A133307

/-- `∑{#}[n, A060693(C(n+1, 2)+#)*6^(n-#)]` -/
def P1431291970566748812.Spec : Prop :=
  ∀ n, P1431291970566748812.a n = (A133307 n : ℚ)

end A133307

/-! ## A133307.P15516323150233176284

`A107702(eq[6, A025581(n)])`
-/

namespace A133307.P15516323150233176284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133307.P15516323150233176284

namespace A133307

/-- `A107702(eq[6, A025581(n)])` -/
def P15516323150233176284.Spec : Prop :=
  ∀ n, P15516323150233176284.a n = A133307 n

end A133307

/-!
# A133308: a(n) = (1/n)*Sum_{i=0..n-1} C(n,i)*C(n,i+1)*7^i*8^(n-i), a(0)=1.

The programs for A133308, there is no canonical definition to state claims against.
-/

/-! ## A133308.P7273965920627178430

`A107702(eq[5, row(n)-2-col(n)])`
-/

namespace A133308.P7273965920627178430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - 2 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133308.P7273965920627178430

/-!
# A133309: a(n) = (1/n)*Sum_{i=0..n-1} C(n,i)*C(n,i+1)*8^i*9^(n-i), a(0)=1.

The programs for A133309, the canonical program `A133309.P13675752490361519804` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133309 has offset 0).

The definition of A133309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133309.P13675752490361519804

`∑{#}[n, A088617(C(n+1, 2)+#)*8^#]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133309

/-- `∑{#}[n, A088617(C(n+1, 2)+#)*8^#]` -/
def P13675752490361519804.Spec : Prop :=
  ∀ n, P13675752490361519804.a n = A133309 n

theorem P13675752490361519804.correct : P13675752490361519804.Spec := by
  intro n
  simp only [A133309]

end A133309

/-! ## A133309.P10321744315235076779

`∑{#}[n, A060693(C(n+1, 2)+#)*8^(n-#)]`
-/

namespace A133309.P10321744315235076779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A060693 (Nat.choose (n + 1) 2 + k) : ℚ) * (8 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133309.P10321744315235076779

namespace A133309

/-- `∑{#}[n, A060693(C(n+1, 2)+#)*8^(n-#)]` -/
def P10321744315235076779.Spec : Prop :=
  ∀ n, P10321744315235076779.a n = (A133309 n : ℚ)

end A133309

/-! ## A133309.P15441894139301557227

`A107702(eq[8, A025581(n)])`
-/

namespace A133309.P15441894139301557227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133309.P15441894139301557227

namespace A133309

/-- `A107702(eq[8, A025581(n)])` -/
def P15441894139301557227.Spec : Prop :=
  ∀ n, P15441894139301557227.a n = A133309 n

end A133309

/-!
# A133310: a(3n) = 2n+1, a(3n+1) = 2n+2, a(3n+2) = 2n+1.

The programs for A133310, the canonical program `A133310.P8393006786652813398` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133310 has offset 0).

The definition of A133310 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133310.P8393006786652813398

`ogf((1+x-x^2+x^3)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133310

/-- `ogf((1+x-x^2+x^3)/(1-x-x^3+x^4))` -/
def P8393006786652813398.Spec : Prop :=
  ∀ n, P8393006786652813398.a n = A133310 n

theorem P8393006786652813398.correct : P8393006786652813398.Spec := by
  intro n
  simp only [A133310]

end A133310

/-! ## A133310.P15357161465451030404

`2+a(n-3)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A133310.P15357161465451030404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 + a (n - 3)

end

end A133310.P15357161465451030404

namespace A133310

/-- `2+a(n-3)` -/
def P15357161465451030404.Spec : Prop :=
  ∀ n, (P15357161465451030404.a n : ℤ) = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P15357161465451030404.correct : P15357161465451030404.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P15357161465451030404.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P14280099246646007717

`ceil(or(2, comp[or(3, n)])/2)`
-/

namespace A133310.P14280099246646007717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2⌉

end

end A133310.P14280099246646007717

namespace A133310

/-- `ceil(or(2, comp[or(3, n)])/2)` -/
def P14280099246646007717.Spec : Prop :=
  ∀ n, P14280099246646007717.a n = A133310 n

end A133310

/-! ## A133310.P4004866385046319529

`∑[3-2^(n%3)]-1`
-/

namespace A133310.P4004866385046319529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (2 ^ (n % 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A133310.P4004866385046319529

namespace A133310

/-- `∑[3-2^(n%3)]-1` -/
def P4004866385046319529.Spec : Prop :=
  ∀ n, P4004866385046319529.a n = A133310 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4004866385046319529.correct : P4004866385046319529.Spec := by
  sequence_tactic Tactics.keepers_merged [A133310] [A133310.P4004866385046319529.f1, A133310.P4004866385046319529.a, A133310.P8393006786652813398.a] []

end A133310

/-! ## A133310.P9949807608182110852

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=-1, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A133310.P9949807608182110852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, -1, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133310.P9949807608182110852

namespace A133310

/-- `∑[floor(a(n-3))]` -/
def P9949807608182110852.Spec : Prop :=
  ∀ n, P9949807608182110852.a n = A133310 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9949807608182110852.correct : P9949807608182110852.Spec := by
  sequence_tactic Tactics.keepers_merged [A133310] [A133310.P9949807608182110852.f1, A133310.P9949807608182110852.a, A133310.P8393006786652813398.a] []

end A133310

/-! ## A133310.P7393773470613651771

`2-floor(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A133310.P7393773470613651771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 - (-a (n - 3))

end

end A133310.P7393773470613651771

namespace A133310

/-- `2-floor(-a(n-3))` -/
def P7393773470613651771.Spec : Prop :=
  ∀ n, P7393773470613651771.a n = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P7393773470613651771.correct : P7393773470613651771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P7393773470613651771.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P1229183246897207202

`2-ceil(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A133310.P1229183246897207202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 - (-a (n - 3))

end

end A133310.P1229183246897207202

namespace A133310

/-- `2-ceil(-a(n-3))` -/
def P1229183246897207202.Spec : Prop :=
  ∀ n, P1229183246897207202.a n = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P1229183246897207202.correct : P1229183246897207202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P1229183246897207202.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P9452910001073226763

`2-round(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=1`

`round` is left out, it is the identity on integers.
-/

namespace A133310.P9452910001073226763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 - (-a (n - 3))

end

end A133310.P9452910001073226763

namespace A133310

/-- `2-round(-a(n-3))` -/
def P9452910001073226763.Spec : Prop :=
  ∀ n, P9452910001073226763.a n = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P9452910001073226763.correct : P9452910001073226763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P9452910001073226763.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P15755722754105884548

`∑[3-gcd(4, (n+1)%3)]-1`
-/

namespace A133310.P15755722754105884548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (Nat.gcd 4 ((n + 1) % 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A133310.P15755722754105884548

namespace A133310

/-- `∑[3-gcd(4, (n+1)%3)]-1` -/
def P15755722754105884548.Spec : Prop :=
  ∀ n, P15755722754105884548.a n = A133310 n

end A133310

/-! ## A133310.P18425588644588439900

`4-(4/2-a(n-3))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A133310.P18425588644588439900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  4 - ((4 : ℚ) / 2 - a (n - 3))

end

end A133310.P18425588644588439900

namespace A133310

/-- `4-(4/2-a(n-3))` -/
def P18425588644588439900.Spec : Prop :=
  ∀ n, P18425588644588439900.a n = (A133310 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18425588644588439900.correct : P18425588644588439900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P18425588644588439900.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P3385150004094900039

`3-(1-a(n-3))%n` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A133310.P3385150004094900039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  3 - Int.tmod (1 - a (n - 3)) (n : ℤ)

end

end A133310.P3385150004094900039

namespace A133310

/-- `3-(1-a(n-3))%n` -/
def P3385150004094900039.Spec : Prop :=
  ∀ n, P3385150004094900039.a n = A133310 n

end A133310

/-! ## A133310.P11209842036791608054

`∑[3-a(a(n-2))]-n` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A133310.P11209842036791608054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  3 - f1 (f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A133310.P11209842036791608054

namespace A133310

/-- `∑[3-a(a(n-2))]-n` -/
def P11209842036791608054.Spec : Prop :=
  ∀ n, P11209842036791608054.a n = A133310 n

end A133310

/-! ## A133310.P8210659694910670315

`n-floor(n-2-a(n-3))` with `a(0)=1, a(1)=2, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A133310.P8210659694910670315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  (n : ℤ) - ((n : ℤ) - 2 - a (n - 3))

end

end A133310.P8210659694910670315

namespace A133310

/-- `n-floor(n-2-a(n-3))` -/
def P8210659694910670315.Spec : Prop :=
  ∀ n, P8210659694910670315.a n = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P8210659694910670315.correct : P8210659694910670315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P8210659694910670315.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P5373448244754132408

`n-(a(n-1)-(n-a(n-2)))` with `a(0)=1, a(1)=2`
-/

namespace A133310.P5373448244754132408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) - (a (n - 1) - ((n : ℤ) - a (n - 2)))

end

end A133310.P5373448244754132408

namespace A133310

/-- `n-(a(n-1)-(n-a(n-2)))` -/
def P5373448244754132408.Spec : Prop :=
  ∀ n, P5373448244754132408.a n = A133310 n

/-- Found by the tactic `generating_function`. -/
theorem P5373448244754132408.correct : P5373448244754132408.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133310, Nat.add_sub_cancel, A133310.P5373448244754132408.a, A133310.P8393006786652813398.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133310

/-! ## A133310.P9314482138926648719

`eq[and(n+3, n-2), and(n, n+3)]-(2*n+1)`
-/

namespace A133310.P9314482138926648719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 3 : ℤ) ((n : ℤ) - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n : ℤ) - (2 * n + 1 : ℤ)

end

end A133310.P9314482138926648719

namespace A133310

/-- `eq[and(n+3, n-2), and(n, n+3)]-(2*n+1)` -/
def P9314482138926648719.Spec : Prop :=
  ∀ n, P9314482138926648719.a n = A133310 n

end A133310

/-! ## A133310.P13887006083265381689

`∑[2-A101000(n)]-1`
-/

namespace A133310.P13887006083265381689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A101000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A133310.P13887006083265381689

namespace A133310

/-- `∑[2-A101000(n)]-1` -/
def P13887006083265381689.Spec : Prop :=
  ∀ n, P13887006083265381689.a n = A133310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13887006083265381689.correct : P13887006083265381689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133310] [A133310.P13887006083265381689.f1, A133310.P13887006083265381689.a, A133310.P8393006786652813398.a] [A101000, A101000.P8769212031880855485.a]

end A133310

/-! ## A133310.P1829281748465782843

`∑[2-A069705(n)]+n`
-/

namespace A133310.P1829281748465782843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A069705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A133310.P1829281748465782843

namespace A133310

/-- `∑[2-A069705(n)]+n` -/
def P1829281748465782843.Spec : Prop :=
  ∀ n, P1829281748465782843.a n = A133310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1829281748465782843.correct : P1829281748465782843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133310] [A133310.P1829281748465782843.f1, A133310.P1829281748465782843.a, A133310.P8393006786652813398.a] [A069705, A069705.P2145631425404747954.a]

end A133310

/-! ## A133310.P3382283884577474427

`A047610(n+1)-2*n`
-/

namespace A133310.P3382283884577474427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047610 (n + 1) - (2 * n : ℤ)

end

end A133310.P3382283884577474427

namespace A133310

/-- `A047610(n+1)-2*n` -/
def P3382283884577474427.Spec : Prop :=
  ∀ n, P3382283884577474427.a n = A133310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3382283884577474427.correct : P3382283884577474427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133310] [A133310.P3382283884577474427.a, A133310.P8393006786652813398.a] [A047610, A047610.P13231090849894031944.a]

end A133310

/-! ## A133310.P5403229130892064949

`n+1-A261557(n)/2`
-/

namespace A133310.P5403229130892064949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A261557 n : ℚ) / 2

end

end A133310.P5403229130892064949

namespace A133310

/-- `n+1-A261557(n)/2` -/
def P5403229130892064949.Spec : Prop :=
  ∀ n, P5403229130892064949.a n = (A133310 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5403229130892064949.correct : P5403229130892064949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133310] [A133310.P5403229130892064949.a, A133310.P8393006786652813398.a] [A261557, A261557.P6247230000579339855.a]

end A133310

/-! ## A133310.P9360760682434858989

`A047440(n+1)-Δ[n²]`
-/

namespace A133310.P9360760682434858989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047440 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A133310.P9360760682434858989

namespace A133310

/-- `A047440(n+1)-Δ[n²]` -/
def P9360760682434858989.Spec : Prop :=
  ∀ n, P9360760682434858989.a n = A133310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9360760682434858989.correct : P9360760682434858989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133310] [A133310.P9360760682434858989.f1, A133310.P9360760682434858989.a, A133310.P8393006786652813398.a] [A047440, A047440.P1123995831474827158.a]

end A133310

/-!
# A133311: The nonnegative integers reordered in groups of 5 even numbers followed by 5 odd numbers.

The programs for A133311, the canonical program `A133311.P8490005249360119845` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133311 has offset 0).

The definition of A133311 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133311.P8490005249360119845

`a(n-10)+10` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6, a(4)=8, a(5)=1, a(6)=3, a(7)=5, a(8)=7, a(9)=9`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133311

/-- `a(n-10)+10` -/
def P8490005249360119845.Spec : Prop :=
  ∀ n, (P8490005249360119845.a n : ℤ) = A133311 n

theorem P8490005249360119845.correct : P8490005249360119845.Spec := by
  intro n
  simp only [A133311]

end A133311

/-! ## A133311.P10615079928980272461

`ogf((2x+2x^2+2x^3+2x^4-7x^5+2x^6+2x^7+2x^8+2x^9+x^10)/(1-x-x^10+x^11))`
-/

namespace A133311.P10615079928980272461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 2, 2, -7, 2, 2, 2, 2, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A133311.P10615079928980272461

namespace A133311

/-- `ogf((2x+2x^2+2x^3+2x^4-7x^5+2x^6+2x^7+2x^8+2x^9+x^10)/(1-x-x^10+x^11))` -/
def P10615079928980272461.Spec : Prop :=
  ∀ n, P10615079928980272461.a n = A133311 n

/-- Found by the tactic `generating_function`. -/
theorem P10615079928980272461.correct : P10615079928980272461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133311, Nat.add_sub_cancel, A133311.P10615079928980272461.a, A133311.P8490005249360119845.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 11 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 11) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 10 = m by omega, show m < m + 10 by omega, show m + 11 - 10 = m + 1 by omega, show m + 1 < m + 11 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 11) _ _ (by simp)]
        simp only [show m + 11 - 10 = m + 1 by omega, show m + 1 < m + 11 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133311

/-! ## A133311.P13996250402891366055

`char[comp[2*n-n%5]]+(n+5)%10-5+n`
-/

namespace A133311.P13996250402891366055
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n % 5 : ℕ) : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ((((n + 5) % 10 : ℕ) : ℤ) - 5 + (n : ℤ))

end

end A133311.P13996250402891366055

namespace A133311

/-- `char[comp[2*n-n%5]]+(n+5)%10-5+n` -/
def P13996250402891366055.Spec : Prop :=
  ∀ n, P13996250402891366055.a n = A133311 n

end A133311

/-! ## A133311.P9386634760060811466

`A065164(A065186(n+4))-4`
-/

namespace A133311.P9386634760060811466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065164 (A065186 (n + 4)).toNat - 4

end

end A133311.P9386634760060811466

namespace A133311

/-- `A065164(A065186(n+4))-4` -/
def P9386634760060811466.Spec : Prop :=
  ∀ n, P9386634760060811466.a n = A133311 n

end A133311

/-! ## A133311.P6124305331937869509

`A065168(A065187(3*n+5))-(2*n+5)`
-/

namespace A133311.P6124305331937869509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065168 (A065187 (3 * n + 5)).toNat - (2 * n + 5 : ℤ)

end

end A133311.P6124305331937869509

namespace A133311

/-- `A065168(A065187(3*n+5))-(2*n+5)` -/
def P6124305331937869509.Spec : Prop :=
  ∀ n, P6124305331937869509.a n = A133311 n

end A133311

/-! ## A133311.P8368020934133185157

`A076314(A008554(2*n+1))`
-/

namespace A133311.P8368020934133185157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076314 (A008554 (2 * n + 1)).toNat

end

end A133311.P8368020934133185157

namespace A133311

/-- `A076314(A008554(2*n+1))` -/
def P8368020934133185157.Spec : Prop :=
  ∀ n, P8368020934133185157.a n = A133311 n

end A133311

/-! ## A133311.P13934729785393678362

`A080463(A051022(n)+A010879(n))`
-/

namespace A133311.P13934729785393678362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080463 (A051022 n + A010879 n).toNat

end

end A133311.P13934729785393678362

namespace A133311

/-- `A080463(A051022(n)+A010879(n))` -/
def P13934729785393678362.Spec : Prop :=
  ∀ n, P13934729785393678362.a n = A133311 n

end A133311

/-! ## A133311.P5621899886014006980

`A004092(n)-∑{digits}[A081594(A051022(n)), #]+n`
-/

namespace A133311.P5621899886014006980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081594 (A051022 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n - ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)

end

end A133311.P5621899886014006980

namespace A133311

/-- `A004092(n)-∑{digits}[A081594(A051022(n)), #]+n` -/
def P5621899886014006980.Spec : Prop :=
  ∀ n, P5621899886014006980.a n = A133311 n

end A133311

/-! ## A133311.P11646598656550359602

`A004092(2*n-n)-(∑{digits}[A081594(A051022(n)), #]-n)`
-/

namespace A133311.P11646598656550359602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081594 (A051022 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 (2 * n - n) - (((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) - (n : ℤ))

end

end A133311.P11646598656550359602

namespace A133311

/-- `A004092(2*n-n)-(∑{digits}[A081594(A051022(n)), #]-n)` -/
def P11646598656550359602.Spec : Prop :=
  ∀ n, P11646598656550359602.a n = A133311 n

end A133311

/-! ## A133311.P7190556729519092778

`A169933(n)+A169910(n)%2`
-/

namespace A133311.P7190556729519092778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169933 n + Int.tmod (A169910 n) 2

end

end A133311.P7190556729519092778

namespace A133311

/-- `A169933(n)+A169910(n)%2` -/
def P7190556729519092778.Spec : Prop :=
  ∀ n, P7190556729519092778.a n = A133311 n

end A133311

/-!
# A133313: Primes p such that 3p-2 and 3p+2 are primes (see A125272) and its decimal representation finishes with 3.

The programs for A133313, there is no canonical definition to state claims against.
-/

/-! ## A133313.P629631444068248094

`∩[A030431(n+1), A125272(n+1)]`
-/

namespace A133313.P629631444068248094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P629631444068248094

/-! ## A133313.P17662725132781942349

`p?[ceil(A289353(n+1)/3)]`
-/

namespace A133313.P17662725132781942349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A289353 (n + 1) : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133313.P17662725132781942349

/-! ## A133313.P9306120940582475962

`∩[A030431(n+1), A157834(n+1)]`
-/

namespace A133313.P9306120940582475962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P9306120940582475962

/-! ## A133313.P4729880566899433379

`∩[A045429(n+1), A125272(n+1)]`
-/

namespace A133313.P4729880566899433379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P4729880566899433379

/-! ## A133313.P11664436653938704959

`∩[A045435(n+1), A125272(n+1)]`
-/

namespace A133313.P11664436653938704959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P11664436653938704959

/-! ## A133313.P14996246117122298940

`∩[A045429(n+1), A157834(n+1)]`
-/

namespace A133313.P14996246117122298940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045429 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P14996246117122298940

/-! ## A133313.P5236257060908763852

`∩[A045435(n+1), A157834(n+1)]`
-/

namespace A133313.P5236257060908763852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P5236257060908763852

/-! ## A133313.P16406267666037911835

`∩[A004617(n+1), A125272(n+1)]`
-/

namespace A133313.P16406267666037911835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P16406267666037911835

/-! ## A133313.P18376970199449173695

`∩[A045428(n+1), A125272(n+1)]`
-/

namespace A133313.P18376970199449173695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P18376970199449173695

/-! ## A133313.P16449093649410409236

`∩[A045428(n+1), A157834(n+1)]`
-/

namespace A133313.P16449093649410409236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P16449093649410409236

/-! ## A133313.P13892232475944759563

`∩[A125272(n+1), A354935(n+1)]`
-/

namespace A133313.P13892232475944759563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P13892232475944759563

/-! ## A133313.P16459916437563297520

`∩[A125272(n+1), A017305(n)]`
-/

namespace A133313.P16459916437563297520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P16459916437563297520

/-! ## A133313.P6859879025029317028

`∩[A125272(n+1), A277590(n+1)]`
-/

namespace A133313.P6859879025029317028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P6859879025029317028

/-! ## A133313.P14718565183266530670

`filter[A125272(n+1), A185706(#)]`
-/

namespace A133313.P14718565183266530670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185706 (f1 j).toNat = 1) n)

end

end A133313.P14718565183266530670

/-! ## A133313.P10719307779625216355

`filter[A157834(n+1), A185706(#)]`
-/

namespace A133313.P10719307779625216355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185706 (f1 j).toNat = 1) n)

end

end A133313.P10719307779625216355

/-! ## A133313.P6237807487778997125

`∩[A125272(n+1), A016885(n)]`
-/

namespace A133313.P6237807487778997125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P6237807487778997125

/-! ## A133313.P5061659377611301227

`∩[A125272(n+1), A075326(n)]`
-/

namespace A133313.P5061659377611301227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075326 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P5061659377611301227

/-! ## A133313.P17037935566127037634

`∩[A125272(n+1), A016873(n)+1]`
-/

namespace A133313.P17037935566127037634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P17037935566127037634

/-! ## A133313.P1572435179517587340

`∩[A109474(n+1), A125272(n+1)]`
-/

namespace A133313.P1572435179517587340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109474 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P1572435179517587340

/-! ## A133313.P10159434077855530496

`∩[A125272(n+1), A235089(n+1)]`
-/

namespace A133313.P10159434077855530496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133313.P10159434077855530496

/-!
# A133315: Positive discriminants of orders of quadratic fields with class number 1.

The programs for A133315, there is no canonical definition to state claims against.
-/

/-! ## A133315.P13664637315043212873

`record[A079896(n+1)/A133707(A262027(n+1))]`
-/

namespace A133315.P13664637315043212873
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079896 (n + 1) : ℚ) / (A133707 (A262027 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133315.P13664637315043212873

/-! ## A133315.P17137883746419051685

`eq[A062892(n), A319951((n+1)*and(2, n))]`
-/

namespace A133315.P17137883746419051685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062892 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 ((n + 1) * Nat.land 2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A133315.P17137883746419051685

/-! ## A133315.P3982134957944371997

`eq[A000096(A284609(n+1)), A062892(n)]`
-/

namespace A133315.P3982134957944371997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (A284609 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062892 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A133315.P3982134957944371997

/-! ## A133315.P17708210310853440515

`eq[A056926(n), A165326(A001305(n))]`
-/

namespace A133315.P17708210310853440515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 (A001305 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A133315.P17708210310853440515

/-! ## A133315.P7757135534864293247

`A085983(A178439(n+1))+A079896(n+1)`
-/

namespace A133315.P7757135534864293247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085983 (A178439 (n + 1)).toNat + A079896 (n + 1)

end

end A133315.P7757135534864293247

/-!
# A133316: G.f.: 1/(1-x) = Sum_{n>=0} a(n)*x^n/(1+x)^(n^2).

The programs for A133316, there is no canonical definition to state claims against.
-/

/-! ## A133316.P11043559863628894900

`A000010(record[A121281(n)]+2^(A298972(n)+1))/2`
-/

namespace A133316.P11043559863628894900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121281 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) + (2 : ℚ) ^ (A298972 n + 1 : ℤ))).toNat : ℚ) / 2

end

end A133316.P11043559863628894900

/-! ## A133316.P18203661464261487076

`A090735(∑[n^n]+1)`
-/

namespace A133316.P18203661464261487076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090735 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A133316.P18203661464261487076

/-!
# A133317: Dimensions of certain Lie algebra (see reference for precise definition).

The programs for A133317, the canonical program `A133317.P16361294360985852769` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133317 has offset 0).

The definition of A133317 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133317.P15750841239354049857

`ogf((1+25x+100x^2+100x^3+25x^4+x^5)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A133317.P15750841239354049857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 25, 100, 100, 25, 1] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A133317.P15750841239354049857

namespace A133317

/-- `ogf((1+25x+100x^2+100x^3+25x^4+x^5)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P15750841239354049857.Spec : Prop :=
  ∀ n, P15750841239354049857.a n = A133317 n

end A133317

/-! ## A133317.P16361294360985852769

`Δ[C(n+4, 5)²]`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133317

/-- `Δ[C(n+4, 5)²]` -/
def P16361294360985852769.Spec : Prop :=
  ∀ n, P16361294360985852769.a n = A133317 n

theorem P16361294360985852769.correct : P16361294360985852769.Spec := by
  intro n
  simp only [A133317]

end A133317

/-! ## A133317.P4935330368465341900

`Δ[∑[∑[∑[∑[n]]]]²]`
-/

namespace A133317.P4935330368465341900
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A133317.P4935330368465341900

namespace A133317

/-- `Δ[∑[∑[∑[∑[n]]]]²]` -/
def P4935330368465341900.Spec : Prop :=
  ∀ n, P4935330368465341900.a n = A133317 n

end A133317

/-! ## A133317.P2507859720847951304

`record[Δ[(C(n, 5)-char[1])²]]`
-/

namespace A133317.P2507859720847951304
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 5 : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P2507859720847951304

namespace A133317

/-- `record[Δ[(C(n, 5)-char[1])²]]` -/
def P2507859720847951304.Spec : Prop :=
  ∀ n, P2507859720847951304.a n = A133317 n

end A133317

/-! ## A133317.P17742596849502879964

`record[Δ[(C(n, 5)-char[1])^2]]`
-/

namespace A133317.P17742596849502879964
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 5 : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P17742596849502879964

namespace A133317

/-- `record[Δ[(C(n, 5)-char[1])^2]]` -/
def P17742596849502879964.Spec : Prop :=
  ∀ n, P17742596849502879964.a n = A133317 n

end A133317

/-! ## A133317.P7833252587368256086

`record[A213548(n+1)*A213561(n+1)]`
-/

namespace A133317.P7833252587368256086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213548 (n + 1) * A213561 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P7833252587368256086

namespace A133317

/-- `record[A213548(n+1)*A213561(n+1)]` -/
def P7833252587368256086.Spec : Prop :=
  ∀ n, P7833252587368256086.a n = A133317 n

end A133317

/-! ## A133317.P6413212523727161660

`record[A213550(n+1)*A213561(n+1)]`
-/

namespace A133317.P6413212523727161660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213550 (n + 1) * A213561 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P6413212523727161660

namespace A133317

/-- `record[A213550(n+1)*A213561(n+1)]` -/
def P6413212523727161660.Spec : Prop :=
  ∀ n, P6413212523727161660.a n = A133317 n

end A133317

/-! ## A133317.P11850826744242886329

`record[A213548(n+1)*A213564(n+1)]`
-/

namespace A133317.P11850826744242886329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213548 (n + 1) * A213564 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P11850826744242886329

namespace A133317

/-- `record[A213548(n+1)*A213564(n+1)]` -/
def P11850826744242886329.Spec : Prop :=
  ∀ n, P11850826744242886329.a n = A133317 n

end A133317

/-! ## A133317.P4622819750418902773

`record[A213550(n+1)*A213564(n+1)]`
-/

namespace A133317.P4622819750418902773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213550 (n + 1) * A213564 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133317.P4622819750418902773

namespace A133317

/-- `record[A213550(n+1)*A213564(n+1)]` -/
def P4622819750418902773.Spec : Prop :=
  ∀ n, P4622819750418902773.a n = A133317 n

end A133317

/-!
# A133321: Inserting any (identical) digit between adjacent digits of an odd semiprime k never yields a prime.

The programs for A133321, there is no canonical definition to state claims against.
-/

/-! ## A133321.P6252069781564714891

`5*p?[A091917(n)]`
-/

namespace A133321.P6252069781564714891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091917 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133321.P6252069781564714891

/-! ## A133321.P10386507116611276853

`5*p?[A098158(n)]`
-/

namespace A133321.P10386507116611276853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133321.P10386507116611276853

/-! ## A133321.P5904734358759460384

`5*p?[A103327(n)]`
-/

namespace A133321.P5904734358759460384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103327 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133321.P5904734358759460384

/-! ## A133321.P15717032842342213217

`record[5*A354836(n+3)]`
-/

namespace A133321.P15717032842342213217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A354836 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133321.P15717032842342213217

/-!
# A133322: Centered square numbers that are prime powers of the form (4n+1)^k.

The programs for A133322, there is no canonical definition to state claims against.
-/

/-! ## A133322.P8148586105484220401

`record[A330741((2*n-3)²+1)]`
-/

namespace A133322.P8148586105484220401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330741 (((2 * n : ℤ) - 3) ^ 2 + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133322.P8148586105484220401

/-! ## A133322.P16695003219622146764

`filter[(n+1)²+n², A001221(#)]`
-/

namespace A133322.P16695003219622146764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001221 (f1 j) = 1) n)

end

end A133322.P16695003219622146764

/-! ## A133322.P16219057367286333941

`filter[(n+1)²+n², A069513(#)]`
-/

namespace A133322.P16219057367286333941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j) = 1) n)

end

end A133322.P16219057367286333941

/-! ## A133322.P5552334055447944057

`record[A034699((2*(n+1)+1)²+1)]`
-/

namespace A133322.P5552334055447944057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 ((2 * (n + 1) + 1) ^ 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133322.P5552334055447944057

/-! ## A133322.P5020739385315809444

`filter[2*(n+1)*n+1, A211487(#)]`
-/

namespace A133322.P5020739385315809444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j) = 1) n)

end

end A133322.P5020739385315809444

/-!
# A133323: Hex (or centered hexagonal) numbers that are prime powers of the form (6n+1)^k.

The programs for A133323, there is no canonical definition to state claims against.
-/

/-! ## A133323.P9491685972686107322

`record[A008475(Δ[(n+1)^3])]`
-/

namespace A133323.P9491685972686107322
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133323.P9491685972686107322

/-! ## A133323.P16716825430455334954

`filter[(n²+n)*3+1, A069513(#)]`
-/

namespace A133323.P16716825430455334954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n) * 3 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j) = 1) n)

end

end A133323.P16716825430455334954

/-! ## A133323.P7275210288512177853

`filter[3*(n+1)*(n+2)+1, A137794(#)]`
-/

namespace A133323.P7275210288512177853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1) * (n + 2)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137794 (f1 j) = 1) n)

end

end A133323.P7275210288512177853

/-! ## A133323.P15301003938480885428

`filter[A003215(n), A001221(#)]`
-/

namespace A133323.P15301003938480885428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001221 (f1 j).toNat = 1) n)

end

end A133323.P15301003938480885428

/-! ## A133323.P17337813178912177142

`filter[A003215(n), A211487(#)]`
-/

namespace A133323.P17337813178912177142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A133323.P17337813178912177142

/-!
# A133325: Numbers such that 2*X^2-82 is a square.

The programs for A133325, the canonical program `A133325.P1989372698060138107` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133325 has offset 1).

The definition of A133325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133325.P1989372698060138107

`ogf((7+13x-13x^2-7x^3)/(1-6x^2+x^4))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133325

/-- `ogf((7+13x-13x^2-7x^3)/(1-6x^2+x^4))` -/
def P1989372698060138107.Spec : Prop :=
  ∀ n, P1989372698060138107.a n = A133325 (n + 1)

theorem P1989372698060138107.correct : P1989372698060138107.Spec := by
  intro n
  simp only [A133325, Nat.add_sub_cancel]

end A133325

/-! ## A133325.P15127350892995211202

`A077447(n+1)+A077443(n+1)`
-/

namespace A133325.P15127350892995211202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077447 (n + 1) + A077443 (n + 1)

end

end A133325.P15127350892995211202

namespace A133325

/-- `A077447(n+1)+A077443(n+1)` -/
def P15127350892995211202.Spec : Prop :=
  ∀ n, P15127350892995211202.a n = A133325 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15127350892995211202.correct : P15127350892995211202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133325] [A133325.P15127350892995211202.a, A133325.P1989372698060138107.a] [A077443, A077443.P9244369192480918975.a, A077447, A077447.P9636244619073163294.a, A124124, A124124.P2045263938805169186.a]

end A133325

/-! ## A133325.P1114293160496923773

`or(1, A215936(n)+A069306(n+2))`
-/

namespace A133325.P1114293160496923773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A215936 n + A069306 (n + 2))

end

end A133325.P1114293160496923773

namespace A133325

/-- `or(1, A215936(n)+A069306(n+2))` -/
def P1114293160496923773.Spec : Prop :=
  ∀ n, P1114293160496923773.a n = A133325 (n + 1)

end A133325

/-! ## A133325.P519203345053576603

`A077443(n+1)+2*A217975(n+1)`
-/

namespace A133325.P519203345053576603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077443 (n + 1) + 2 * A217975 (n + 1)

end

end A133325.P519203345053576603

namespace A133325

/-- `A077443(n+1)+2*A217975(n+1)` -/
def P519203345053576603.Spec : Prop :=
  ∀ n, P519203345053576603.a n = A133325 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P519203345053576603.correct : P519203345053576603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133325] [A133325.P519203345053576603.a, A133325.P1989372698060138107.a] [A077443, A077443.P9244369192480918975.a, A217975, A217975.P7747702962349785081.a, A124124, A124124.P2045263938805169186.a]

end A133325

/-! ## A133325.P8140253933383585813

`A077443(n+2)+2*A215936(n+1)`
-/

namespace A133325.P8140253933383585813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077443 (n + 2) + 2 * A215936 (n + 1)

end

end A133325.P8140253933383585813

namespace A133325

/-- `A077443(n+2)+2*A215936(n+1)` -/
def P8140253933383585813.Spec : Prop :=
  ∀ n, P8140253933383585813.a n = A133325 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8140253933383585813.correct : P8140253933383585813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133325] [A133325.P8140253933383585813.a, A133325.P1989372698060138107.a] [A077443, A077443.P9244369192480918975.a, A215936, A215936.P2239609118540211987.a, A124124, A124124.P2045263938805169186.a]

end A133325

/-! ## A133325.P14705730795427018855

`A069306(n+2)+A215936(n)+A000007(n)`
-/

namespace A133325.P14705730795427018855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069306 (n + 2) + (A215936 n + A000007 n)

end

end A133325.P14705730795427018855

namespace A133325

/-- `A069306(n+2)+A215936(n)+A000007(n)` -/
def P14705730795427018855.Spec : Prop :=
  ∀ n, P14705730795427018855.a n = A133325 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14705730795427018855.correct : P14705730795427018855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133325] [A133325.P14705730795427018855.a, A133325.P1989372698060138107.a] [A000007, A000007.P6599383543502402472.a, A069306, A069306.P14559750050030937555.a, A215936, A215936.P2239609118540211987.a]

end A133325

/-! ## A133325.P6747140531394058191

`A006452(n+1)+A156066(n+1)+A077447(n+1)`
-/

namespace A133325.P6747140531394058191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (n + 1) + (A156066 (n + 1) + A077447 (n + 1))

end

end A133325.P6747140531394058191

namespace A133325

/-- `A006452(n+1)+A156066(n+1)+A077447(n+1)` -/
def P6747140531394058191.Spec : Prop :=
  ∀ n, P6747140531394058191.a n = A133325 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6747140531394058191.correct : P6747140531394058191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133325, Nat.add_sub_cancel, A133325.P6747140531394058191.a, A133325.P1989372698060138107.a, A006452, A006452.P10442096349668342578.a, A077447, A077447.P9636244619073163294.a, A156066, A156066.P5977373955940047997.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [7, 13, -13, -7] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133325

/-! ## A133325.P8785186897228931926

`A077447(n+1)+A077447(n+2)-A077446(n+2)`
-/

namespace A133325.P8785186897228931926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077447 (n + 1) + (A077447 (n + 2) - A077446 (n + 2))

end

end A133325.P8785186897228931926

namespace A133325

/-- `A077447(n+1)+A077447(n+2)-A077446(n+2)` -/
def P8785186897228931926.Spec : Prop :=
  ∀ n, P8785186897228931926.a n = A133325 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8785186897228931926.correct : P8785186897228931926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133325, Nat.add_sub_cancel, A133325.P8785186897228931926.a, A133325.P1989372698060138107.a, A077446, A077446.P13420193364077376453.a, A077447, A077447.P9636244619073163294.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [7, 13, -13, -7] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 1 - 1 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133325

/-! ## A133325.P11516782433606310393

`A000302(n)%2+A215936(n)+A069306(n+2)`
-/

namespace A133325.P11516782433606310393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000302 n) 2 + (A215936 n + A069306 (n + 2))

end

end A133325.P11516782433606310393

namespace A133325

/-- `A000302(n)%2+A215936(n)+A069306(n+2)` -/
def P11516782433606310393.Spec : Prop :=
  ∀ n, P11516782433606310393.a n = A133325 (n + 1)

end A133325

/-!
# A133326: Numbers n such that 2*n^2 + 41 is a square.

The programs for A133326, the canonical program `A133326.P17472539028478728904` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133326 has offset 1).

The definition of A133326 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133326.P17472539028478728904

`ogf((2+8x+8x^2+2x^3)/(1-6x^2+x^4))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133326

/-- `ogf((2+8x+8x^2+2x^3)/(1-6x^2+x^4))` -/
def P17472539028478728904.Spec : Prop :=
  ∀ n, P17472539028478728904.a n = A133326 (n + 1)

theorem P17472539028478728904.correct : P17472539028478728904.Spec := by
  intro n
  simp only [A133326, Nat.add_sub_cancel]

end A133326

/-! ## A133326.P14584573323275426035

`2*A276599(n+1)`
-/

namespace A133326.P14584573323275426035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276599 (n + 1)

end

end A133326.P14584573323275426035

namespace A133326

/-- `2*A276599(n+1)` -/
def P14584573323275426035.Spec : Prop :=
  ∀ n, P14584573323275426035.a n = A133326 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14584573323275426035.correct : P14584573323275426035.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133326, Nat.add_sub_cancel, A133326.P14584573323275426035.a, A133326.P17472539028478728904.a, A276599, A276599.P10298511495582318171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 8, 8, 2] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133326

/-! ## A133326.P13379363477055734331

`A077446(1+n)+A077442(n)`
-/

namespace A133326.P13379363477055734331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077446 (1 + n) + A077442 n

end

end A133326.P13379363477055734331

namespace A133326

/-- `A077446(1+n)+A077442(n)` -/
def P13379363477055734331.Spec : Prop :=
  ∀ n, P13379363477055734331.a n = A133326 (n + 1)

end A133326

/-! ## A133326.P2060478793102249633

`A276601(n+1)+A077241(n)`
-/

namespace A133326.P2060478793102249633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276601 (n + 1) + A077241 n

end

end A133326.P2060478793102249633

namespace A133326

/-- `A276601(n+1)+A077241(n)` -/
def P2060478793102249633.Spec : Prop :=
  ∀ n, P2060478793102249633.a n = A133326 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2060478793102249633.correct : P2060478793102249633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133326, Nat.add_sub_cancel, A133326.P2060478793102249633.a, A133326.P17472539028478728904.a, A077241, A077241.P9167837334375106320.a, A276601, A276601.P10375617308700922939.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 8, 8, 2] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133326

/-! ## A133326.P7774078939024711592

`2*(A006451(n)+A216134(n)+1)`
-/

namespace A133326.P7774078939024711592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A006451 n + (A216134 n + 1))

end

end A133326.P7774078939024711592

namespace A133326

/-- `2*(A006451(n)+A216134(n)+1)` -/
def P7774078939024711592.Spec : Prop :=
  ∀ n, P7774078939024711592.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7774078939024711592.correct : P7774078939024711592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P7774078939024711592.a, A133326.P17472539028478728904.a] [A006451, A006451.P9202226410721621247.a, A216134, A216134.P4956538792221097694.a]

end A133326

/-! ## A133326.P3051957540154081035

`A144797(n+1)+A005319(round(n/2))`
-/

namespace A133326.P3051957540154081035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144797 (n + 1) + A005319 (SequenceMachineLib.roundAway ((n : ℚ) / 2)).toNat

end

end A133326.P3051957540154081035

namespace A133326

/-- `A144797(n+1)+A005319(round(n/2))` -/
def P3051957540154081035.Spec : Prop :=
  ∀ n, P3051957540154081035.a n = A133326 (n + 1)

end A133326

/-! ## A133326.P18057023157176973275

`A082981(2*n+1)+A077446(n+1)`
-/

namespace A133326.P18057023157176973275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082981 (2 * n + 1) + A077446 (n + 1)

end

end A133326.P18057023157176973275

namespace A133326

/-- `A082981(2*n+1)+A077446(n+1)` -/
def P18057023157176973275.Spec : Prop :=
  ∀ n, P18057023157176973275.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18057023157176973275.correct : P18057023157176973275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P18057023157176973275.a, A133326.P17472539028478728904.a] [A077446, A077446.P13420193364077376453.a, A082981, A082981.P10374681041219865112.a]

end A133326

/-! ## A133326.P6104169386247217733

`∑[2*A217975(n+1)]-A217975(n+1)`
-/

namespace A133326.P6104169386247217733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A217975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A217975 (n + 1)

end

end A133326.P6104169386247217733

namespace A133326

/-- `∑[2*A217975(n+1)]-A217975(n+1)` -/
def P6104169386247217733.Spec : Prop :=
  ∀ n, P6104169386247217733.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6104169386247217733.correct : P6104169386247217733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P6104169386247217733.f1, A133326.P6104169386247217733.a, A133326.P17472539028478728904.a] [A217975, A217975.P7747702962349785081.a]

end A133326

/-! ## A133326.P12242139172702747262

`∑[A077447(n+1)]-A077447(n+1)/2`
-/

namespace A133326.P12242139172702747262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077447 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) - (A077447 (n + 1) : ℚ) / 2

end

end A133326.P12242139172702747262

namespace A133326

/-- `∑[A077447(n+1)]-A077447(n+1)/2` -/
def P12242139172702747262.Spec : Prop :=
  ∀ n, P12242139172702747262.a n = (A133326 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12242139172702747262.correct : P12242139172702747262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P12242139172702747262.f1, A133326.P12242139172702747262.a, A133326.P17472539028478728904.a] [A077447, A077447.P9636244619073163294.a]

end A133326

/-! ## A133326.P4966339179394364539

`2*(A077446(n+1)-A001109(A110654(n)))`
-/

namespace A133326.P4966339179394364539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A077446 (n + 1) - A001109 (A110654 n).toNat)

end

end A133326.P4966339179394364539

namespace A133326

/-- `2*(A077446(n+1)-A001109(A110654(n)))` -/
def P4966339179394364539.Spec : Prop :=
  ∀ n, P4966339179394364539.a n = A133326 (n + 1)

end A133326

/-! ## A133326.P11635514585078409324

`2*(A001333(n)+A048654(n)-A006452(n))`
-/

namespace A133326.P11635514585078409324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001333 n + (A048654 n - A006452 n))

end

end A133326.P11635514585078409324

namespace A133326

/-- `2*(A001333(n)+A048654(n)-A006452(n))` -/
def P11635514585078409324.Spec : Prop :=
  ∀ n, P11635514585078409324.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11635514585078409324.correct : P11635514585078409324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P11635514585078409324.a, A133326.P17472539028478728904.a] [A001333, A001333.P7655660048620087713.a, A006452, A006452.P10442096349668342578.a, A048654, A048654.P7288807868170625605.a]

end A133326

/-! ## A133326.P5380588832645633612

`A077442(n+1)+A077442(n)-A217975(n+1)`
-/

namespace A133326.P5380588832645633612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 (n + 1) + (A077442 n - A217975 (n + 1))

end

end A133326.P5380588832645633612

namespace A133326

/-- `A077442(n+1)+A077442(n)-A217975(n+1)` -/
def P5380588832645633612.Spec : Prop :=
  ∀ n, P5380588832645633612.a n = A133326 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5380588832645633612.correct : P5380588832645633612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133326, Nat.add_sub_cancel, A133326.P5380588832645633612.a, A133326.P17472539028478728904.a, A077442, A077442.P5365725196135431376.a, A217975, A217975.P7747702962349785081.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 8, 8, 2] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133326

/-! ## A133326.P8075288698941629905

`A077446(n+2)-(A217975(n+1)+A123335(n))`
-/

namespace A133326.P8075288698941629905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077446 (n + 2) - (A217975 (n + 1) + A123335 n)

end

end A133326.P8075288698941629905

namespace A133326

/-- `A077446(n+2)-(A217975(n+1)+A123335(n))` -/
def P8075288698941629905.Spec : Prop :=
  ∀ n, P8075288698941629905.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8075288698941629905.correct : P8075288698941629905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P8075288698941629905.a, A133326.P17472539028478728904.a] [A077446, A077446.P13420193364077376453.a, A123335, A123335.P5525109471307577526.a, A217975, A217975.P7747702962349785081.a]

end A133326

/-! ## A133326.P12308070666773167797

`A077446(n+1)+A077446(n+2)-A217975(n+2)`
-/

namespace A133326.P12308070666773167797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077446 (n + 1) + (A077446 (n + 2) - A217975 (n + 2))

end

end A133326.P12308070666773167797

namespace A133326

/-- `A077446(n+1)+A077446(n+2)-A217975(n+2)` -/
def P12308070666773167797.Spec : Prop :=
  ∀ n, P12308070666773167797.a n = A133326 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12308070666773167797.correct : P12308070666773167797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133326, Nat.add_sub_cancel, A133326.P12308070666773167797.a, A133326.P17472539028478728904.a, A077446, A077446.P13420193364077376453.a, A217975, A217975.P7747702962349785081.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 8, 8, 2] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A133326

/-! ## A133326.P1445393890787487762

`2*(A000129(n+1)+A001333(n+1)-A006452(n))`
-/

namespace A133326.P1445393890787487762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000129 (n + 1) + (A001333 (n + 1) - A006452 n))

end

end A133326.P1445393890787487762

namespace A133326

/-- `2*(A000129(n+1)+A001333(n+1)-A006452(n))` -/
def P1445393890787487762.Spec : Prop :=
  ∀ n, P1445393890787487762.a n = A133326 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1445393890787487762.correct : P1445393890787487762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133326] [A133326.P1445393890787487762.a, A133326.P17472539028478728904.a] [A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a, A006452, A006452.P10442096349668342578.a]

end A133326

/-!
# A133327: Indices of the 7-gonal numbers that are the sum of 2 consecutive 7-gonal numbers.

The programs for A133327, there is no canonical definition to state claims against.
-/

/-! ## A133327.P6845928965085404638

`floor((A133328(n+1)+1)*sqrt(2))`
-/

namespace A133327.P6845928965085404638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A133328 (n + 1) + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

end

end A133327.P6845928965085404638

/-!
# A133328: Values of n such that the sum of the 7-gonal number (5*n^2 - 3*n)/2 and the following 7-gonal number is a 7-gonal number.

The programs for A133328, there is no canonical definition to state claims against.
-/

/-! ## A133328.P15586077131150622138

`floor(A133327(n+1)/sqrt(2))`
-/

namespace A133328.P15586077131150622138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A133327 (n + 1) : ℝ) / Real.sqrt (2 : ℝ)⌋

end

end A133328.P15586077131150622138

/-! ## A133328.P11302602076031098372

`ceil(A133327(n+1)/sqrt(2)-A000203(2^n)%2)`
-/

namespace A133328.P11302602076031098372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A133327 (n + 1) : ℝ) / Real.sqrt (2 : ℝ) - (Int.tmod (A000203 (2 ^ n)) 2 : ℝ)⌉

end

end A133328.P11302602076031098372

/-!
# A133330: Sums of exactly three positive octahedral numbers A005900.

The programs for A133330, there is no canonical definition to state claims against.
-/

/-! ## A133330.P1682369282128967195

`A012265(3*A003072(n+1))`
-/

namespace A133330.P1682369282128967195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (3 * A003072 (n + 1)).toNat

end

end A133330.P1682369282128967195

/-! ## A133330.P16213986950915509561

`eq[1, A364235(A304497(n+4))]`
-/

namespace A133330.P16213986950915509561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364235 (A304497 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A133330.P16213986950915509561

/-! ## A133330.P3517028730728952451

`A001481(2*n+3)+A000120(A002941(n+1))`
-/

namespace A133330.P3517028730728952451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (2 * n + 3) + A000120 (A002941 (n + 1)).toNat

end

end A133330.P3517028730728952451

/-! ## A133330.P13637104241698604542

`A185661(2*n+3)-A030308(A061447(2*n+5))`
-/

namespace A133330.P13637104241698604542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185661 (2 * n + 3) - A030308 (A061447 (2 * n + 5)).toNat

end

end A133330.P13637104241698604542

/-!
# A133331: a(2n+1) = 3a(2n)-3a(2n-1)+2a(2n-2), a(2n+2) = 3a(2n+1)-3a(2n), a(0) = 0, a(1) = 1, a(2) = 3.

The programs for A133331, the canonical program `A133331.P9584668263012577988` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133331 has offset 0).

The definition of A133331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 831 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133331.P11499535535056211725

`ogf((x+3x^2+3x^3)/(1-3x^2+3x^4))`
-/

namespace A133331.P11499535535056211725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 3] [1, 0, -3, 0, 3] n

end

end A133331.P11499535535056211725

namespace A133331

/-- `ogf((x+3x^2+3x^3)/(1-3x^2+3x^4))` -/
def P11499535535056211725.Spec : Prop :=
  ∀ n, P11499535535056211725.a n = A133331 n

/-- Found by the tactic `generating_function`. -/
theorem P11499535535056211725.correct : P11499535535056211725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133331, Nat.add_sub_cancel, A133331.P11499535535056211725.a, A133331.P9584668263012577988.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133331

/-! ## A133331.P9584668263012577988

`3*(a(n-2)-a(n-4))` with `a(0)=0, a(1)=1, a(2)=3, a(3)=6`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133331

/-- `3*(a(n-2)-a(n-4))` -/
def P9584668263012577988.Spec : Prop :=
  ∀ n, P9584668263012577988.a n = A133331 n

theorem P9584668263012577988.correct : P9584668263012577988.Spec := by
  intro n
  simp only [A133331]

end A133331

/-! ## A133331.P16011336804629163483

`A131665(n+2)-A131292(n+2)`
-/

namespace A133331.P16011336804629163483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131665 (n + 2) - A131292 (n + 2)

end

end A133331.P16011336804629163483

namespace A133331

/-- `A131665(n+2)-A131292(n+2)` -/
def P16011336804629163483.Spec : Prop :=
  ∀ n, P16011336804629163483.a n = A133331 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16011336804629163483.correct : P16011336804629163483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133331] [A133331.P16011336804629163483.a, A133331.P9584668263012577988.a] [A131292, A131292.P10473107493129876537.a, A131665, A131665.P8280146326283789232.a]

end A133331

/-! ## A133331.P15224999272020465493

`A131292(n)*A131294(A049422(n+1))`
-/

namespace A133331.P15224999272020465493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131292 n * A131294 (A049422 (n + 1)).toNat

end

end A133331.P15224999272020465493

namespace A133331

/-- `A131292(n)*A131294(A049422(n+1))` -/
def P15224999272020465493.Spec : Prop :=
  ∀ n, P15224999272020465493.a n = A133331 n

end A133331

/-!
# A133334: Signature sequence of e^(1/e) - the solution (the y value) to Steiner's problem: find the max value attained by y=x^(1/x).

The programs for A133334, there is no canonical definition to state claims against.
-/

/-! ## A133334.P2946669626811131449

`A022336(n+1)%(10^n-n²)+1`
-/

namespace A133334.P2946669626811131449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022336 (n + 1)) ((10 ^ n : ℤ) - (n ^ 2 : ℤ)) + 1

end

end A133334.P2946669626811131449

/-! ## A133334.P7748030840985416520

`A022336(1+n)+A010052(n²)`
-/

namespace A133334.P7748030840985416520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (1 + n) + A010052 (n ^ 2)

end

end A133334.P7748030840985416520

/-! ## A133334.P14250112979867728940

`A022336(1+n)+A014709(n²)`
-/

namespace A133334.P14250112979867728940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (1 + n) + A014709 (n ^ 2)

end

end A133334.P14250112979867728940

/-! ## A133334.P3336345086942912969

`A266974(n²)+A022336(n+1)`
-/

namespace A133334.P3336345086942912969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266974 (n ^ 2) + A022336 (n + 1)

end

end A133334.P3336345086942912969

/-! ## A133334.P2413327322917125923

`A267687(n²)+A022336(n+1)`
-/

namespace A133334.P2413327322917125923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267687 (n ^ 2) + A022336 (n + 1)

end

end A133334.P2413327322917125923

/-! ## A133334.P5119692714620495895

`A052409(2^val(A033849(n+1), 3))`
-/

namespace A133334.P5119692714620495895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (2 ^ SequenceMachineLib.valuation (A033849 (n + 1)).toNat 3)

end

end A133334.P5119692714620495895

/-! ## A133334.P359161517214576710

`A022336(n+1)+A001511(A002061(n))`
-/

namespace A133334.P359161517214576710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (n + 1) + A001511 (A002061 n).toNat

end

end A133334.P359161517214576710

/-! ## A133334.P14839982020622416776

`A093178(A051890(n))+A022336(n+1)`
-/

namespace A133334.P14839982020622416776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A051890 n).toNat + A022336 (n + 1)

end

end A133334.P14839982020622416776

/-! ## A133334.P3135621031389360303

`A056594(A104768(n))+A022336(n+1)`
-/

namespace A133334.P3135621031389360303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A104768 n).toNat + A022336 (n + 1)

end

end A133334.P3135621031389360303

/-! ## A133334.P17468837985102055118

`A022336(n+1)+A000108(A180160(n)^n)`
-/

namespace A133334.P17468837985102055118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (n + 1) + A000108 (A180160 n ^ n).toNat

end

end A133334.P17468837985102055118

/-! ## A133334.P9646109656149270465

`A022336(n+1)+A007318(A180160(n)^n)`
-/

namespace A133334.P9646109656149270465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (n + 1) + A007318 (A180160 n ^ n).toNat

end

end A133334.P9646109656149270465

/-! ## A133334.P7707270611379713937

`A022336(n+1)+A001222(A178623(n+1))!`
-/

namespace A133334.P7707270611379713937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (n + 1) + (Nat.factorial (A001222 (A178623 (n + 1)).toNat).toNat : ℤ)

end

end A133334.P7707270611379713937

/-! ## A133334.P6140970064941371072

`A022336(n+1)+A010166(A001844(n))`
-/

namespace A133334.P6140970064941371072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022336 (n + 1) + A010166 (A001844 n).toNat

end

end A133334.P6140970064941371072

/-!
# A133335: a(3*n) = 3*a(3*n-1)-3*a(3*n-2)+2*a(3*n-3), a(3*n+1) = 3*a(3*n)-3*a(3*n-1)+2*a(3*n-2), a(3*n+2) = 3*a(3*n+1)-3*a(3*n) with a(0)=1, a(1)=2, a(2)=3.

The programs for A133335, the canonical program `A133335.P13063608040964200628` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133335 has offset 0).

The definition of A133335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133335.P13063608040964200628

`5*a(n-3)` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133335

/-- `5*a(n-3)` -/
def P13063608040964200628.Spec : Prop :=
  ∀ n, (P13063608040964200628.a n : ℤ) = A133335 n

theorem P13063608040964200628.correct : P13063608040964200628.Spec := by
  intro n
  simp only [A133335]

end A133335

/-! ## A133335.P14143602026212749878

`ogf((1+2x+3x^2)/(1-5x^3))`
-/

namespace A133335.P14143602026212749878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3] [1, 0, 0, -5] n

end

end A133335.P14143602026212749878

namespace A133335

/-- `ogf((1+2x+3x^2)/(1-5x^3))` -/
def P14143602026212749878.Spec : Prop :=
  ∀ n, P14143602026212749878.a n = A133335 n

/-- Found by the tactic `generating_function`. -/
theorem P14143602026212749878.correct : P14143602026212749878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133335, Nat.add_sub_cancel, A133335.P14143602026212749878.a, A133335.P13063608040964200628.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133335

/-! ## A133335.P5702308499029355710

`record[5*T(n-1,k-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A133335.P5702308499029355710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3] fun n f1 =>
  5 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133335.P5702308499029355710

namespace A133335

/-- `record[5*T(n-1,k-1)]` -/
def P5702308499029355710.Spec : Prop :=
  ∀ n, (P5702308499029355710.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P3930828770807393247

`record[5*T(n-1,k)]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=2, a(5)=3`
-/

namespace A133335.P3930828770807393247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 1, 2, 3] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133335.P3930828770807393247

namespace A133335

/-- `record[5*T(n-1,k)]` -/
def P3930828770807393247.Spec : Prop :=
  ∀ n, (P3930828770807393247.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P13419772470155093633

`a(n-3)/(1-4/5)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A133335.P13419772470155093633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 3) / (1 - (4 : ℚ) / 5)

end

end A133335.P13419772470155093633

namespace A133335

/-- `a(n-3)/(1-4/5)` -/
def P13419772470155093633.Spec : Prop :=
  ∀ n, P13419772470155093633.a n = (A133335 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13419772470155093633.correct : P13419772470155093633.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133335] [A133335.P13419772470155093633.a, A133335.P13063608040964200628.a] []

end A133335

/-! ## A133335.P11007826205764962713

`a(n-1)+a(n-gcd(2, n%3))` with `a(0)=1`
-/

namespace A133335.P11007826205764962713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - Nat.gcd 2 (n % 3))

end

end A133335.P11007826205764962713

namespace A133335

/-- `a(n-1)+a(n-gcd(2, n%3))` -/
def P11007826205764962713.Spec : Prop :=
  ∀ n, (P11007826205764962713.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P18269650887827553353

`a(n-1)+a(floor(n-sqrt(and(3, a(n-1)))))` with `a(0)=1`
-/

namespace A133335.P18269650887827553353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a ⌊(n : ℝ) - Real.sqrt (Nat.land 3 (a (n - 1)) : ℝ)⌋.toNat

end

end A133335.P18269650887827553353

namespace A133335

/-- `a(n-1)+a(floor(n-sqrt(and(3, a(n-1)))))` -/
def P18269650887827553353.Spec : Prop :=
  ∀ n, (P18269650887827553353.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P599874224568553534

`A140730(A004773(n))`
-/

namespace A133335.P599874224568553534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140730 (A004773 n).toNat

end

end A133335.P599874224568553534

namespace A133335

/-- `A140730(A004773(n))` -/
def P599874224568553534.Spec : Prop :=
  ∀ n, P599874224568553534.a n = A133335 n

end A133335

/-! ## A133335.P10644510395890063529

`A132158(n)+A010892(n)`
-/

namespace A133335.P10644510395890063529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132158 n + A010892 n

end

end A133335.P10644510395890063529

namespace A133335

/-- `A132158(n)+A010892(n)` -/
def P10644510395890063529.Spec : Prop :=
  ∀ n, P10644510395890063529.a n = A133335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10644510395890063529.correct : P10644510395890063529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133335] [A133335.P10644510395890063529.a, A133335.P13063608040964200628.a] [A010892, A010892.P4802983290749115514.a, A132158, A132158.P4632085842153468795.a]

end A133335

/-! ## A133335.P5942468742093803462

`∪[A026383(n), A056487(n)]`
-/

namespace A133335.P5942468742093803462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026383 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A133335.P5942468742093803462

namespace A133335

/-- `∪[A026383(n), A056487(n)]` -/
def P5942468742093803462.Spec : Prop :=
  ∀ n, (P5942468742093803462.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P12315008430998788112

`∪[A163114(n+1), A026383(n)]`
-/

namespace A133335.P12315008430998788112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026383 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A133335.P12315008430998788112

namespace A133335

/-- `∪[A163114(n+1), A026383(n)]` -/
def P12315008430998788112.Spec : Prop :=
  ∀ n, (P12315008430998788112.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P6451848674961212579

`∪[A162963(n+1), A056487(n)]`
-/

namespace A133335.P6451848674961212579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A133335.P6451848674961212579

namespace A133335

/-- `∪[A162963(n+1), A056487(n)]` -/
def P6451848674961212579.Spec : Prop :=
  ∀ n, (P6451848674961212579.a n : ℤ) = A133335 n

end A133335

/-! ## A133335.P12647389670190346909

`Δ[A005517(n+3)/2]`
-/

namespace A133335.P12647389670190346909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005517 (n + 3) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133335.P12647389670190346909

namespace A133335

/-- `Δ[A005517(n+3)/2]` -/
def P12647389670190346909.Spec : Prop :=
  ∀ n, P12647389670190346909.a n = (A133335 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12647389670190346909.correct : P12647389670190346909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133335] [A133335.P12647389670190346909.f1, A133335.P12647389670190346909.a, A133335.P13063608040964200628.a] [A005517, A005517.P16237575263181106525.a]

end A133335

/-! ## A133335.P17577965648341063150

`A138278(n+3)/8`
-/

namespace A133335.P17577965648341063150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138278 (n + 3) : ℚ) / 8

end

end A133335.P17577965648341063150

namespace A133335

/-- `A138278(n+3)/8` -/
def P17577965648341063150.Spec : Prop :=
  ∀ n, P17577965648341063150.a n = (A133335 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17577965648341063150.correct : P17577965648341063150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133335] [A133335.P17577965648341063150.a, A133335.P13063608040964200628.a] [A138278, A138278.P13145717482943158225.a]

end A133335

/-!
# A133336: Triangle T(n,k), 0 <= k <= n, read by rows, given by [1,1,1,1,1,1,1,...] DELTA [0,1,0,1,0,1,0,1,0,...] where DELTA is the operator defined in A084938.

The programs for A133336, the canonical program `A133336.P10300946866893438711` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133336 has offset 0).

The definition of A133336 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9486 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133336.P10300946866893438711

`A060693(n)-a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133336

/-- `A060693(n)-a(n-1)` -/
def P10300946866893438711.Spec : Prop :=
  ∀ n, P10300946866893438711.a n = A133336 n

theorem P10300946866893438711.correct : P10300946866893438711.Spec := by
  intro n
  simp only [A133336]

end A133336

/-! ## A133336.P10885248197045503044

`A086810(row(n)-2*col(n)+n)`
-/

namespace A133336.P10885248197045503044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A133336.P10885248197045503044

namespace A133336

/-- `A086810(row(n)-2*col(n)+n)` -/
def P10885248197045503044.Spec : Prop :=
  ∀ n, P10885248197045503044.a n = A133336 n

end A133336

/-!
# A133337: a(3n) = 0, a(3n+1) = a(3n+2) = 5^n.

The programs for A133337, the canonical program `A133337.P8141886643365014629` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133337 has offset 0).

The definition of A133337 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133337.P8141886643365014629

`ogf((x+x^2)/(1-5x^3))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133337

/-- `ogf((x+x^2)/(1-5x^3))` -/
def P8141886643365014629.Spec : Prop :=
  ∀ n, P8141886643365014629.a n = A133337 n

theorem P8141886643365014629.correct : P8141886643365014629.Spec := by
  intro n
  simp only [A133337]

end A133337

/-! ## A133337.P7207515644227328061

`5*a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A133337.P7207515644227328061
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  5 * a (n - 3)

end

end A133337.P7207515644227328061

namespace A133337

/-- `5*a(n-3)` -/
def P7207515644227328061.Spec : Prop :=
  ∀ n, (P7207515644227328061.a n : ℤ) = A133337 n

/-- Found by the tactic `generating_function`. -/
theorem P7207515644227328061.correct : P7207515644227328061.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133337, Nat.add_sub_cancel, A133337.P7207515644227328061.a, A133337.P8141886643365014629.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133337

/-! ## A133337.P10719022208870844054

`a(n-3)/(1-4/5)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A133337.P10719022208870844054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) / (1 - (4 : ℚ) / 5)

end

end A133337.P10719022208870844054

namespace A133337

/-- `a(n-3)/(1-4/5)` -/
def P10719022208870844054.Spec : Prop :=
  ∀ n, P10719022208870844054.a n = (A133337 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10719022208870844054.correct : P10719022208870844054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133337, Nat.add_sub_cancel, A133337.P10719022208870844054.a, A133337.P8141886643365014629.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133337

/-! ## A133337.P6807832138555137633

`a(n-3)+lcm(4, a(n-3))` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A133337.P6807832138555137633
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) + Nat.lcm 4 (a (n - 3))

end

end A133337.P6807832138555137633

namespace A133337

/-- `a(n-3)+lcm(4, a(n-3))` -/
def P6807832138555137633.Spec : Prop :=
  ∀ n, (P6807832138555137633.a n : ℤ) = A133337 n

end A133337

/-! ## A133337.P17403800065388887030

`A100095(A102899(n))`
-/

namespace A133337.P17403800065388887030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100095 (A102899 n).toNat

end

end A133337.P17403800065388887030

namespace A133337

/-- `A100095(A102899(n))` -/
def P17403800065388887030.Spec : Prop :=
  ∀ n, P17403800065388887030.a n = A133337 n

end A133337

/-! ## A133337.P11827085526239261139

`A133335(n)+A133335(n)-A133335(n+1)`
-/

namespace A133337.P11827085526239261139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133335 n + (A133335 n - A133335 (n + 1))

end

end A133337.P11827085526239261139

namespace A133337

/-- `A133335(n)+A133335(n)-A133335(n+1)` -/
def P11827085526239261139.Spec : Prop :=
  ∀ n, P11827085526239261139.a n = A133337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11827085526239261139.correct : P11827085526239261139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133337] [A133337.P11827085526239261139.a, A133337.P8141886643365014629.a] [A133335, A133335.P13063608040964200628.a]

end A133337

/-! ## A133337.P11994429813777970211

`A074872(n+1)%A245478(n+1)`
-/

namespace A133337.P11994429813777970211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074872 (n + 1)) (A245478 (n + 1))

end

end A133337.P11994429813777970211

namespace A133337

/-- `A074872(n+1)%A245478(n+1)` -/
def P11994429813777970211.Spec : Prop :=
  ∀ n, P11994429813777970211.a n = A133337 n

end A133337

/-! ## A133337.P5791091412484003005

`A056451(n)%A245478(n+1)`
-/

namespace A133337.P5791091412484003005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056451 n) (A245478 (n + 1))

end

end A133337.P5791091412484003005

namespace A133337

/-- `A056451(n)%A245478(n+1)` -/
def P5791091412484003005.Spec : Prop :=
  ∀ n, P5791091412484003005.a n = A133337 n

end A133337

/-! ## A133337.P4216142282046257851

`A170834(n+2)%A133335(n)`
-/

namespace A133337.P4216142282046257851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A170834 (n + 2)) (A133335 n)

end

end A133337.P4216142282046257851

namespace A133337

/-- `A170834(n+2)%A133335(n)` -/
def P4216142282046257851.Spec : Prop :=
  ∀ n, P4216142282046257851.a n = A133337 n

end A133337

/-! ## A133337.P14103615999289838644

`A123748(n)%A245478(n+1)`
-/

namespace A133337.P14103615999289838644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123748 n) (A245478 (n + 1))

end

end A133337.P14103615999289838644

namespace A133337

/-- `A123748(n)%A245478(n+1)` -/
def P14103615999289838644.Spec : Prop :=
  ∀ n, P14103615999289838644.a n = A133337 n

end A133337

/-! ## A133337.P4391695904103954034

`A124398(n)%A245478(n+1)`
-/

namespace A133337.P4391695904103954034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124398 n) (A245478 (n + 1))

end

end A133337.P4391695904103954034

namespace A133337

/-- `A124398(n)%A245478(n+1)` -/
def P4391695904103954034.Spec : Prop :=
  ∀ n, P4391695904103954034.a n = A133337 n

end A133337

/-!
# A133338: Number of combinatorial types of simplicial neighborly 4-polytopes with n vertices.

The programs for A133338, there is no canonical definition to state claims against.
-/

/-! ## A133338.P10550388200438459518

`A226662(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A133338.P10550388200438459518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 3] fun n a =>
  A226662 (a (n - 1)).toNat

end

end A133338.P10550388200438459518

/-! ## A133338.P9945936397553782994

`A354748(a(n-1)+1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A133338.P9945936397553782994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 3] fun n a =>
  A354748 (a (n - 1) + 1).toNat

end

end A133338.P9945936397553782994

/-!
# A133341: A007318 * A134312.

The programs for A133341, the canonical program `A133341.P495050647053459279` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133341 has offset 0).

The definition of A133341 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133341.P3392698297898733539

`A082137(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A133341.P3392698297898733539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A082137 n + SequenceMachineLib.triUp a n

end

end A133341.P3392698297898733539

namespace A133341

/-- `A082137(n)+T(n-1,k)` -/
def P3392698297898733539.Spec : Prop :=
  ∀ n, P3392698297898733539.a n = A133341 n

end A133341

/-! ## A133341.P6326220280987353072

`A193862(n)/(2-char[∑[n]])`
-/

namespace A133341.P6326220280987353072
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193862 n : ℚ) / (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℚ)

end

end A133341.P6326220280987353072

namespace A133341

/-- `A193862(n)/(2-char[∑[n]])` -/
def P6326220280987353072.Spec : Prop :=
  ∀ n, P6326220280987353072.a n = (A133341 n : ℚ)

end A133341

/-! ## A133341.P495050647053459279

`A135278(n)*A232089(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A133341

/-- `A135278(n)*A232089(n)` -/
def P495050647053459279.Spec : Prop :=
  ∀ n, P495050647053459279.a n = A133341 n

theorem P495050647053459279.correct : P495050647053459279.Spec := by
  intro n
  simp only [A133341]

end A133341

/-! ## A133341.P114755538703772562

`A011782(col(n))*A135278(n)`
-/

namespace A133341.P114755538703772562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (SequenceMachineLib.triCol n) * A135278 n

end

end A133341.P114755538703772562

namespace A133341

/-- `A011782(col(n))*A135278(n)` -/
def P114755538703772562.Spec : Prop :=
  ∀ n, P114755538703772562.a n = A133341 n

/-- Found by the tactic `unfold_references`. -/
theorem P114755538703772562.correct : P114755538703772562.Spec := by
  intro n
  simp only [A133341, Nat.add_sub_cancel, A133341.P114755538703772562.a, A133341.P495050647053459279.a, A011782, A011782.P7461078519819856082.a, A135278, A135278.P15294612270063548765.a, A232089, A232089.P13658100046472038826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133341

/-! ## A133341.P12582901130107061769

`A074909(n+1)*A232089(n)`
-/

namespace A133341.P12582901130107061769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (n + 1) * A232089 n

end

end A133341.P12582901130107061769

namespace A133341

/-- `A074909(n+1)*A232089(n)` -/
def P12582901130107061769.Spec : Prop :=
  ∀ n, P12582901130107061769.a n = A133341 n

end A133341

/-! ## A133341.P8402896727975241742

`A007318(comp[∑[n]])*A232089(n)`
-/

namespace A133341.P8402896727975241742
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A232089 n

end

end A133341.P8402896727975241742

namespace A133341

/-- `A007318(comp[∑[n]])*A232089(n)` -/
def P8402896727975241742.Spec : Prop :=
  ∀ n, P8402896727975241742.a n = A133341 n

end A133341

/-! ## A133341.P3115770771361335714

`Δ[A048645(n+1)]*A135278(n)`
-/

namespace A133341.P3115770771361335714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048645 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A135278 n

end

end A133341.P3115770771361335714

namespace A133341

/-- `Δ[A048645(n+1)]*A135278(n)` -/
def P3115770771361335714.Spec : Prop :=
  ∀ n, P3115770771361335714.a n = A133341 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3115770771361335714.correct : P3115770771361335714.Spec := by
  sequence_tactic Tactics.window7_closers_references [A133341] [A133341.P3115770771361335714.f1, A133341.P3115770771361335714.a, A133341.P495050647053459279.a] [A048645, A048645.P13153933333519944865.f1, A048645.P13153933333519944865.a, A135278, A135278.P15294612270063548765.a, A232089, A232089.P13658100046472038826.a, A011782, A011782.P7461078519819856082.a]

end A133341

/-! ## A133341.P14495508406750455911

`A000010(2^(n-C(∑[char[∑[n]]], 2)))*A135278(n)`
-/

namespace A133341.P14495508406750455911
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ))).toNat * A135278 n

end

end A133341.P14495508406750455911

namespace A133341

/-- `A000010(2^(n-C(∑[char[∑[n]]], 2)))*A135278(n)` -/
def P14495508406750455911.Spec : Prop :=
  ∀ n, P14495508406750455911.a n = A133341 n

end A133341

/-! ## A133341.P13012183150634579144

`A000010(A059268(n))*A135278(n)`
-/

namespace A133341.P13012183150634579144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A059268 n).toNat * A135278 n

end

end A133341.P13012183150634579144

namespace A133341

/-- `A000010(A059268(n))*A135278(n)` -/
def P13012183150634579144.Spec : Prop :=
  ∀ n, P13012183150634579144.a n = A133341 n

end A133341

/-! ## A133341.P7572002267789118079

`A000010(A059268(n))*A074909(n+1)`
-/

namespace A133341.P7572002267789118079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A059268 n).toNat * A074909 (n + 1)

end

end A133341.P7572002267789118079

namespace A133341

/-- `A000010(A059268(n))*A074909(n+1)` -/
def P7572002267789118079.Spec : Prop :=
  ∀ n, P7572002267789118079.a n = A133341 n

end A133341

/-!
# A133342: Concatenation of binary expansion of n-th row of Pascal's triangle.

The programs for A133342, there is no canonical definition to state claims against.
-/

/-! ## A133342.P6772955473093833937

`A007088(A349304(n))`
-/

namespace A133342.P6772955473093833937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A349304 n).toNat

end

end A133342.P6772955473093833937

/-!
# A133343: a(n) = 2*a(n-1) + 13*a(n-2), for n>1, a(0)=1, a(1)=1.

The programs for A133343, the canonical program `A133343.P16968006854907039874` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133343 has offset 0).

The definition of A133343 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+13*a(n-2)` (program `A133343.P16968006854907039874`, by `A133343.P16968006854907039874.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133343.P13541293905908032318

`ogf((1-x)/(1-2x-13x^2))`
-/

namespace A133343.P13541293905908032318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -2, -13] n

end

end A133343.P13541293905908032318

namespace A133343

/-- `ogf((1-x)/(1-2x-13x^2))` -/
def P13541293905908032318.Spec : Prop :=
  ∀ n, P13541293905908032318.a n = A133343 n

/-- Found by the tactic `generating_function`. -/
theorem P13541293905908032318.correct : P13541293905908032318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133343, Nat.add_sub_cancel, A133343.P13541293905908032318.a, A133343.P16968006854907039874.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A133343

/-! ## A133343.P16968006854907039874

`2*a(n-1)+13*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133343

/-- `2*a(n-1)+13*a(n-2)` -/
def P16968006854907039874.Spec : Prop :=
  ∀ n, (P16968006854907039874.a n : ℤ) = A133343 n

theorem P16968006854907039874.correct : P16968006854907039874.Spec := by
  intro n
  simp only [A133343]

end A133343

/-! ## A133343.P17542745687442151305

`∑{#}[n, A098158(C(n+1, 2)+#)*14^(n-#)]`
-/

namespace A133343.P17542745687442151305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) : ℚ) * (14 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133343.P17542745687442151305

namespace A133343

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*14^(n-#)]` -/
def P17542745687442151305.Spec : Prop :=
  ∀ n, P17542745687442151305.a n = (A133343 n : ℚ)

end A133343

/-! ## A133343.P13378808307472967573

`1/2*(1-sqrt(14))^n+1/2*(1+sqrt(14))^n`
-/

namespace A133343.P13378808307472967573
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * (1 - Real.sqrt (14 : ℝ)) ^ n + ((1 : ℚ) / 2 : ℝ) * (1 + Real.sqrt (14 : ℝ)) ^ n

end

end A133343.P13378808307472967573

namespace A133343

/-- `1/2*(1-sqrt(14))^n+1/2*(1+sqrt(14))^n` -/
def P13378808307472967573.Spec : Prop :=
  ∀ n, P13378808307472967573.a n = (A133343 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13378808307472967573.correct : P13378808307472967573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A133343, Nat.add_sub_cancel, A133343.P13378808307472967573.a, A133343.P16968006854907039874.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A133343, Nat.add_sub_cancel, A133343.P13378808307472967573.a, A133343.P16968006854907039874.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A133343

/-! ## A133343.P8093470410494289017

`∑{#}[n, (-1)^(n-#)*C(n, #)*A400851(#)]`
-/

namespace A133343.P8093470410494289017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A400851 k : ℚ)

end

end A133343.P8093470410494289017

namespace A133343

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A400851(#)]` -/
def P8093470410494289017.Spec : Prop :=
  ∀ n, P8093470410494289017.a n = (A133343 n : ℚ)

end A133343

/-!
# A133345: a(n) = 2*a(n-1) + 14*a(n-2) for n>1, a(0)=1, a(1)=1.

The programs for A133345, the canonical program `A133345.P5536285100177988274` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133345 has offset 0).

The definition of A133345 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+14*a(n-2)` (program `A133345.P5536285100177988274`, by `A133345.P5536285100177988274.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133345.P14263545036116641270

`ogf((1-x)/(1-2x-14x^2))`
-/

namespace A133345.P14263545036116641270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -2, -14] n

end

end A133345.P14263545036116641270

namespace A133345

/-- `ogf((1-x)/(1-2x-14x^2))` -/
def P14263545036116641270.Spec : Prop :=
  ∀ n, P14263545036116641270.a n = A133345 n

/-- Found by the tactic `generating_function`. -/
theorem P14263545036116641270.correct : P14263545036116641270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133345, Nat.add_sub_cancel, A133345.P14263545036116641270.a, A133345.P5536285100177988274.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A133345

/-! ## A133345.P5536285100177988274

`2*a(n-1)+14*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133345

/-- `2*a(n-1)+14*a(n-2)` -/
def P5536285100177988274.Spec : Prop :=
  ∀ n, (P5536285100177988274.a n : ℤ) = A133345 n

theorem P5536285100177988274.correct : P5536285100177988274.Spec := by
  intro n
  simp only [A133345]

end A133345

/-! ## A133345.P15591926707130703704

`∑{#}[n, A098158(C(n+1, 2)+#)*15^(n-#)]`
-/

namespace A133345.P15591926707130703704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) : ℚ) * (15 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133345.P15591926707130703704

namespace A133345

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*15^(n-#)]` -/
def P15591926707130703704.Spec : Prop :=
  ∀ n, P15591926707130703704.a n = (A133345 n : ℚ)

end A133345

/-! ## A133345.P5054179239523186982

`2*(7*a(n-2)+a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A133345.P5054179239523186982
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (7 * a (n - 2) + a (n - 1))

end

end A133345.P5054179239523186982

namespace A133345

/-- `2*(7*a(n-2)+a(n-1))` -/
def P5054179239523186982.Spec : Prop :=
  ∀ n, (P5054179239523186982.a n : ℤ) = A133345 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5054179239523186982.correct : P5054179239523186982.Spec := by
  sequence_tactic Tactics.keepers_merged [A133345] [A133345.P5054179239523186982.a, A133345.P5536285100177988274.a] []

end A133345

/-! ## A133345.P17661586443039194051

`2*(a(n-1)-7*floor(-a(n-2)))` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A133345.P17661586443039194051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (a (n - 1) - 7 * (-a (n - 2)))

end

end A133345.P17661586443039194051

namespace A133345

/-- `2*(a(n-1)-7*floor(-a(n-2)))` -/
def P17661586443039194051.Spec : Prop :=
  ∀ n, P17661586443039194051.a n = A133345 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17661586443039194051.correct : P17661586443039194051.Spec := by
  sequence_tactic Tactics.keepers_merged [A133345] [A133345.P17661586443039194051.a, A133345.P5536285100177988274.a] []

end A133345

/-! ## A133345.P6777628206172608355

`2*(a(n-1)-7*round(-a(n-2)))` with `a(0)=1, a(1)=1`

`round` is left out, it is the identity on integers.
-/

namespace A133345.P6777628206172608355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (a (n - 1) - 7 * (-a (n - 2)))

end

end A133345.P6777628206172608355

namespace A133345

/-- `2*(a(n-1)-7*round(-a(n-2)))` -/
def P6777628206172608355.Spec : Prop :=
  ∀ n, P6777628206172608355.a n = A133345 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6777628206172608355.correct : P6777628206172608355.Spec := by
  sequence_tactic Tactics.keepers_merged [A133345] [A133345.P6777628206172608355.a, A133345.P5536285100177988274.a] []

end A133345

/-! ## A133345.P3418643534718032290

`1/2*(1-sqrt(15))^n+1/2*(1+sqrt(15))^n`
-/

namespace A133345.P3418643534718032290
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * (1 - Real.sqrt (15 : ℝ)) ^ n + ((1 : ℚ) / 2 : ℝ) * (1 + Real.sqrt (15 : ℝ)) ^ n

end

end A133345.P3418643534718032290

namespace A133345

/-- `1/2*(1-sqrt(15))^n+1/2*(1+sqrt(15))^n` -/
def P3418643534718032290.Spec : Prop :=
  ∀ n, P3418643534718032290.a n = (A133345 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3418643534718032290.correct : P3418643534718032290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A133345, Nat.add_sub_cancel, A133345.P3418643534718032290.a, A133345.P5536285100177988274.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A133345, Nat.add_sub_cancel, A133345.P3418643534718032290.a, A133345.P5536285100177988274.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A133345

/-! ## A133345.P4431611199616284367

`Δ[A277091(n)/2]`
-/

namespace A133345.P4431611199616284367
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277091 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133345.P4431611199616284367

namespace A133345

/-- `Δ[A277091(n)/2]` -/
def P4431611199616284367.Spec : Prop :=
  ∀ n, P4431611199616284367.a n = (A133345 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4431611199616284367.correct : P4431611199616284367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133345] [A133345.P4431611199616284367.f1, A133345.P4431611199616284367.a, A133345.P5536285100177988274.a] [A277091, A277091.P15286472454636285972.a]

end A133345

/-!
# A133348: Dimensions of certain Lie algebra (see reference for precise definition).

The programs for A133348, there is no canonical definition to state claims against.
-/

/-! ## A133348.P11299024633981629337

`A073165(eq[5, A002262(n)])`
-/

namespace A133348.P11299024633981629337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073165 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133348.P11299024633981629337

/-!
# A133350: Dimensions of certain Lie algebra (see reference for precise definition).

The programs for A133350, the canonical program `A133350.P16447093411726909432` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133350 has offset 0).

The definition of A133350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133350.P12632456531635523719

`ogf((1+82x+582x^2+840x^3+273x^4+14x^5)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A133350.P12632456531635523719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 82, 582, 840, 273, 14] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A133350.P12632456531635523719

namespace A133350

/-- `ogf((1+82x+582x^2+840x^3+273x^4+14x^5)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P12632456531635523719.Spec : Prop :=
  ∀ n, P12632456531635523719.a n = A133350 n

end A133350

/-! ## A133350.P16447093411726909432

`A114242(2*n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133350

/-- `A114242(2*n)` -/
def P16447093411726909432.Spec : Prop :=
  ∀ n, P16447093411726909432.a n = A133350 n

theorem P16447093411726909432.correct : P16447093411726909432.Spec := by
  intro n
  simp only [A133350]

end A133350

/-! ## A133350.P9142545738910065232

`record[gcd(n%2, A114242(n))]`
-/

namespace A133350.P9142545738910065232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A114242 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133350.P9142545738910065232

namespace A133350

/-- `record[gcd(n%2, A114242(n))]` -/
def P9142545738910065232.Spec : Prop :=
  ∀ n, (P9142545738910065232.a n : ℤ) = A133350 n

end A133350

/-! ## A133350.P13668193675054412309

`record[(-1)^n*∑[∑[A085463(n+1)]]]`
-/

namespace A133350.P13668193675054412309
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085463 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133350.P13668193675054412309

namespace A133350

/-- `record[(-1)^n*∑[∑[A085463(n+1)]]]` -/
def P13668193675054412309.Spec : Prop :=
  ∀ n, P13668193675054412309.a n = A133350 n

end A133350

/-! ## A133350.P3748812634538605416

`record[A114242(n)/A033999(n)]`
-/

namespace A133350.P3748812634538605416
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114242 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133350.P3748812634538605416

namespace A133350

/-- `record[A114242(n)/A033999(n)]` -/
def P3748812634538605416.Spec : Prop :=
  ∀ n, P3748812634538605416.a n = (A133350 n : ℚ)

end A133350

/-! ## A133350.P16847910177787554459

`record[A114242(A000096(n)%(n+1))]`
-/

namespace A133350.P16847910177787554459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114242 (Int.tmod (A000096 n) (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133350.P16847910177787554459

namespace A133350

/-- `record[A114242(A000096(n)%(n+1))]` -/
def P16847910177787554459.Spec : Prop :=
  ∀ n, P16847910177787554459.a n = A133350 n

end A133350

/-! ## A133350.P3144833746539346163

`2*A107891(2*n)-A107968(2*n)`
-/

namespace A133350.P3144833746539346163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A107891 (2 * n) - A107968 (2 * n)

end

end A133350.P3144833746539346163

namespace A133350

/-- `2*A107891(2*n)-A107968(2*n)` -/
def P3144833746539346163.Spec : Prop :=
  ∀ n, P3144833746539346163.a n = A133350 n

end A133350

/-! ## A133350.P2193371764040685916

`2*A108680(2*n)-A107959(2*n)`
-/

namespace A133350.P2193371764040685916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108680 (2 * n) - A107959 (2 * n)

end

end A133350.P2193371764040685916

namespace A133350

/-- `2*A108680(2*n)-A107959(2*n)` -/
def P2193371764040685916.Spec : Prop :=
  ∀ n, P2193371764040685916.a n = A133350 n

end A133350

/-! ## A133350.P1294601657713016702

`2*A114239(2*n)-A107969(2*n)`
-/

namespace A133350.P1294601657713016702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A114239 (2 * n) - A107969 (2 * n)

end

end A133350.P1294601657713016702

namespace A133350

/-- `2*A114239(2*n)-A107969(2*n)` -/
def P1294601657713016702.Spec : Prop :=
  ∀ n, P1294601657713016702.a n = A133350 n

end A133350

/-! ## A133350.P14322613613658195944

`A107969(2*n+1)-A107970(2*n+1)`
-/

namespace A133350.P14322613613658195944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107969 (2 * n + 1) - A107970 (2 * n + 1)

end

end A133350.P14322613613658195944

namespace A133350

/-- `A107969(2*n+1)-A107970(2*n+1)` -/
def P14322613613658195944.Spec : Prop :=
  ∀ n, P14322613613658195944.a n = A133350 n

end A133350

/-! ## A133350.P2443376846316914535

`A108671(2*n+1)-A108646(2*n+1)`
-/

namespace A133350.P2443376846316914535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108671 (2 * n + 1) - A108646 (2 * n + 1)

end

end A133350.P2443376846316914535

namespace A133350

/-- `A108671(2*n+1)-A108646(2*n+1)` -/
def P2443376846316914535.Spec : Prop :=
  ∀ n, P2443376846316914535.a n = A133350 n

end A133350

/-! ## A133350.P25764388020780572

`A114239(2*n+1)-A108682(2*n+1)`
-/

namespace A133350.P25764388020780572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114239 (2 * n + 1) - A108682 (2 * n + 1)

end

end A133350.P25764388020780572

namespace A133350

/-- `A114239(2*n+1)-A108682(2*n+1)` -/
def P25764388020780572.Spec : Prop :=
  ∀ n, P25764388020780572.a n = A133350 n

end A133350

/-! ## A133350.P1525724207824294517

`A006857(2*n)+A108680(2*n)-A107891(2*n)`
-/

namespace A133350.P1525724207824294517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006857 (2 * n) + (A108680 (2 * n) - A107891 (2 * n))

end

end A133350.P1525724207824294517

namespace A133350

/-- `A006857(2*n)+A108680(2*n)-A107891(2*n)` -/
def P1525724207824294517.Spec : Prop :=
  ∀ n, P1525724207824294517.a n = A133350 n

end A133350

/-! ## A133350.P10115976797467999721

`A107891(2*n)+A108680(2*n)-A107956(2*n)`
-/

namespace A133350.P10115976797467999721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107891 (2 * n) + (A108680 (2 * n) - A107956 (2 * n))

end

end A133350.P10115976797467999721

namespace A133350

/-- `A107891(2*n)+A108680(2*n)-A107956(2*n)` -/
def P10115976797467999721.Spec : Prop :=
  ∀ n, P10115976797467999721.a n = A133350 n

end A133350

/-! ## A133350.P14344267761523093817

`A114239(2*n)-(A108682(2*n)-A114244(2*n))`
-/

namespace A133350.P14344267761523093817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114239 (2 * n) - (A108682 (2 * n) - A114244 (2 * n))

end

end A133350.P14344267761523093817

namespace A133350

/-- `A114239(2*n)-(A108682(2*n)-A114244(2*n))` -/
def P14344267761523093817.Spec : Prop :=
  ∀ n, P14344267761523093817.a n = A133350 n

end A133350

/-! ## A133350.P9637645784399376811

`A006857(2*n+1)-(A114244(2*n+1)+A006857(2*n))`
-/

namespace A133350.P9637645784399376811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006857 (2 * n + 1) - (A114244 (2 * n + 1) + A006857 (2 * n))

end

end A133350.P9637645784399376811

namespace A133350

/-- `A006857(2*n+1)-(A114244(2*n+1)+A006857(2*n))` -/
def P9637645784399376811.Spec : Prop :=
  ∀ n, P9637645784399376811.a n = A133350 n

end A133350

/-! ## A133350.P14995242002551655913

`A107968(2*n+1)-(A107969(2*n+1)+A107968(2*n))`
-/

namespace A133350.P14995242002551655913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107968 (2 * n + 1) - (A107969 (2 * n + 1) + A107968 (2 * n))

end

end A133350.P14995242002551655913

namespace A133350

/-- `A107968(2*n+1)-(A107969(2*n+1)+A107968(2*n))` -/
def P14995242002551655913.Spec : Prop :=
  ∀ n, P14995242002551655913.a n = A133350 n

end A133350

/-! ## A133350.P15648059911748217214

`A107891(2*n+1)-(A108682(2*n+1)+A107891(2*n))`
-/

namespace A133350.P15648059911748217214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107891 (2 * n + 1) - (A108682 (2 * n + 1) + A107891 (2 * n))

end

end A133350.P15648059911748217214

namespace A133350

/-- `A107891(2*n+1)-(A108682(2*n+1)+A107891(2*n))` -/
def P15648059911748217214.Spec : Prop :=
  ∀ n, P15648059911748217214.a n = A133350 n

end A133350

/-! ## A133350.P9480442271008595954

`A108670(2*n+1)-(A108178(2*n+1)+A107891(2*n))`
-/

namespace A133350.P9480442271008595954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108670 (2 * n + 1) - (A108178 (2 * n + 1) + A107891 (2 * n))

end

end A133350.P9480442271008595954

namespace A133350

/-- `A108670(2*n+1)-(A108178(2*n+1)+A107891(2*n))` -/
def P9480442271008595954.Spec : Prop :=
  ∀ n, P9480442271008595954.a n = A133350 n

end A133350

/-!
# A133351: Dimensions of certain Lie algebra (see reference for precise definition).

The programs for A133351, the canonical program `A133351.P1951894631463149761` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133351 has offset 0).

The definition of A133351 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133351.P1951894631463149761

`A006414(n)*A107970(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133351

/-- `A006414(n)*A107970(n)` -/
def P1951894631463149761.Spec : Prop :=
  ∀ n, P1951894631463149761.a n = A133351 n

theorem P1951894631463149761.correct : P1951894631463149761.Spec := by
  intro n
  simp only [A133351]

end A133351

/-! ## A133351.P6320977269493802435

`(A051877(n)-A130857(n+1))*A107970(n)`
-/

namespace A133351.P6320977269493802435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051877 n - A130857 (n + 1)) * A107970 n

end

end A133351.P6320977269493802435

namespace A133351

/-- `(A051877(n)-A130857(n+1))*A107970(n)` -/
def P6320977269493802435.Spec : Prop :=
  ∀ n, P6320977269493802435.a n = A133351 n

end A133351

/-! ## A133351.P8443790356135759676

`(A167566(n+3)-A005585(n+1))*A107970(n)`
-/

namespace A133351.P8443790356135759676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A167566 (n + 3) - A005585 (n + 1)) * A107970 n

end

end A133351.P8443790356135759676

namespace A133351

/-- `(A167566(n+3)-A005585(n+1))*A107970(n)` -/
def P8443790356135759676.Spec : Prop :=
  ∀ n, P8443790356135759676.a n = A133351 n

/-- Found by the tactic `unfold_references`. -/
theorem P8443790356135759676.correct : P8443790356135759676.Spec := by
  intro n
  simp only [A133351, Nat.add_sub_cancel, A133351.P8443790356135759676.a, A133351.P1951894631463149761.a, A005585, A005585.P5066831349655201454.a, A006414, A006414.P3634447629182822101.a, A107970, A107970.P13359431254483457399.a, A167566, A167566.P3658616145969070422.a, A000389, A000389.P15450220129395289428.a, A024166, A024166.P6072422221111961718.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A133351

/-! ## A133351.P2479516868331529275

`A107970(n)*A107980(A000096(n))`
-/

namespace A133351.P2479516868331529275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107970 n * A107980 (A000096 n).toNat

end

end A133351.P2479516868331529275

namespace A133351

/-- `A107970(n)*A107980(A000096(n))` -/
def P2479516868331529275.Spec : Prop :=
  ∀ n, P2479516868331529275.a n = A133351 n

end A133351

/-! ## A133351.P8101029721439207350

`A107980(record[A061579(n)])*A107970(n)`
-/

namespace A133351.P8101029721439207350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107980 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat * A107970 n

end

end A133351.P8101029721439207350

namespace A133351

/-- `A107980(record[A061579(n)])*A107970(n)` -/
def P8101029721439207350.Spec : Prop :=
  ∀ n, P8101029721439207350.a n = A133351 n

end A133351

/-!
# A133355: Dimensions of certain Lie algebra (see reference for precise definition).

The programs for A133355, the canonical program `A133355.P11704449306175435800` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133355 has offset 0).

The definition of A133355 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133355.P611999045324642341

`C(n+6, 6)*C(n+8, 6)/28`
-/

namespace A133355.P611999045324642341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 6) 6 * Nat.choose (n + 8) 6 : ℚ) / 28

end

end A133355.P611999045324642341

namespace A133355

/-- `C(n+6, 6)*C(n+8, 6)/28` -/
def P611999045324642341.Spec : Prop :=
  ∀ n, P611999045324642341.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P11704449306175435800

`1/28*A107397(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133355

/-- `1/28*A107397(n)` -/
def P11704449306175435800.Spec : Prop :=
  ∀ n, P11704449306175435800.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P9397951753362661663

`A107397(n)/28`
-/

namespace A133355.P9397951753362661663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107397 n : ℚ) / 28

end

end A133355.P9397951753362661663

namespace A133355

/-- `A107397(n)/28` -/
def P9397951753362661663.Spec : Prop :=
  ∀ n, P9397951753362661663.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P3546236556042140569

`A107319(n)/∑[n+1]`
-/

namespace A133355.P3546236556042140569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107319 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A133355.P3546236556042140569

namespace A133355

/-- `A107319(n)/∑[n+1]` -/
def P3546236556042140569.Spec : Prop :=
  ∀ n, P3546236556042140569.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P5972250871269138481

`A000581(n+8)/A006857(n)*A107915(n)`
-/

namespace A133355.P5972250871269138481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000581 (n + 8) : ℚ) / (A006857 n : ℚ) * (A107915 n : ℚ)

end

end A133355.P5972250871269138481

namespace A133355

/-- `A000581(n+8)/A006857(n)*A107915(n)` -/
def P5972250871269138481.Spec : Prop :=
  ∀ n, P5972250871269138481.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P16934680102234197703

`A000581(n+8)/A080929(n)*A082140(n)`
-/

namespace A133355.P16934680102234197703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000581 (n + 8) : ℚ) / (A080929 n : ℚ) * (A082140 n : ℚ)

end

end A133355.P16934680102234197703

namespace A133355

/-- `A000581(n+8)/A080929(n)*A082140(n)` -/
def P16934680102234197703.Spec : Prop :=
  ∀ n, P16934680102234197703.a n = (A133355 n : ℚ)

end A133355

/-! ## A133355.P11710401622507470339

`A062196(A052905(n+4)-2)/A000217(n+1)`
-/

namespace A133355.P11710401622507470339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062196 (A052905 (n + 4) - 2).toNat : ℚ) / (A000217 (n + 1) : ℚ)

end

end A133355.P11710401622507470339

namespace A133355

/-- `A062196(A052905(n+4)-2)/A000217(n+1)` -/
def P11710401622507470339.Spec : Prop :=
  ∀ n, P11710401622507470339.a n = (A133355 n : ℚ)

end A133355

/-!
# A133356: a(n) = 2*a(n-1) + 16*a(n-2) for n>1, a(0)=1, a(1)=1.

The programs for A133356, the canonical program `A133356.P437784902912275611` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133356 has offset 0).

The definition of A133356 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+16*a(n-2)` (program `A133356.P437784902912275611`, by `A133356.P437784902912275611.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133356.P8671173211235180010

`ogf((1-x)/(1-2x-16x^2))`
-/

namespace A133356.P8671173211235180010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -2, -16] n

end

end A133356.P8671173211235180010

namespace A133356

/-- `ogf((1-x)/(1-2x-16x^2))` -/
def P8671173211235180010.Spec : Prop :=
  ∀ n, P8671173211235180010.a n = A133356 n

/-- Found by the tactic `generating_function`. -/
theorem P8671173211235180010.correct : P8671173211235180010.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133356, Nat.add_sub_cancel, A133356.P8671173211235180010.a, A133356.P437784902912275611.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A133356

/-! ## A133356.P437784902912275611

`2*a(n-1)+16*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133356

/-- `2*a(n-1)+16*a(n-2)` -/
def P437784902912275611.Spec : Prop :=
  ∀ n, (P437784902912275611.a n : ℤ) = A133356 n

theorem P437784902912275611.correct : P437784902912275611.Spec := by
  intro n
  simp only [A133356]

end A133356

/-! ## A133356.P246571339631375386

`∑{#}[n, A098158(C(n+1, 2)+#)*17^(n-#)]`
-/

namespace A133356.P246571339631375386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) : ℚ) * (17 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A133356.P246571339631375386

namespace A133356

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*17^(n-#)]` -/
def P246571339631375386.Spec : Prop :=
  ∀ n, P246571339631375386.a n = (A133356 n : ℚ)

end A133356

/-! ## A133356.P8742146636640942676

`∑{#}[floor(n/2), C(n, 2*#)*17^#]`
-/

namespace A133356.P8742146636640942676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n (2 * k) * 17 ^ k

end

end A133356.P8742146636640942676

namespace A133356

/-- `∑{#}[floor(n/2), C(n, 2*#)*17^#]` -/
def P8742146636640942676.Spec : Prop :=
  ∀ n, (P8742146636640942676.a n : ℤ) = A133356 n

end A133356

/-! ## A133356.P6916940166101473454

`2*(a(n-1)+8*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A133356.P6916940166101473454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (a (n - 1) + 8 * a (n - 2))

end

end A133356.P6916940166101473454

namespace A133356

/-- `2*(a(n-1)+8*a(n-2))` -/
def P6916940166101473454.Spec : Prop :=
  ∀ n, (P6916940166101473454.a n : ℤ) = A133356 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6916940166101473454.correct : P6916940166101473454.Spec := by
  intro n
  simp only [A133356, Nat.add_sub_cancel, A133356.P6916940166101473454.a, A133356.P437784902912275611.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A133356

/-! ## A133356.P9968178400968936951

`Δ[A161007(n)]`
-/

namespace A133356.P9968178400968936951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133356.P9968178400968936951

namespace A133356

/-- `Δ[A161007(n)]` -/
def P9968178400968936951.Spec : Prop :=
  ∀ n, P9968178400968936951.a n = A133356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9968178400968936951.correct : P9968178400968936951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133356] [A133356.P9968178400968936951.f1, A133356.P9968178400968936951.a, A133356.P437784902912275611.a] [A161007, A161007.P4609995226353199345.a]

end A133356

/-! ## A133356.P8127734704268545682

`2^(n-1)*A072265(n)`
-/

namespace A133356.P8127734704268545682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A072265 n : ℚ)

end

end A133356.P8127734704268545682

namespace A133356

/-- `2^(n-1)*A072265(n)` -/
def P8127734704268545682.Spec : Prop :=
  ∀ n, P8127734704268545682.a n = (A133356 n : ℚ)

end A133356

/-! ## A133356.P5436750819364895397

`A161007(n+1)-A161007(n)`
-/

namespace A133356.P5436750819364895397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161007 (n + 1) - A161007 n

end

end A133356.P5436750819364895397

namespace A133356

/-- `A161007(n+1)-A161007(n)` -/
def P5436750819364895397.Spec : Prop :=
  ∀ n, P5436750819364895397.a n = A133356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5436750819364895397.correct : P5436750819364895397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133356] [A133356.P5436750819364895397.a, A133356.P437784902912275611.a] [A161007, A161007.P4609995226353199345.a]

end A133356

/-! ## A133356.P4049834191759298780

`A072265(n)/2^A024000(n)`
-/

namespace A133356.P4049834191759298780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072265 n : ℚ) / (2 : ℚ) ^ (A024000 n : ℤ)

end

end A133356.P4049834191759298780

namespace A133356

/-- `A072265(n)/2^A024000(n)` -/
def P4049834191759298780.Spec : Prop :=
  ∀ n, P4049834191759298780.a n = (A133356 n : ℚ)

end A133356

/-! ## A133356.P184022208080536984

`Δ[(A026597(n)-A006131(n))*A011782(n)]`
-/

namespace A133356.P184022208080536984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A026597 n - A006131 n) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133356.P184022208080536984

namespace A133356

/-- `Δ[(A026597(n)-A006131(n))*A011782(n)]` -/
def P184022208080536984.Spec : Prop :=
  ∀ n, P184022208080536984.a n = A133356 n

end A133356

/-! ## A133356.P17145890897711754828

`1/2*(1-sqrt(17))^n+1/2*(1+sqrt(17))^n`
-/

namespace A133356.P17145890897711754828
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * (1 - Real.sqrt (17 : ℝ)) ^ n + ((1 : ℚ) / 2 : ℝ) * (1 + Real.sqrt (17 : ℝ)) ^ n

end

end A133356.P17145890897711754828

namespace A133356

/-- `1/2*(1-sqrt(17))^n+1/2*(1+sqrt(17))^n` -/
def P17145890897711754828.Spec : Prop :=
  ∀ n, P17145890897711754828.a n = (A133356 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P17145890897711754828.correct : P17145890897711754828.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A133356, Nat.add_sub_cancel, A133356.P17145890897711754828.a, A133356.P437784902912275611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A133356, Nat.add_sub_cancel, A133356.P17145890897711754828.a, A133356.P437784902912275611.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A133356

/-!
# A133357: Number of 2-colorings of a 3 X n rectangle for which no subsquare has monochromatic corners.

The programs for A133357, the canonical program `A133357.P11362451326219334959` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133357 has offset 0).

The definition of A133357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133357.P11362451326219334959

`ogf((1+5x+19x^2+45x^3+46x^4+18x^5+14x^6+4x^7-8x^8)/(1-3x-7x^2-25x^3-74x^4-66x^5-46x^6-4x^7+24x^8))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133357

/-- `ogf((1+5x+19x^2+45x^3+46x^4+18x^5+14x^6+4x^7-8x^8)/(1-3x-7x^2-25x^3-74x^4-66x^5-46x^6-4x^7+24x^8))` -/
def P11362451326219334959.Spec : Prop :=
  ∀ n, P11362451326219334959.a n = A133357 n

theorem P11362451326219334959.correct : P11362451326219334959.Spec := by
  intro n
  simp only [A133357]

end A133357

/-! ## A133357.P17767451054730028313

`A255256(∑[n+3]+n+3)`
-/

namespace A133357.P17767451054730028313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255256 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A133357.P17767451054730028313

namespace A133357

/-- `A255256(∑[n+3]+n+3)` -/
def P17767451054730028313.Spec : Prop :=
  ∀ n, P17767451054730028313.a n = A133357 n

end A133357

/-!
# A133359: E.g.f. satisfies: A(x) = x*(cosh(exp(A(x))-1)).

The programs for A133359, there is no canonical definition to state claims against.
-/

/-! ## A133359.P5772079601535523887

`n*A033182(∑[A002051(n+1)])`
-/

namespace A133359.P5772079601535523887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A033182 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A133359.P5772079601535523887

/-!
# A133360: Number of surjections from an n-element set to a nine-element set.

The programs for A133360, there is no canonical definition to state claims against.
-/

/-! ## A133360.P4309781957289569935

`A131689(eq[9, col(n)])`
-/

namespace A133360.P4309781957289569935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A133360.P4309781957289569935

/-! ## A133360.P8717079243743542631

`A019538(8+A000124(n+8))`
-/

namespace A133360.P8717079243743542631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019538 (8 + A000124 (n + 8)).toNat

end

end A133360.P8717079243743542631

/-!
# A133361: Multiply by 9 and reverse.

The programs for A133361, there is no canonical definition to state claims against.
-/

/-! ## A133361.P7720556396633263369

`A008591(A083824(a(n-1)))` with `a(0)=1`
-/

namespace A133361.P7720556396633263369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008591 (A083824 (a (n - 1)).toNat).toNat

end

end A133361.P7720556396633263369

/-!
# A133363: Numbers m such that 1 + Sum_{k=1..m} 3*k is prime.

The programs for A133363, there is no canonical definition to state claims against.
-/

/-! ## A133363.P16248288490057735682

`A125603(1+n)-1`
-/

namespace A133363.P16248288490057735682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125603 (1 + n) - 1

end

end A133363.P16248288490057735682

/-! ## A133363.P10687847377543621975

`A023443(A125603(1+n))`
-/

namespace A133363.P10687847377543621975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A125603 (1 + n)).toNat

end

end A133363.P10687847377543621975

/-! ## A133363.P13005665226806754326

`eq[1, ∑{e}[∑[3*n]+1, #]]`
-/

namespace A133363.P13005665226806754326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A133363.P13005665226806754326

/-! ## A133363.P15851375685913787356

`eq[1, A245838(A000096(n)+1)]+1`
-/

namespace A133363.P15851375685913787356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245838 (A000096 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A133363.P15851375685913787356

/-! ## A133363.P3664563576119352400

`lt[A245838(A000217(n+1)), 2]+1`
-/

namespace A133363.P3664563576119352400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245838 (A000217 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A133363.P3664563576119352400

/-!
# A133365: Number of 3-noncrossing RNA structures, i.e., the number of 3-noncrossing partial matchings over n vertices and without arcs of length 1.

The programs for A133365, there is no canonical definition to state claims against.
-/

/-! ## A133365.P7867242309687658364

`A135337(n)+A036646(A032555(n+1))`
-/

namespace A133365.P7867242309687658364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135337 n + A036646 (A032555 (n + 1)).toNat

end

end A133365.P7867242309687658364

/-! ## A133365.P13455575199276944797

`A123579(A103465(n+1))`
-/

namespace A133365.P13455575199276944797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123579 (A103465 (n + 1)).toNat

end

end A133365.P13455575199276944797

/-! ## A133365.P5693010312986651075

`A226762(A001168(n+1))`
-/

namespace A133365.P5693010312986651075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A001168 (n + 1)).toNat

end

end A133365.P5693010312986651075

/-! ## A133365.P1829772721323975699

`A370886(A037336(n+1))`
-/

namespace A133365.P1829772721323975699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370886 (A037336 (n + 1)).toNat

end

end A133365.P1829772721323975699

/-!
# A133367: Triangle T(n,k) read by rows given by [2,1,2,1,2,1,2,1,2,1,2,1,...] DELTA [1,0,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938 .

The programs for A133367, there is no canonical definition to state claims against.
-/

/-! ## A133367.P6228889837699883639

`A321623(n)/A059268(n)`
-/

namespace A133367.P6228889837699883639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321623 n : ℚ) / (A059268 n : ℚ)

end

end A133367.P6228889837699883639

/-! ## A133367.P3022882760325147424

`A321623(n)/A006519(A193859(n))`
-/

namespace A133367.P3022882760325147424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321623 n : ℚ) / (A006519 (A193859 n).toNat : ℚ)

end

end A133367.P3022882760325147424

/-! ## A133367.P13045537249245590107

`A390626(A248669(n+1))`
-/

namespace A133367.P13045537249245590107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390626 (A248669 (n + 1)).toNat

end

end A133367.P13045537249245590107

/-!
# A133368: Period 5: 1, 1, 3, 7, 3.

The programs for A133368, the canonical program `A133368.P4376828690960014992` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133368 has offset 0).

The definition of A133368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133368.P4376828690960014992

`ogf((1+x+3x^2+7x^3+3x^4)/(1-x^5))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133368

/-- `ogf((1+x+3x^2+7x^3+3x^4)/(1-x^5))` -/
def P4376828690960014992.Spec : Prop :=
  ∀ n, P4376828690960014992.a n = A133368 n

theorem P4376828690960014992.correct : P4376828690960014992.Spec := by
  intro n
  simp only [A133368]

end A133368

/-!
# A133369: a(n+1) = (3*a(n) + 2*a(n-1)) mod 37; a(0) = 0, a(1) = 1.

The programs for A133369, the canonical program `A133369.P2929338522405391015` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133369 has offset 0).

The definition of A133369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133369.P2929338522405391015

`(3*a(n-1)+2*a(n-2))%37` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133369

/-- `(3*a(n-1)+2*a(n-2))%37` -/
def P2929338522405391015.Spec : Prop :=
  ∀ n, (P2929338522405391015.a n : ℤ) = A133369 n

theorem P2929338522405391015.correct : P2929338522405391015.Spec := by
  intro n
  simp only [A133369]

end A133369

/-!
# A133370: Primes p such that p does not divide any term of the Apery sequence A005259 .

The programs for A133370, there is no canonical definition to state claims against.
-/

/-! ## A133370.P15958378356500988671

`p?[∑[A040005(A014626(n))]]`
-/

namespace A133370.P15958378356500988671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040005 (A014626 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133370.P15958378356500988671

/-! ## A133370.P10842597353361223920

`p?[A099260(∑[A152975(n+1)])]`
-/

namespace A133370.P10842597353361223920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152975 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099260 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133370.P10842597353361223920

/-! ## A133370.P8848302498401193107

`∩[A028768(n+1), A039786(n+1)]`
-/

namespace A133370.P8848302498401193107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133370.P8848302498401193107

/-! ## A133370.P1366385455350834403

`∩[A028768(n+1), A229289(n+1)]`
-/

namespace A133370.P1366385455350834403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229289 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133370.P1366385455350834403

/-! ## A133370.P14723419209868500752

`∩[A028768(n+1), A350179(n+1)]`
-/

namespace A133370.P14723419209868500752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133370.P14723419209868500752

/-!
# A133371: Triangle read by rows: T(i,j) is the number of i-permutations of 14 objects a,b,c,d,e,f,g,h,i,j,k,l,m,n, with repetition allowed, containing j a's.

The programs for A133371, the canonical program `A133371.P16078088819995559784` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133371 has offset 0).

The definition of A133371 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133371.P16078088819995559784

`T(n-1,k-1)+13*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133371

/-- `T(n-1,k-1)+13*T(n-1,k)` -/
def P16078088819995559784.Spec : Prop :=
  ∀ n, (P16078088819995559784.a n : ℤ) = A133371 n

theorem P16078088819995559784.correct : P16078088819995559784.Spec := by
  intro n
  simp only [A133371]

end A133371

/-! ## A133371.P14901213765398173529

`13^A025581(n)*A007318(n)`
-/

namespace A133371.P14901213765398173529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 : ℚ) ^ (A025581 n : ℤ) * (A007318 n : ℚ)

end

end A133371.P14901213765398173529

namespace A133371

/-- `13^A025581(n)*A007318(n)` -/
def P14901213765398173529.Spec : Prop :=
  ∀ n, P14901213765398173529.a n = (A133371 n : ℚ)

end A133371

/-! ## A133371.P7458038175856349341

`13^A025581(n)*ceil(A131108(n)/2)`
-/

namespace A133371.P7458038175856349341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 : ℚ) ^ (A025581 n : ℤ) * (⌈(A131108 n : ℚ) / 2⌉ : ℚ)

end

end A133371.P7458038175856349341

namespace A133371

/-- `13^A025581(n)*ceil(A131108(n)/2)` -/
def P7458038175856349341.Spec : Prop :=
  ∀ n, P7458038175856349341.a n = (A133371 n : ℚ)

end A133371

/-! ## A133371.P624287279180588490

`13^A025581(n)*ceil(A134058(n)/2)`
-/

namespace A133371.P624287279180588490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 : ℚ) ^ (A025581 n : ℤ) * (⌈(A134058 n : ℚ) / 2⌉ : ℚ)

end

end A133371.P624287279180588490

namespace A133371

/-- `13^A025581(n)*ceil(A134058(n)/2)` -/
def P624287279180588490.Spec : Prop :=
  ∀ n, P624287279180588490.a n = (A133371 n : ℚ)

end A133371

/-! ## A133371.P3126096384400858780

`A007318(n)*A001022(A025581(n))`
-/

namespace A133371.P3126096384400858780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A001022 (A025581 n).toNat

end

end A133371.P3126096384400858780

namespace A133371

/-- `A007318(n)*A001022(A025581(n))` -/
def P3126096384400858780.Spec : Prop :=
  ∀ n, P3126096384400858780.a n = A133371 n

end A133371

/-! ## A133371.P16936915500534391934

`A123187((row(n)+1)²-(n+1))`
-/

namespace A133371.P16936915500534391934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123187 ((SequenceMachineLib.triRow n + 1) ^ 2 - (n + 1))

end

end A133371.P16936915500534391934

namespace A133371

/-- `A123187((row(n)+1)²-(n+1))` -/
def P16936915500534391934.Spec : Prop :=
  ∀ n, P16936915500534391934.a n = A133371 n

end A133371

/-!
# A133372: Semiprimes expressible as the sum of (at least two) consecutive semiprimes in at least 1 way.

The programs for A133372, there is no canonical definition to state claims against.
-/

/-! ## A133372.P4171982137405103226

`record[A179312(A135363(n+1))]`
-/

namespace A133372.P4171982137405103226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (A135363 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133372.P4171982137405103226

/-! ## A133372.P2354616015979968323

`filter[A135363(n+1), A064911(#)]`
-/

namespace A133372.P2354616015979968323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135363 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A133372.P2354616015979968323

/-! ## A133372.P1060075091599483236

`∩[A001358(n+1), A135363(n+1)]`
-/

namespace A133372.P1060075091599483236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135363 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133372.P1060075091599483236

/-! ## A133372.P6999073271254620453

`∩[A108793(n+1), A135363(n+1)]`
-/

namespace A133372.P6999073271254620453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135363 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133372.P6999073271254620453

/-! ## A133372.P3084575450339095958

`∩[A135363(n+1), A175515(n+1)]`
-/

namespace A133372.P3084575450339095958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135363 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133372.P3084575450339095958

/-!
# A133374: Difference between largest number of complexity n in the sense of A005245 and smallest number of complexity n in the sense of A005245.

The programs for A133374, there is no canonical definition to state claims against.
-/

/-! ## A133374.P11252138757321915441

`A000792(n+1)-A005520(n+1)`
-/

namespace A133374.P11252138757321915441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000792 (n + 1) - A005520 (n + 1)

end

end A133374.P11252138757321915441

/-! ## A133374.P4741952552432398255

`record[A036561(n)]-A005520(n+1)`
-/

namespace A133374.P4741952552432398255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005520 (n + 1)

end

end A133374.P4741952552432398255

/-! ## A133374.P5155454699129477377

`record[A141396(n)]-A005520(n+1)`
-/

namespace A133374.P5155454699129477377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005520 (n + 1)

end

end A133374.P5155454699129477377

/-! ## A133374.P12199737282849290606

`record[A122164(n+1)]-A005520(n+1)`
-/

namespace A133374.P12199737282849290606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005520 (n + 1)

end

end A133374.P12199737282849290606

/-! ## A133374.P16567206929383705817

`record[A155118(n+1)]-A005520(n+1)`
-/

namespace A133374.P16567206929383705817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005520 (n + 1)

end

end A133374.P16567206929383705817

/-! ## A133374.P10496729030848730977

`A064364(A034891(n+1))-A005520(n+1)`
-/

namespace A133374.P10496729030848730977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064364 (A034891 (n + 1)).toNat - A005520 (n + 1)

end

end A133374.P10496729030848730977

/-!
# A133375: Catalan numbers with digits sorted in increasing order and zeros suppressed.

The programs for A133375, there is no canonical definition to state claims against.
-/

/-! ## A133375.P5408590091096827831

`A004185((2*n)!/(n!*(n+1)!))`
-/

namespace A133375.P5408590091096827831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (SequenceMachineLib.roundAway ((Nat.factorial (2 * n) : ℚ) / (Nat.factorial n * Nat.factorial (n + 1) : ℚ))).toNat

end

end A133375.P5408590091096827831

/-! ## A133375.P14069950597638599730

`A004185(A000108(n))`
-/

namespace A133375.P14069950597638599730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (A000108 n).toNat

end

end A133375.P14069950597638599730

/-! ## A133375.P16592873186074642096

`A004185(C(2*n, n)/(n+1))`
-/

namespace A133375.P16592873186074642096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ))).toNat

end

end A133375.P16592873186074642096

/-! ## A133375.P3125193116674846150

`A180410(A004096(n))`
-/

namespace A133375.P3125193116674846150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180410 (A004096 n).toNat

end

end A133375.P3125193116674846150

/-!
# A133377: Complete list of decimal numbers that when converted to hexadecimal produce the mirror image of the original number.

The programs for A133377, there is no canonical definition to state claims against.
-/

/-! ## A133377.P9343238953260872148

`record[A133287(n+1)%A065660(n+4)]`
-/

namespace A133377.P9343238953260872148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133287 (n + 1)) (A065660 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133377.P9343238953260872148

/-! ## A133377.P17009225646431556511

`A004086(eq[n, A004086(A102489(n))])`
-/

namespace A133377.P17009225646431556511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A102489 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A133377.P17009225646431556511

/-!
# A133380: A054450 + A030111 - A000012 as infinite lower triangular matrices.

The programs for A133380, there is no canonical definition to state claims against.
-/

/-! ## A133380.P13817743570119669985

`A030111(n+1)+A054450(n)-1`
-/

namespace A133380.P13817743570119669985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030111 (n + 1) + (A054450 n - 1)

end

end A133380.P13817743570119669985

/-! ## A133380.P17511280041001605011

`A134483(A089940(n)^A264981(n+1))`
-/

namespace A133380.P17511280041001605011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134483 (SequenceMachineLib.roundAway ((A089940 n : ℚ) ^ (A264981 (n + 1) : ℤ))).toNat

end

end A133380.P17511280041001605011

/-! ## A133380.P15208381409180637393

`A001222(A036035(A089940(n)²))`
-/

namespace A133380.P15208381409180637393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A036035 (A089940 n ^ 2).toNat).toNat

end

end A133380.P15208381409180637393

/-! ## A133380.P2782245398716320899

`A089940(n)+A046080(A144443(n+2))`
-/

namespace A133380.P2782245398716320899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089940 n + A046080 (A144443 (n + 2)).toNat

end

end A133380.P2782245398716320899

/-! ## A133380.P11485072827609429512

`A174981(A213166(n+2))`
-/

namespace A133380.P11485072827609429512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174981 (A213166 (n + 2)).toNat

end

end A133380.P11485072827609429512

/-!
# A133383: 10 followed by 2n 9's.

The programs for A133383, the canonical program `A133383.P16970216351895684042` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133383 has offset 0).

The definition of A133383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133383.P11713377071672261955

`ogf((10+89x)/(1-101x+100x^2))`
-/

namespace A133383.P11713377071672261955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 89] [1, -101, 100] n

end

end A133383.P11713377071672261955

namespace A133383

/-- `ogf((10+89x)/(1-101x+100x^2))` -/
def P11713377071672261955.Spec : Prop :=
  ∀ n, P11713377071672261955.a n = A133383 n

/-- Found by the tactic `generating_function`. -/
theorem P11713377071672261955.correct : P11713377071672261955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133383, Nat.add_sub_cancel, A133383.P11713377071672261955.a, A133383.P16970216351895684042.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A133383

/-! ## A133383.P16970216351895684042

`11*10^(2*n)-1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133383

/-- `11*10^(2*n)-1` -/
def P16970216351895684042.Spec : Prop :=
  ∀ n, P16970216351895684042.a n = A133383 n

theorem P16970216351895684042.correct : P16970216351895684042.Spec := by
  intro n
  simp only [A133383]

end A133383

/-! ## A133383.P14836391676148004429

`record[11*(-10)^n-1]`
-/

namespace A133383.P14836391676148004429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (-10) ^ n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A133383.P14836391676148004429

namespace A133383

/-- `record[11*(-10)^n-1]` -/
def P14836391676148004429.Spec : Prop :=
  ∀ n, P14836391676148004429.a n = A133383 n

end A133383

/-! ## A133383.P14708118246621824170

`A198700(2*n)`
-/

namespace A133383.P14708118246621824170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198700 (2 * n)

end

end A133383.P14708118246621824170

namespace A133383

/-- `A198700(2*n)` -/
def P14708118246621824170.Spec : Prop :=
  ∀ n, P14708118246621824170.a n = A133383 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14708118246621824170.correct : P14708118246621824170.Spec := by
  sequence_tactic Tactics.offset_window_closers [A133383] [A133383.P14708118246621824170.a, A133383.P16970216351895684042.a] []

end A133383

/-! ## A133383.P5601214753161179120

`Δ[A099814(n)-n]`
-/

namespace A133383.P5601214753161179120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099814 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133383.P5601214753161179120

namespace A133383

/-- `Δ[A099814(n)-n]` -/
def P5601214753161179120.Spec : Prop :=
  ∀ n, P5601214753161179120.a n = A133383 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5601214753161179120.correct : P5601214753161179120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133383] [A133383.P5601214753161179120.f1, A133383.P5601214753161179120.a, A133383.P16970216351895684042.a] [A099814, A099814.P3149936907677339323.a]

end A133383

/-! ## A133383.P7271642583756474264

`A070199(4*n+1)`
-/

namespace A133383.P7271642583756474264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070199 (4 * n + 1)

end

end A133383.P7271642583756474264

namespace A133383

/-- `A070199(4*n+1)` -/
def P7271642583756474264.Spec : Prop :=
  ∀ n, P7271642583756474264.a n = A133383 n

end A133383

/-! ## A133383.P4739855024842671286

`Δ[A002275(2*n)-n]`
-/

namespace A133383.P4739855024842671286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133383.P4739855024842671286

namespace A133383

/-- `Δ[A002275(2*n)-n]` -/
def P4739855024842671286.Spec : Prop :=
  ∀ n, P4739855024842671286.a n = A133383 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4739855024842671286.correct : P4739855024842671286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133383] [A133383.P4739855024842671286.f1, A133383.P4739855024842671286.a, A133383.P16970216351895684042.a] [A002275, A002275.P11331712682657475845.a]

end A133383

/-! ## A133383.P16293605381535123467

`Δ[A173735(2*n)-n]`
-/

namespace A133383.P16293605381535123467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173735 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A133383.P16293605381535123467

namespace A133383

/-- `Δ[A173735(2*n)-n]` -/
def P16293605381535123467.Spec : Prop :=
  ∀ n, P16293605381535123467.a n = A133383 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16293605381535123467.correct : P16293605381535123467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133383] [A133383.P16293605381535123467.f1, A133383.P16293605381535123467.a, A133383.P16970216351895684042.a] [A173735, A173735.P15068889902444485158.a]

end A133383

/-! ## A133383.P16966099873304818557

`abs(1-A003953(2*n+1))`
-/

namespace A133383.P16966099873304818557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A003953 (2 * n + 1)|

end

end A133383.P16966099873304818557

namespace A133383

/-- `abs(1-A003953(2*n+1))` -/
def P16966099873304818557.Spec : Prop :=
  ∀ n, P16966099873304818557.a n = A133383 n

end A133383

/-! ## A133383.P8677643589412640900

`(Δ[A002276(2*n)]-2)/2`
-/

namespace A133383.P8677643589412640900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002276 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - 2 : ℚ) / 2

end

end A133383.P8677643589412640900

namespace A133383

/-- `(Δ[A002276(2*n)]-2)/2` -/
def P8677643589412640900.Spec : Prop :=
  ∀ n, P8677643589412640900.a n = (A133383 n : ℚ)

end A133383

/-!
# A133384: Numbers with n 0's between 1 and 2.

The programs for A133384, the canonical program `A133384.P8020588473771031997` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133384 has offset 0).

The definition of A133384 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A133384.P8020588473771031997

`10^(n+1)+2`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133384

/-- `10^(n+1)+2` -/
def P8020588473771031997.Spec : Prop :=
  ∀ n, (P8020588473771031997.a n : ℤ) = A133384 n

theorem P8020588473771031997.correct : P8020588473771031997.Spec := by
  intro n
  simp only [A133384]

end A133384

/-! ## A133384.P14463484096677838536

`ogf((12-30x)/(1-11x+10x^2))`
-/

namespace A133384.P14463484096677838536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -30] [1, -11, 10] n

end

end A133384.P14463484096677838536

namespace A133384

/-- `ogf((12-30x)/(1-11x+10x^2))` -/
def P14463484096677838536.Spec : Prop :=
  ∀ n, P14463484096677838536.a n = A133384 n

/-- Found by the tactic `generating_function`. -/
theorem P14463484096677838536.correct : P14463484096677838536.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133384, Nat.add_sub_cancel, A133384.P14463484096677838536.a, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133384

/-! ## A133384.P8060809921713376611

`11*a(n-1)-10*a(n-2)` with `a(0)=12, a(1)=102`
-/

namespace A133384.P8060809921713376611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 102] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A133384.P8060809921713376611

namespace A133384

/-- `11*a(n-1)-10*a(n-2)` -/
def P8060809921713376611.Spec : Prop :=
  ∀ n, P8060809921713376611.a n = A133384 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8060809921713376611.correct : P8060809921713376611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A133384, Nat.add_sub_cancel, A133384.P8060809921713376611.a, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A133384, Nat.add_sub_cancel, A133384.P8060809921713376611.a, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A133384

/-! ## A133384.P5433844660104067862

`6*A126109(n)`
-/

namespace A133384.P5433844660104067862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A126109 n

end

end A133384.P5433844660104067862

namespace A133384

/-- `6*A126109(n)` -/
def P5433844660104067862.Spec : Prop :=
  ∀ n, P5433844660104067862.a n = A133384 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5433844660104067862.correct : P5433844660104067862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133384] [A133384.P5433844660104067862.a, A133384.P8020588473771031997.a] [A126109, A126109.P10452884679083135415.a]

end A133384

/-! ## A133384.P8362387103035783806

`abs(xor(10*10^n, -2))`
-/

namespace A133384.P8362387103035783806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (10 * 10 ^ n : ℤ) (-2)|

end

end A133384.P8362387103035783806

namespace A133384

/-- `abs(xor(10*10^n, -2))` -/
def P8362387103035783806.Spec : Prop :=
  ∀ n, P8362387103035783806.a n = A133384 n

end A133384

/-! ## A133384.P17967724551027115091

`10*a(n-1)-18` with `a(0)=12`
-/

namespace A133384.P17967724551027115091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12] fun n a =>
  10 * a (n - 1) - 18

end

end A133384.P17967724551027115091

namespace A133384

/-- `10*a(n-1)-18` -/
def P17967724551027115091.Spec : Prop :=
  ∀ n, P17967724551027115091.a n = A133384 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17967724551027115091.correct : P17967724551027115091.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A133384, Nat.add_sub_cancel, A133384.P17967724551027115091.a, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A133384, Nat.add_sub_cancel, A133384.P17967724551027115091.a, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A133384

/-! ## A133384.P18314218449373423845

`ceil(or(3, 20*10^n)/2)`
-/

namespace A133384.P18314218449373423845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 3 (20 * 10 ^ n) : ℚ) / 2⌉

end

end A133384.P18314218449373423845

namespace A133384

/-- `ceil(or(3, 20*10^n)/2)` -/
def P18314218449373423845.Spec : Prop :=
  ∀ n, P18314218449373423845.a n = A133384 n

end A133384

/-! ## A133384.P17483368924540671126

`2*A199685(n)`
-/

namespace A133384.P17483368924540671126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199685 n

end

end A133384.P17483368924540671126

namespace A133384

/-- `2*A199685(n)` -/
def P17483368924540671126.Spec : Prop :=
  ∀ n, P17483368924540671126.a n = A133384 n

/-- Found by the tactic `unfold_references`. -/
theorem P17483368924540671126.correct : P17483368924540671126.Spec := by
  intro n
  simp only [A133384, Nat.add_sub_cancel, A133384.P17483368924540671126.a, A133384.P8020588473771031997.a, A199685, A199685.P3198493407434743827.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A133384

/-! ## A133384.P6561119632305517136

`3*A093137(n+1)`
-/

namespace A133384.P6561119632305517136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A093137 (n + 1)

end

end A133384.P6561119632305517136

namespace A133384

/-- `3*A093137(n+1)` -/
def P6561119632305517136.Spec : Prop :=
  ∀ n, P6561119632305517136.a n = A133384 n

end A133384

/-! ## A133384.P2985927569740262390

`A098752(3*(n+1))`
-/

namespace A133384.P2985927569740262390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098752 (3 * (n + 1))

end

end A133384.P2985927569740262390

namespace A133384

/-- `A098752(3*(n+1))` -/
def P2985927569740262390.Spec : Prop :=
  ∀ n, P2985927569740262390.a n = A133384 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2985927569740262390.correct : P2985927569740262390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A133384] [A133384.P2985927569740262390.a, A133384.P8020588473771031997.a] [A098752, A098752.P6539240489071252640.a]

end A133384

/-!
# A133385: Number of permutations of n elements divided by the number of (binary) heaps on n+1 elements.

The programs for A133385, there is no canonical definition to state claims against.
-/

/-! ## A133385.P17859617143426463608

`A132862(n+1)/(n+1)`
-/

namespace A133385.P17859617143426463608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132862 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A133385.P17859617143426463608

/-! ## A133385.P5648902342218952424

`A000142(n)/A056971(n+1)`
-/

namespace A133385.P5648902342218952424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A056971 (n + 1) : ℚ)

end

end A133385.P5648902342218952424

/-! ## A133385.P9909285685270344313

`A132862(A277267(n+1))*A132862(A279521(n+1))`
-/

namespace A133385.P9909285685270344313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132862 (A277267 (n + 1)).toNat * A132862 (A279521 (n + 1)).toNat

end

end A133385.P9909285685270344313

/-! ## A133385.P10138897055518321329

`A273730(∑[n+2]-1)`
-/

namespace A133385.P10138897055518321329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273730 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A133385.P10138897055518321329

/-! ## A133385.P15776309394395034073

`A000142(n)/A306343(A000124(n))`
-/

namespace A133385.P15776309394395034073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A306343 (A000124 n).toNat : ℚ)

end

end A133385.P15776309394395034073

/-!
# A133386: Number of forests of labeled rooted trees with n nodes, containing exactly 2 trees of height one, all others having height zero.

The programs for A133386, the canonical program `A133386.P6930243779866747404` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133386 has offset 0).

The definition of A133386 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133386.P16803460455454972148

`C(n, 2)*(3^(n-2)-2^(n-1)+1)`
-/

namespace A133386.P16803460455454972148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) * ((3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1)

end

end A133386.P16803460455454972148

namespace A133386

/-- `C(n, 2)*(3^(n-2)-2^(n-1)+1)` -/
def P16803460455454972148.Spec : Prop :=
  ∀ n, P16803460455454972148.a n = (A133386 n : ℚ)

end A133386

/-! ## A133386.P6930243779866747404

`(n²-n)*A000392(abs(1-n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A133386

/-- `(n²-n)*A000392(abs(1-n))` -/
def P6930243779866747404.Spec : Prop :=
  ∀ n, P6930243779866747404.a n = A133386 n

theorem P6930243779866747404.correct : P6930243779866747404.Spec := by
  intro n
  simp only [A133386]

end A133386

/-! ## A133386.P10293683870992978605

`A004275(n)/12*A052761(n)`
-/

namespace A133386.P10293683870992978605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004275 n : ℚ) / 12 * (A052761 n : ℚ)

end

end A133386.P10293683870992978605

namespace A133386

/-- `A004275(n)/12*A052761(n)` -/
def P10293683870992978605.Spec : Prop :=
  ∀ n, P10293683870992978605.a n = (A133386 n : ℚ)

end A133386

/-! ## A133386.P4422910305223094587

`(A052777(n)+A052760(n))/2`
-/

namespace A133386.P4422910305223094587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052777 n + A052760 n : ℚ) / 2

end

end A133386.P4422910305223094587

namespace A133386

/-- `(A052777(n)+A052760(n))/2` -/
def P4422910305223094587.Spec : Prop :=
  ∀ n, P4422910305223094587.a n = (A133386 n : ℚ)

end A133386

/-!
# A133387: Greatest prime p such that 6*n-p is prime.

The programs for A133387, there is no canonical definition to state claims against.
-/

/-! ## A133387.P17460437966578829568

`A020482(3*(1+n))`
-/

namespace A133387.P17460437966578829568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (3 * (1 + n))

end

end A133387.P17460437966578829568

/-! ## A133387.P8803239892560836653

`6*(n+1)-A020481(3*(n+1))`
-/

namespace A133387.P8803239892560836653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * (n + 1) : ℤ) - A020481 (3 * (n + 1))

end

end A133387.P8803239892560836653

/-! ## A133387.P13965613747012253284

`6*(n+1)-A002373(3*(n+1))`
-/

namespace A133387.P13965613747012253284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * (n + 1) : ℤ) - A002373 (3 * (n + 1))

end

end A133387.P13965613747012253284

/-! ## A133387.P7387067827849114374

`A047949(3*(n+1))+3*(n+1)`
-/

namespace A133387.P7387067827849114374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047949 (3 * (n + 1)) + (3 * (n + 1) : ℤ)

end

end A133387.P7387067827849114374

/-! ## A133387.P8307553812798666083

`A000040(A377972(3*(n+1)))`
-/

namespace A133387.P8307553812798666083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A377972 (3 * (n + 1))).toNat

end

end A133387.P8307553812798666083

/-! ## A133387.P4193797021456523018

`A272476(A159482(3*(n+1)))`
-/

namespace A133387.P4193797021456523018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272476 (A159482 (3 * (n + 1))).toNat

end

end A133387.P4193797021456523018

/-! ## A133387.P17692243646943971349

`A210957(A005843(3*n+2)+1)`
-/

namespace A133387.P17692243646943971349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210957 (A005843 (3 * n + 2) + 1).toNat

end

end A133387.P17692243646943971349

/-! ## A133387.P4017220993307252364

`A357980(A031380(n+1))`
-/

namespace A133387.P4017220993307252364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357980 (A031380 (n + 1)).toNat

end

end A133387.P4017220993307252364

/-! ## A133387.P13227737593439097079

`A139421(6*n+3)`
-/

namespace A133387.P13227737593439097079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139421 (6 * n + 3)

end

end A133387.P13227737593439097079

/-!
# A133388: Largest integer m such that n-m^2 is a square, or 0 if no such m exists.

The programs for A133388, there is no canonical definition to state claims against.
-/

/-! ## A133388.P5178128635954845013

`A000007(A070176(1+n))*A262689(n+1)`
-/

namespace A133388.P5178128635954845013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A070176 (1 + n)).toNat * A262689 (n + 1)

end

end A133388.P5178128635954845013

/-! ## A133388.P10415688647036878622

`A262689((n+1)*A010052(A262678(n+1)))`
-/

namespace A133388.P10415688647036878622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 ((n + 1 : ℤ) * A010052 (A262678 (n + 1)).toNat).toNat

end

end A133388.P10415688647036878622

/-! ## A133388.P6485873170615148562

`A010052(n-A255131(n+1))*A262689(n+1)`
-/

namespace A133388.P6485873170615148562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n : ℤ) - A255131 (n + 1)).toNat * A262689 (n + 1)

end

end A133388.P6485873170615148562

/-! ## A133388.P11786981041895198346

`A010052(n+1-A262690(n+1))*A262689(n+1)`
-/

namespace A133388.P11786981041895198346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n + 1 : ℤ) - A262690 (n + 1)).toNat * A262689 (n + 1)

end

end A133388.P11786981041895198346

/-! ## A133388.P4556909665028396441

`A010052(n+1-A262690(n+1))*A064876(n+1)`
-/

namespace A133388.P4556909665028396441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n + 1 : ℤ) - A262690 (n + 1)).toNat * A064876 (n + 1)

end

end A133388.P4556909665028396441

/-! ## A133388.P511825975324170346

`A305575(A057655(n)%A057655(n+1))`
-/

namespace A133388.P511825975324170346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305575 (Int.tmod (A057655 n) (A057655 (n + 1))).toNat

end

end A133388.P511825975324170346

/-!
# A133390: Period 18: repeat 1, 4, 7, 2, 2, 5, 4, 1, 1, 8, 5, 2, 7, 7, 4, 5, 8, 8.

The programs for A133390, the canonical program `A133390.P13873933597956992550` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133390 has offset 0).

The definition of A133390 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133390.P13873933597956992550

`dr(2^n+a(n-1)-a(n-2))` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133390

/-- `dr(2^n+a(n-1)-a(n-2))` -/
def P13873933597956992550.Spec : Prop :=
  ∀ n, (P13873933597956992550.a n : ℤ) = A133390 n

theorem P13873933597956992550.correct : P13873933597956992550.Spec := by
  intro n
  simp only [A133390]

end A133390

/-!
# A133391: Sum of the squares of primes < 10^n.

The programs for A133391, there is no canonical definition to state claims against.
-/

/-! ## A133391.P11171176146259287460

`A024525(A006880(n))-1`
-/

namespace A133391.P11171176146259287460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 (A006880 n).toNat - 1

end

end A133391.P11171176146259287460

/-!
# A133394: a(n)=a(n-2)+a(n-5).

The programs for A133394, the canonical program `A133394.P7347904778068547797` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133394 has offset 1).

The definition of A133394 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)+a(n-5)` (program `A133394.P7347904778068547797`, by `A133394.P7347904778068547797.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A133394.P9962856083497366057

`ogf((2x+5x^4)/(1-x^2-x^5))`
-/

namespace A133394.P9962856083497366057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 0, 0, 5] [1, 0, -1, 0, 0, -1] n

end

end A133394.P9962856083497366057

namespace A133394

/-- `ogf((2x+5x^4)/(1-x^2-x^5))` -/
def P9962856083497366057.Spec : Prop :=
  ∀ n, P9962856083497366057.a n = A133394 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9962856083497366057.correct : P9962856083497366057.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A133394, Nat.add_sub_cancel, A133394.P9962856083497366057.a, A133394.P7347904778068547797.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A133394

/-! ## A133394.P7347904778068547797

`a(n-2)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=0, a(3)=2, a(4)=5`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133394

/-- `a(n-2)+a(n-5)` -/
def P7347904778068547797.Spec : Prop :=
  ∀ n, (P7347904778068547797.a n : ℤ) = A133394 (n + 1)

theorem P7347904778068547797.correct : P7347904778068547797.Spec := by
  intro n
  simp only [A133394, Nat.add_sub_cancel]

end A133394

/-! ## A133394.P5422570013801445284

`(1-char[2])*A007387(n+1)`
-/

namespace A133394.P5422570013801445284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A007387 (n + 1)

end

end A133394.P5422570013801445284

namespace A133394

/-- `(1-char[2])*A007387(n+1)` -/
def P5422570013801445284.Spec : Prop :=
  ∀ n, P5422570013801445284.a n = A133394 (n + 1)

end A133394

/-! ## A133394.P2414960644188886544

`A007387(n+1)*A267936(n)`
-/

namespace A133394.P2414960644188886544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007387 (n + 1) * A267936 n

end

end A133394.P2414960644188886544

namespace A133394

/-- `A007387(n+1)*A267936(n)` -/
def P2414960644188886544.Spec : Prop :=
  ∀ n, P2414960644188886544.a n = A133394 (n + 1)

end A133394

/-! ## A133394.P1922146081219578625

`lcm(A007387(n+1), A171905(n+1))`
-/

namespace A133394.P1922146081219578625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007387 (n + 1)) (A171905 (n + 1))

end

end A133394.P1922146081219578625

namespace A133394

/-- `lcm(A007387(n+1), A171905(n+1))` -/
def P1922146081219578625.Spec : Prop :=
  ∀ n, (P1922146081219578625.a n : ℤ) = A133394 (n + 1)

end A133394

/-! ## A133394.P9133850115668591739

`A007387(n+1)%A001588(n)`
-/

namespace A133394.P9133850115668591739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007387 (n + 1)) (A001588 n)

end

end A133394.P9133850115668591739

namespace A133394

/-- `A007387(n+1)%A001588(n)` -/
def P9133850115668591739.Spec : Prop :=
  ∀ n, P9133850115668591739.a n = A133394 (n + 1)

end A133394

/-! ## A133394.P11435650146644114529

`and(A007387(n+1), A233868(n+1))`
-/

namespace A133394.P11435650146644114529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007387 (n + 1)) (A233868 (n + 1))

end

end A133394.P11435650146644114529

namespace A133394

/-- `and(A007387(n+1), A233868(n+1))` -/
def P11435650146644114529.Spec : Prop :=
  ∀ n, P11435650146644114529.a n = A133394 (n + 1)

end A133394

/-!
# A133395: Terms in A061725 that are of form 3*prime.

The programs for A133395, there is no canonical definition to state claims against.
-/

/-! ## A133395.P314560253149285291

`3*A289135(1+n)`
-/

namespace A133395.P314560253149285291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A289135 (1 + n)

end

end A133395.P314560253149285291

/-! ## A133395.P14471833076578873703

`lcm(3, A289135(n+1))`
-/

namespace A133395.P14471833076578873703
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A289135 (n + 1))

end

end A133395.P14471833076578873703

/-! ## A133395.P3644019189014017317

`p?[A240878(n+1)]²+2`
-/

namespace A133395.P3644019189014017317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 2

end

end A133395.P3644019189014017317

/-! ## A133395.P16703123318003440939

`A109953(1+n)²+2`
-/

namespace A133395.P16703123318003440939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109953 (1 + n) ^ 2 + 2

end

end A133395.P16703123318003440939

/-! ## A133395.P2363405838134958815

`p?[A242330(n+1)]²+2`
-/

namespace A133395.P2363405838134958815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 2

end

end A133395.P2363405838134958815

/-! ## A133395.P7625074104076008118

`∩[A061725(n+1), A360739(n+1)]`
-/

namespace A133395.P7625074104076008118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061725 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360739 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A133395.P7625074104076008118

/-! ## A133395.P17015929202457055869

`A007433(A109953(n+1))`
-/

namespace A133395.P17015929202457055869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007433 (A109953 (n + 1)).toNat

end

end A133395.P17015929202457055869

/-! ## A133395.P3044230852544953838

`3*p?[floor(A000040(n+1)²/3)+1]`
-/

namespace A133395.P3044230852544953838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) ^ 2 : ℚ) / 3⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A133395.P3044230852544953838

/-!
# A133397: Triangular array read by rows: T(n, k) = prime(n+1)^k * prime(n)^(k*(k-1)/2) with T(0,0) = 1.

The programs for A133397, there is no canonical definition to state claims against.
-/

/-! ## A133397.P17595722937106658412

`gcd(A003961(A066117(n+1)), A324582(n+1))`
-/

namespace A133397.P17595722937106658412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003961 (A066117 (n + 1)).toNat) (A324582 (n + 1))

end

end A133397.P17595722937106658412

/-!
# A133398: Numbers that are not Mersenne primes.

The programs for A133398, the canonical program `A133398.P951665675247070021` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A133398 has offset 1).

The definition of A133398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9994 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A133398.P4648511734484552857

`comp[A000668(n+1)-1]+1`
-/

namespace A133398.P4648511734484552857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A133398.P4648511734484552857

namespace A133398

/-- `comp[A000668(n+1)-1]+1` -/
def P4648511734484552857.Spec : Prop :=
  ∀ n, (P4648511734484552857.a n : ℤ) = A133398 (n + 1)

end A133398

/-! ## A133398.P951665675247070021

`∑[runs[∑{d}[n+1, #]-∑[n]]]`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A133398

/-- `∑[runs[∑{d}[n+1, #]-∑[n]]]` -/
def P951665675247070021.Spec : Prop :=
  ∀ n, (P951665675247070021.a n : ℤ) = A133398 (n + 1)

theorem P951665675247070021.correct : P951665675247070021.Spec := by
  intro n
  simp only [A133398, Nat.add_sub_cancel]

end A133398

/-! ## A133398.P2259534158155503458

`∑[runs[A109386(n+1)]]`
-/

namespace A133398.P2259534158155503458
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109386 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133398.P2259534158155503458

namespace A133398

/-- `∑[runs[A109386(n+1)]]` -/
def P2259534158155503458.Spec : Prop :=
  ∀ n, (P2259534158155503458.a n : ℤ) = A133398 (n + 1)

end A133398

/-! ## A133398.P18064009968926822834

`∑[runs[A340626(n+1)]]`
-/

namespace A133398.P18064009968926822834
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340626 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133398.P18064009968926822834

namespace A133398

/-- `∑[runs[A340626(n+1)]]` -/
def P18064009968926822834.Spec : Prop :=
  ∀ n, (P18064009968926822834.a n : ℤ) = A133398 (n + 1)

end A133398

/-! ## A133398.P8589790330597987551

`comp[A003817(Δ[A027375(n)])]`
-/

namespace A133398.P8589790330597987551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027375 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 (f2 (n + 1) - f2 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A133398.P8589790330597987551

namespace A133398

/-- `comp[A003817(Δ[A027375(n)])]` -/
def P8589790330597987551.Spec : Prop :=
  ∀ n, (P8589790330597987551.a n : ℤ) = A133398 (n + 1)

end A133398

/-! ## A133398.P15470937393029859150

`∑[runs[A333823(n+1)²]]`
-/

namespace A133398.P15470937393029859150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333823 (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A133398.P15470937393029859150

namespace A133398

/-- `∑[runs[A333823(n+1)²]]` -/
def P15470937393029859150.Spec : Prop :=
  ∀ n, (P15470937393029859150.a n : ℤ) = A133398 (n + 1)

end A133398

/-!
# A133399: Triangle T(n,k) = number of forests of labeled rooted trees with n nodes, containing exactly k trees of height one, all others having height zero (n>=0, 0<=k<=floor(n/2)).

The programs for A133399, there is no canonical definition to state claims against.
-/

/-! ## A133399.P15675819193871348188

`A198204(A056536(n+1))`
-/

namespace A133399.P15675819193871348188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198204 (A056536 (n + 1)).toNat

end

end A133399.P15675819193871348188

