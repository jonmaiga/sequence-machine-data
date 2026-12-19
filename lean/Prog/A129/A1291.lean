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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A129100: Triangle T, read by rows, where column n of T = column 0 of T^(2^n) for n>0, such that column 0 (A129092) equals the row sums of the prior row, starting with T(0,0)=1.

The programs for A129100, there is no canonical definition to state claims against.
-/

/-! ## A129100.P9116719765081936586

`A129104(comp[∑[n-1]])`
-/

namespace A129100.P9116719765081936586
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129104 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A129100.P9116719765081936586

/-!
# A129101: Column 1 of triangle A129100; also equals column 0 of the matrix square of A129100.

The programs for A129101, there is no canonical definition to state claims against.
-/

/-! ## A129101.P13321514299386368432

`A129100(eq[1, col(n)])`
-/

namespace A129101.P13321514299386368432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129101.P13321514299386368432

/-! ## A129101.P3374494701650478406

`A129104(∑[n+2]+2)`
-/

namespace A129101.P3374494701650478406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129104 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A129101.P3374494701650478406

/-! ## A129101.P14992738218230982035

`record[A129100(A056536(n+1))]`
-/

namespace A129101.P14992738218230982035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129101.P14992738218230982035

/-! ## A129101.P5624875542492927669

`record[A129104(A254052(n+1))]`
-/

namespace A129101.P5624875542492927669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129104 (A254052 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129101.P5624875542492927669

/-!
# A129102: Column 2 of triangle A129100; also equals column 0 of matrix power A129100^4.

The programs for A129102, there is no canonical definition to state claims against.
-/

/-! ## A129102.P8100530556959752038

`A129100(eq[2, col(n)])`
-/

namespace A129102.P8100530556959752038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129102.P8100530556959752038

/-! ## A129102.P16129886407315140251

`record[A129100(comp[A055802(n+2)])]`
-/

namespace A129102.P16129886407315140251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055802 (n + 2)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129102.P16129886407315140251

/-! ## A129102.P7972576349636356939

`A129104(A340266(n+2))`
-/

namespace A129102.P7972576349636356939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129104 (A340266 (n + 2)).toNat

end

end A129102.P7972576349636356939

/-!
# A129103: Column 3 of triangle A129100; also equals column 0 of matrix power A129100^8.

The programs for A129103, there is no canonical definition to state claims against.
-/

/-! ## A129103.P17717952273578243942

`A129100(eq[3, col(n)])`
-/

namespace A129103.P17717952273578243942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129103.P17717952273578243942

/-!
# A129104: Triangle T, read by rows, where row n (shifted left) of T equals row 0 of matrix power T^n for n>=0.

The programs for A129104, there is no canonical definition to state claims against.
-/

/-! ## A129104.P6068191824855662276

`A129100((2*n+1)%A181133(n+1))`
-/

namespace A129104.P6068191824855662276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129100 (Int.tmod (2 * n + 1 : ℤ) (A181133 (n + 1))).toNat

end

end A129104.P6068191824855662276

/-!
# A129107: Decimal expansion of 42223444 = 84446888/2 (see A129106).

The programs for A129107, the canonical program `A129107.P3763966122809766517` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129107 has offset 8).

The definition of A129107 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129107.P3763966122809766517

`a(n-1)` with `a(0)=4, a(1)=2, a(2)=2, a(3)=2, a(4)=3, a(5)=4, a(6)=4, a(7)=4, a(8)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129107

/-- `a(n-1)` -/
def P3763966122809766517.Spec : Prop :=
  ∀ n, (P3763966122809766517.a n : ℤ) = A129107 (n + 8)

theorem P3763966122809766517.correct : P3763966122809766517.Spec := by
  intro n
  simp only [A129107, Nat.add_sub_cancel]

end A129107

/-!
# A129108: a(0)=1; a(n) is the smallest positive integer such that lcm(a(n-1), a(n)) = n!.

The programs for A129108, there is no canonical definition to state claims against.
-/

/-! ## A129108.P3420905276357777573

`gcd(A000584(A006882(n)), A053556(n))`
-/

namespace A129108.P3420905276357777573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000584 (A006882 n).toNat) (A053556 n)

end

end A129108.P3420905276357777573

/-! ## A129108.P13433581394411682494

`gcd(A006882(n)², A103360(∑[n]))`
-/

namespace A129108.P13433581394411682494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006882 n ^ 2) (A103360 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A129108.P13433581394411682494

/-! ## A129108.P4574264922685249582

`gcd(A186442(n+1)!, A317279(n))`
-/

namespace A129108.P4574264922685249582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A186442 (n + 1)).toNat : ℤ) (A317279 n)

end

end A129108.P4574264922685249582

/-! ## A129108.P10310599840081078909

`gcd(A002378(A053556(n)), A184877(n))`
-/

namespace A129108.P10310599840081078909
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002378 (A053556 n).toNat) (A184877 n)

end

end A129108.P10310599840081078909

/-! ## A129108.P8532300471403775745

`A184877(A186442(n+1))/A135354(n)`
-/

namespace A129108.P8532300471403775745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A184877 (A186442 (n + 1)).toNat : ℚ) / (A135354 n : ℚ)

end

end A129108.P8532300471403775745

/-!
# A129109: Sums of three consecutive hexagonal numbers.

The programs for A129109, the canonical program `A129109.P16517626062351711443` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129109 has offset 0).

The definition of A129109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129109.P12008300529251793972

`ogf((7+x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A129109.P12008300529251793972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 1, 4] [1, -3, 3, -1] n

end

end A129109.P12008300529251793972

namespace A129109

/-- `ogf((7+x+4x^2)/(1-3x+3x^2-x^3))` -/
def P12008300529251793972.Spec : Prop :=
  ∀ n, P12008300529251793972.a n = A129109 n

/-- Found by the tactic `generating_function`. -/
theorem P12008300529251793972.correct : P12008300529251793972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129109, Nat.add_sub_cancel, A129109.P12008300529251793972.a, A129109.P16517626062351711443.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A129109

/-! ## A129109.P16517626062351711443

`6*n²+9*n+7`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129109

/-- `6*n²+9*n+7` -/
def P16517626062351711443.Spec : Prop :=
  ∀ n, (P16517626062351711443.a n : ℤ) = A129109 n

theorem P16517626062351711443.correct : P16517626062351711443.Spec := by
  intro n
  simp only [A129109]

end A129109

/-! ## A129109.P18445768002294624257

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=7, a(1)=22, a(2)=49`
-/

namespace A129109.P18445768002294624257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 22, 49] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A129109.P18445768002294624257

namespace A129109

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P18445768002294624257.Spec : Prop :=
  ∀ n, P18445768002294624257.a n = A129109 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18445768002294624257.correct : P18445768002294624257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A129109, Nat.add_sub_cancel, A129109.P18445768002294624257.a, A129109.P16517626062351711443.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A129109, Nat.add_sub_cancel, A129109.P18445768002294624257.a, A129109.P16517626062351711443.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A129109

/-! ## A129109.P17522399868058643631

`∑[or(3, 12*n)]+4`
-/

namespace A129109.P17522399868058643631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (12 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A129109.P17522399868058643631

namespace A129109

/-- `∑[or(3, 12*n)]+4` -/
def P17522399868058643631.Spec : Prop :=
  ∀ n, (P17522399868058643631.a n : ℤ) = A129109 n

end A129109

/-! ## A129109.P11945109881556608295

`∑[xor(3, 12*n)]+4`
-/

namespace A129109.P11945109881556608295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (12 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A129109.P11945109881556608295

namespace A129109

/-- `∑[xor(3, 12*n)]+4` -/
def P11945109881556608295.Spec : Prop :=
  ∀ n, (P11945109881556608295.a n : ℤ) = A129109 n

end A129109

/-! ## A129109.P16491923124762696296

`∑[a(n-1)+12]` with `a(0)=7, a(1)=15`
-/

namespace A129109.P16491923124762696296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 15] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129109.P16491923124762696296

namespace A129109

/-- `∑[a(n-1)+12]` -/
def P16491923124762696296.Spec : Prop :=
  ∀ n, (P16491923124762696296.a n : ℤ) = A129109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16491923124762696296.correct : P16491923124762696296.Spec := by
  sequence_tactic Tactics.keepers_merged [A129109] [A129109.P16491923124762696296.f1, A129109.P16491923124762696296.a, A129109.P16517626062351711443.a] []

end A129109

/-! ## A129109.P13704729400532363401

`∑[ogf((7+x+4x^2)/(1-2x+x^2))]`
-/

namespace A129109.P13704729400532363401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 1, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129109.P13704729400532363401

namespace A129109

/-- `∑[ogf((7+x+4x^2)/(1-2x+x^2))]` -/
def P13704729400532363401.Spec : Prop :=
  ∀ n, P13704729400532363401.a n = A129109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13704729400532363401.correct : P13704729400532363401.Spec := by
  sequence_tactic Tactics.keepers_merged [A129109] [A129109.P13704729400532363401.f1, A129109.P13704729400532363401.a, A129109.P16517626062351711443.a] []

end A129109

/-! ## A129109.P8860257762430145052

`ceil(C(6*n, 2)/3+10*n+7)`
-/

namespace A129109.P8860257762430145052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (6 * n) 2 : ℚ) / 3 + (10 * n + 7 : ℚ)⌉

end

end A129109.P8860257762430145052

namespace A129109

/-- `ceil(C(6*n, 2)/3+10*n+7)` -/
def P8860257762430145052.Spec : Prop :=
  ∀ n, P8860257762430145052.a n = A129109 n

end A129109

/-! ## A129109.P10292128931013000352

`abs(Δ[xor(2, 4*n*C(n+1, 2))]+3-n)`
-/

namespace A129109.P10292128931013000352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n * Nat.choose (n + 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ) + 3 - (n : ℤ)|

end

end A129109.P10292128931013000352

namespace A129109

/-- `abs(Δ[xor(2, 4*n*C(n+1, 2))]+3-n)` -/
def P10292128931013000352.Spec : Prop :=
  ∀ n, P10292128931013000352.a n = A129109 n

end A129109

/-! ## A129109.P14657704786544320030

`abs((3*n+2)*and(2*(n+1), -2)+3-n)`
-/

namespace A129109.P14657704786544320030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n + 2 : ℤ) * Int.land (2 * (n + 1) : ℤ) (-2) + 3 - (n : ℤ)|

end

end A129109.P14657704786544320030

namespace A129109

/-- `abs((3*n+2)*and(2*(n+1), -2)+3-n)` -/
def P14657704786544320030.Spec : Prop :=
  ∀ n, P14657704786544320030.a n = A129109 n

end A129109

/-! ## A129109.P17659901831509426067

`∑[or(1, A316320(n+1))]`
-/

namespace A129109.P17659901831509426067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A316320 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129109.P17659901831509426067

namespace A129109

/-- `∑[or(1, A316320(n+1))]` -/
def P17659901831509426067.Spec : Prop :=
  ∀ n, P17659901831509426067.a n = A129109 n

end A129109

/-! ## A129109.P14563551297724099478

`Δ[(4*n-1)*A000124(n)]`
-/

namespace A129109.P14563551297724099478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n : ℤ) - 1) * A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129109.P14563551297724099478

namespace A129109

/-- `Δ[(4*n-1)*A000124(n)]` -/
def P14563551297724099478.Spec : Prop :=
  ∀ n, P14563551297724099478.a n = A129109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14563551297724099478.correct : P14563551297724099478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129109] [A129109.P14563551297724099478.f1, A129109.P14563551297724099478.a, A129109.P16517626062351711443.a] [A000124, A000124.P675563980313077261.a]

end A129109

/-! ## A129109.P4131276147254440899

`Δ[A100175(n+1)+3*C(n, 3)]`
-/

namespace A129109.P4131276147254440899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100175 (n + 1) + (3 * Nat.choose n 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129109.P4131276147254440899

namespace A129109

/-- `Δ[A100175(n+1)+3*C(n, 3)]` -/
def P4131276147254440899.Spec : Prop :=
  ∀ n, P4131276147254440899.a n = A129109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4131276147254440899.correct : P4131276147254440899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129109] [A129109.P4131276147254440899.f1, A129109.P4131276147254440899.a, A129109.P16517626062351711443.a] [A100175, A100175.P7516576353575271630.a]

end A129109

/-! ## A129109.P3492804424073826378

`Δ[A051895(n)-A051890(n)]`
-/

namespace A129109.P3492804424073826378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051895 n - A051890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129109.P3492804424073826378

namespace A129109

/-- `Δ[A051895(n)-A051890(n)]` -/
def P3492804424073826378.Spec : Prop :=
  ∀ n, P3492804424073826378.a n = A129109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3492804424073826378.correct : P3492804424073826378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129109] [A129109.P3492804424073826378.f1, A129109.P3492804424073826378.a, A129109.P16517626062351711443.a] [A051890, A051890.P17202989188408252135.a, A051895, A051895.P13989922458305069876.a]

end A129109

/-! ## A129109.P1813616617039743885

`Δ[A063489(n+1)+A007290(n)]`
-/

namespace A129109.P1813616617039743885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063489 (n + 1) + A007290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129109.P1813616617039743885

namespace A129109

/-- `Δ[A063489(n+1)+A007290(n)]` -/
def P1813616617039743885.Spec : Prop :=
  ∀ n, P1813616617039743885.a n = A129109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1813616617039743885.correct : P1813616617039743885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129109] [A129109.P1813616617039743885.f1, A129109.P1813616617039743885.a, A129109.P16517626062351711443.a] [A007290, A007290.P9295456119697579818.a, A063489, A063489.P9136806150699106916.a]

end A129109

/-! ## A129109.P8344198665835208806

`∑[A016825(A008486(n))+1]`
-/

namespace A129109.P8344198665835208806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (A008486 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129109.P8344198665835208806

namespace A129109

/-- `∑[A016825(A008486(n))+1]` -/
def P8344198665835208806.Spec : Prop :=
  ∀ n, P8344198665835208806.a n = A129109 n

end A129109

/-! ## A129109.P3559646147169006278

`A130423(2*(n+1))/(2*(n+1))`
-/

namespace A129109.P3559646147169006278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130423 (2 * (n + 1)) : ℚ) / (2 * (n + 1) : ℚ)

end

end A129109.P3559646147169006278

namespace A129109

/-- `A130423(2*(n+1))/(2*(n+1))` -/
def P3559646147169006278.Spec : Prop :=
  ∀ n, P3559646147169006278.a n = (A129109 n : ℚ)

end A129109

/-! ## A129109.P9677359809980470756

`record[3*(A000217(A060819(n+1))+1)+1]`
-/

namespace A129109.P9677359809980470756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A000217 (A060819 (n + 1)).toNat + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129109.P9677359809980470756

namespace A129109

/-- `record[3*(A000217(A060819(n+1))+1)+1]` -/
def P9677359809980470756.Spec : Prop :=
  ∀ n, P9677359809980470756.a n = A129109 n

end A129109

/-! ## A129109.P8662213053255656062

`record[A153171(n)+1-n]`
-/

namespace A129109.P8662213053255656062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153171 n + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129109.P8662213053255656062

namespace A129109

/-- `record[A153171(n)+1-n]` -/
def P8662213053255656062.Spec : Prop :=
  ∀ n, P8662213053255656062.a n = A129109 n

end A129109

/-! ## A129109.P15013964453146577789

`A008752(6*(n+1))`
-/

namespace A129109.P15013964453146577789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008752 (6 * (n + 1))

end

end A129109.P15013964453146577789

namespace A129109

/-- `A008752(6*(n+1))` -/
def P15013964453146577789.Spec : Prop :=
  ∀ n, P15013964453146577789.a n = A129109 n

end A129109

/-!
# A129110: A transformation of the Catalan sequence.

The programs for A129110, the canonical program `A129110.P10021364429641887784` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129110 has offset 0).

The definition of A129110 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 344 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129110.P10021364429641887784

`1+A105523(2+n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129110

/-- `1+A105523(2+n)` -/
def P10021364429641887784.Spec : Prop :=
  ∀ n, P10021364429641887784.a n = A129110 n

theorem P10021364429641887784.correct : P10021364429641887784.Spec := by
  intro n
  simp only [A129110]

end A129110

/-! ## A129110.P5832611606442673175

`1-A090192(2+n)`
-/

namespace A129110.P5832611606442673175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A090192 (2 + n)

end

end A129110.P5832611606442673175

namespace A129110

/-- `1-A090192(2+n)` -/
def P5832611606442673175.Spec : Prop :=
  ∀ n, P5832611606442673175.a n = A129110 n

end A129110

/-! ## A129110.P14259340963662851095

`∑[-Δ[A090192(1+n)]]`
-/

namespace A129110.P14259340963662851095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129110.P14259340963662851095

namespace A129110

/-- `∑[-Δ[A090192(1+n)]]` -/
def P14259340963662851095.Spec : Prop :=
  ∀ n, P14259340963662851095.a n = A129110 n

end A129110

/-! ## A129110.P1827578597967465792

`1-A056594(n+1)*A126120(n+1)`
-/

namespace A129110.P1827578597967465792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A056594 (n + 1) * A126120 (n + 1)

end

end A129110.P1827578597967465792

namespace A129110

/-- `1-A056594(n+1)*A126120(n+1)` -/
def P1827578597967465792.Spec : Prop :=
  ∀ n, P1827578597967465792.a n = A129110 n

end A129110

/-! ## A129110.P12999514998979414246

`1-A087960(n+1)*A126120(n+1)`
-/

namespace A129110.P12999514998979414246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A087960 (n + 1) * A126120 (n + 1)

end

end A129110.P12999514998979414246

namespace A129110

/-- `1-A087960(n+1)*A126120(n+1)` -/
def P12999514998979414246.Spec : Prop :=
  ∀ n, P12999514998979414246.a n = A129110 n

end A129110

/-! ## A129110.P17576456089840255905

`(A087960(n)-A126120(n+1))*A087960(n)`
-/

namespace A129110.P17576456089840255905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A087960 n - A126120 (n + 1)) * A087960 n

end

end A129110.P17576456089840255905

namespace A129110

/-- `(A087960(n)-A126120(n+1))*A087960(n)` -/
def P17576456089840255905.Spec : Prop :=
  ∀ n, P17576456089840255905.a n = A129110 n

end A129110

/-! ## A129110.P4382277607025853769

`1-A104624(n+3)/2`
-/

namespace A129110.P4382277607025853769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (A104624 (n + 3) : ℚ) / 2

end

end A129110.P4382277607025853769

namespace A129110

/-- `1-A104624(n+3)/2` -/
def P4382277607025853769.Spec : Prop :=
  ∀ n, P4382277607025853769.a n = (A129110 n : ℚ)

end A129110

/-! ## A129110.P6708853480125906831

`1-A182122(n+3)/2`
-/

namespace A129110.P6708853480125906831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (A182122 (n + 3) : ℚ) / 2

end

end A129110.P6708853480125906831

namespace A129110

/-- `1-A182122(n+3)/2` -/
def P6708853480125906831.Spec : Prop :=
  ∀ n, P6708853480125906831.a n = (A129110 n : ℚ)

end A129110

/-! ## A129110.P15412706835653093247

`1-(A214283(n+2)+A214282(n+2))`
-/

namespace A129110.P15412706835653093247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A214283 (n + 2) + A214282 (n + 2))

end

end A129110.P15412706835653093247

namespace A129110

/-- `1-(A214283(n+2)+A214282(n+2))` -/
def P15412706835653093247.Spec : Prop :=
  ∀ n, P15412706835653093247.a n = A129110 n

end A129110

/-! ## A129110.P12523453907293558286

`A071688(n+2)+1-A071684(n+2)`
-/

namespace A129110.P12523453907293558286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071688 (n + 2) + (1 - A071684 (n + 2))

end

end A129110.P12523453907293558286

namespace A129110

/-- `A071688(n+2)+1-A071684(n+2)` -/
def P12523453907293558286.Spec : Prop :=
  ∀ n, P12523453907293558286.a n = A129110 n

end A129110

/-!
# A129111: Sums of three consecutive heptagonal numbers.

The programs for A129111, the canonical program `A129111.P1028008745553518126` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129111 has offset 0).

The definition of A129111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129111.P14129774610529445128

`ogf((8+2x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A129111.P14129774610529445128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 2, 5] [1, -3, 3, -1] n

end

end A129111.P14129774610529445128

namespace A129111

/-- `ogf((8+2x+5x^2)/(1-3x+3x^2-x^3))` -/
def P14129774610529445128.Spec : Prop :=
  ∀ n, P14129774610529445128.a n = A129111 n

/-- Found by the tactic `generating_function`. -/
theorem P14129774610529445128.correct : P14129774610529445128.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129111, Nat.add_sub_cancel, A129111.P14129774610529445128.a, A129111.P1028008745553518126.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129111

/-! ## A129111.P14338602513641853772

`3*n*(5*n+7)/2+8`
-/

namespace A129111.P14338602513641853772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n * (5 * n + 7) : ℚ) / 2 + 8

end

end A129111.P14338602513641853772

namespace A129111

/-- `3*n*(5*n+7)/2+8` -/
def P14338602513641853772.Spec : Prop :=
  ∀ n, P14338602513641853772.a n = (A129111 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14338602513641853772.correct : P14338602513641853772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A129111, Nat.add_sub_cancel, A129111.P14338602513641853772.a, A129111.P1028008745553518126.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A129111, Nat.add_sub_cancel, A129111.P14338602513641853772.a, A129111.P1028008745553518126.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A129111

/-! ## A129111.P1028008745553518126

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=8, a(1)=26, a(2)=59`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129111

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P1028008745553518126.Spec : Prop :=
  ∀ n, P1028008745553518126.a n = A129111 n

theorem P1028008745553518126.correct : P1028008745553518126.Spec := by
  intro n
  simp only [A129111]

end A129111

/-! ## A129111.P13217994457050357048

`∑[a(n-1)+15]` with `a(0)=8, a(1)=18`
-/

namespace A129111.P13217994457050357048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 18] fun n f1 =>
  f1 (n - 1) + 15

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P13217994457050357048

namespace A129111

/-- `∑[a(n-1)+15]` -/
def P13217994457050357048.Spec : Prop :=
  ∀ n, (P13217994457050357048.a n : ℤ) = A129111 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13217994457050357048.correct : P13217994457050357048.Spec := by
  sequence_tactic Tactics.keepers_merged [A129111] [A129111.P13217994457050357048.f1, A129111.P13217994457050357048.a, A129111.P1028008745553518126.a] []

end A129111

/-! ## A129111.P2276309244196693936

`∑[ogf((8+2x+5x^2)/(1-2x+x^2))]`
-/

namespace A129111.P2276309244196693936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 2, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P2276309244196693936

namespace A129111

/-- `∑[ogf((8+2x+5x^2)/(1-2x+x^2))]` -/
def P2276309244196693936.Spec : Prop :=
  ∀ n, P2276309244196693936.a n = A129111 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2276309244196693936.correct : P2276309244196693936.Spec := by
  sequence_tactic Tactics.keepers_merged [A129111] [A129111.P2276309244196693936.f1, A129111.P2276309244196693936.a, A129111.P1028008745553518126.a] []

end A129111

/-! ## A129111.P14221701119977314040

`15*n+a(n-1)+3` with `a(0)=8`
-/

namespace A129111.P14221701119977314040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  15 * n + (a (n - 1) + 3)

end

end A129111.P14221701119977314040

namespace A129111

/-- `15*n+a(n-1)+3` -/
def P14221701119977314040.Spec : Prop :=
  ∀ n, (P14221701119977314040.a n : ℤ) = A129111 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14221701119977314040.correct : P14221701119977314040.Spec := by
  sequence_tactic Tactics.keepers_merged [A129111] [A129111.P14221701119977314040.a, A129111.P1028008745553518126.a] []

end A129111

/-! ## A129111.P17253435419238591220

`Δ[A237616(n)+(n+3)²]`
-/

namespace A129111.P17253435419238591220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237616 n + ((n + 3) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129111.P17253435419238591220

namespace A129111

/-- `Δ[A237616(n)+(n+3)²]` -/
def P17253435419238591220.Spec : Prop :=
  ∀ n, P17253435419238591220.a n = A129111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17253435419238591220.correct : P17253435419238591220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129111] [A129111.P17253435419238591220.f1, A129111.P17253435419238591220.a, A129111.P1028008745553518126.a] [A237616, A237616.P9850220761186732271.a]

end A129111

/-! ## A129111.P5029031869456382638

`Δ[(5*n-2)*A000124(n)]`
-/

namespace A129111.P5029031869456382638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 * n : ℤ) - 2) * A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129111.P5029031869456382638

namespace A129111

/-- `Δ[(5*n-2)*A000124(n)]` -/
def P5029031869456382638.Spec : Prop :=
  ∀ n, P5029031869456382638.a n = A129111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5029031869456382638.correct : P5029031869456382638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129111] [A129111.P5029031869456382638.f1, A129111.P5029031869456382638.a, A129111.P1028008745553518126.a] [A000124, A000124.P675563980313077261.a]

end A129111

/-! ## A129111.P7816546304891247079

`Δ[n*(A145018(n+1)+A014105(n))]`
-/

namespace A129111.P7816546304891247079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A145018 (n + 1) + A014105 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129111.P7816546304891247079

namespace A129111

/-- `Δ[n*(A145018(n+1)+A014105(n))]` -/
def P7816546304891247079.Spec : Prop :=
  ∀ n, P7816546304891247079.a n = A129111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7816546304891247079.correct : P7816546304891247079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129111] [A129111.P7816546304891247079.f1, A129111.P7816546304891247079.a, A129111.P1028008745553518126.a] [A014105, A014105.P182524374866796289.a, A145018, A145018.P7943709918651486940.a]

end A129111

/-! ## A129111.P422849801622096508

`abs(2-(A000217(3*(n+1)+1)+Δ[A007531(n)]))`
-/

namespace A129111.P422849801622096508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A000217 (3 * (n + 1) + 1) + (f1 (n + 1) - f1 n))|

end

end A129111.P422849801622096508

namespace A129111

/-- `abs(2-(A000217(3*(n+1)+1)+Δ[A007531(n)]))` -/
def P422849801622096508.Spec : Prop :=
  ∀ n, P422849801622096508.a n = A129111 n

end A129111

/-! ## A129111.P9619315061410156345

`Δ[A004188(n)+Δ[A066375(n+1)]]`
-/

namespace A129111.P9619315061410156345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066375 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004188 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129111.P9619315061410156345

namespace A129111

/-- `Δ[A004188(n)+Δ[A066375(n+1)]]` -/
def P9619315061410156345.Spec : Prop :=
  ∀ n, P9619315061410156345.a n = A129111 n

end A129111

/-! ## A129111.P12737420774688825822

`∑[A016885(A008486(n))]`
-/

namespace A129111.P12737420774688825822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (A008486 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P12737420774688825822

namespace A129111

/-- `∑[A016885(A008486(n))]` -/
def P12737420774688825822.Spec : Prop :=
  ∀ n, P12737420774688825822.a n = A129111 n

end A129111

/-! ## A129111.P14720073315331919440

`∑[A016885(A028310(3*n))]`
-/

namespace A129111.P14720073315331919440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (A028310 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P14720073315331919440

namespace A129111

/-- `∑[A016885(A028310(3*n))]` -/
def P14720073315331919440.Spec : Prop :=
  ∀ n, P14720073315331919440.a n = A129111 n

end A129111

/-! ## A129111.P4784328887453993332

`∑[A016885(A004277(n)+n)]`
-/

namespace A129111.P4784328887453993332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (A004277 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P4784328887453993332

namespace A129111

/-- `∑[A016885(A004277(n)+n)]` -/
def P4784328887453993332.Spec : Prop :=
  ∀ n, P4784328887453993332.a n = A129111 n

end A129111

/-! ## A129111.P17808171406676077134

`∑[A016885(A008574(n)-n)]`
-/

namespace A129111.P17808171406676077134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (A008574 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P17808171406676077134

namespace A129111

/-- `∑[A016885(A008574(n)-n)]` -/
def P17808171406676077134.Spec : Prop :=
  ∀ n, P17808171406676077134.a n = A129111 n

end A129111

/-! ## A129111.P5966278862123018699

`∑[A016885(record[A080512(n+1)])]`
-/

namespace A129111.P5966278862123018699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080512 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P5966278862123018699

namespace A129111

/-- `∑[A016885(record[A080512(n+1)])]` -/
def P5966278862123018699.Spec : Prop :=
  ∀ n, P5966278862123018699.a n = A129111 n

end A129111

/-! ## A129111.P15999297563257629003

`∑[A008706(A033627(n+2))-2]`
-/

namespace A129111.P15999297563257629003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A033627 (n + 2)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P15999297563257629003

namespace A129111

/-- `∑[A008706(A033627(n+2))-2]` -/
def P15999297563257629003.Spec : Prop :=
  ∀ n, P15999297563257629003.a n = A129111 n

end A129111

/-! ## A129111.P9527517495558973160

`∑[A016873(A004277(n)+n)+1]`
-/

namespace A129111.P9527517495558973160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 (A004277 n + (n : ℤ)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P9527517495558973160

namespace A129111

/-- `∑[A016873(A004277(n)+n)+1]` -/
def P9527517495558973160.Spec : Prop :=
  ∀ n, P9527517495558973160.a n = A129111 n

end A129111

/-! ## A129111.P13412466122806946549

`∑[A016885(A028310(n)+A005843(n))]`
-/

namespace A129111.P13412466122806946549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (A028310 n + A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P13412466122806946549

namespace A129111

/-- `∑[A016885(A028310(n)+A005843(n))]` -/
def P13412466122806946549.Spec : Prop :=
  ∀ n, P13412466122806946549.a n = A129111 n

end A129111

/-! ## A129111.P5386448864004977854

`∑[A004767(A008574(n)-n)+A008574(n)-n]`
-/

namespace A129111.P5386448864004977854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 (A008574 n - (n : ℤ)).toNat + (A008574 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129111.P5386448864004977854

namespace A129111

/-- `∑[A004767(A008574(n)-n)+A008574(n)-n]` -/
def P5386448864004977854.Spec : Prop :=
  ∀ n, P5386448864004977854.a n = A129111 n

end A129111

/-!
# A129113: Expansion of x^3 / (1 - x - 5*x^2 - x^3 + x^4).

The programs for A129113, the canonical program `A129113.P7556011896060593085` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129113 has offset 0).

The definition of A129113 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x^3/(1-x-5x^2-x^3+x^4))` (program `A129113.P7556011896060593085`, by `A129113.P7556011896060593085.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129113.P7556011896060593085

`ogf(x^3/(1-x-5x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129113

/-- `ogf(x^3/(1-x-5x^2-x^3+x^4))` -/
def P7556011896060593085.Spec : Prop :=
  ∀ n, P7556011896060593085.a n = A129113 n

theorem P7556011896060593085.correct : P7556011896060593085.Spec := by
  intro n
  simp only [A129113]

end A129113

/-! ## A129113.P11894390208227809955

`a(n-1)+5*a(n-2)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A129113.P11894390208227809955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1] fun n a =>
  a (n - 1) + 5 * a (n - 2) + a (n - 3) - a (n - 4)

end

end A129113.P11894390208227809955

namespace A129113

/-- `a(n-1)+5*a(n-2)+a(n-3)-a(n-4)` -/
def P11894390208227809955.Spec : Prop :=
  ∀ n, P11894390208227809955.a n = A129113 n

/-- Found by the tactic `generating_function`. -/
theorem P11894390208227809955.correct : P11894390208227809955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129113, Nat.add_sub_cancel, A129113.P11894390208227809955.a, A129113.P7556011896060593085.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129113

/-! ## A129113.P14598797066424308423

`A238386(A238395(n+1)*A238428(n))`
-/

namespace A129113.P14598797066424308423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238386 (A238395 (n + 1) * A238428 n).toNat

end

end A129113.P14598797066424308423

namespace A129113

/-- `A238386(A238395(n+1)*A238428(n))` -/
def P14598797066424308423.Spec : Prop :=
  ∀ n, P14598797066424308423.a n = A129113 n

end A129113

/-! ## A129113.P2221823683120221357

`A085858(A035053(n)+A000045(2*n+3))`
-/

namespace A129113.P2221823683120221357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085858 (A035053 n + A000045 (2 * n + 3)).toNat

end

end A129113.P2221823683120221357

namespace A129113

/-- `A085858(A035053(n)+A000045(2*n+3))` -/
def P2221823683120221357.Spec : Prop :=
  ∀ n, P2221823683120221357.a n = A129113 n

end A129113

/-!
# A129114: Number of unrooted unlabeled connected triangular maps on a compact closed oriented surface with 2n faces (and thus 3n edges).

The programs for A129114, there is no canonical definition to state claims against.
-/

/-! ## A129114.P3451175499774325671

`record[A380626(∑[n+3])]`
-/

namespace A129114.P3451175499774325671
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380626 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129114.P3451175499774325671

/-! ## A129114.P3605076094738197732

`A380626((2*n+1)*(n+3))`
-/

namespace A129114.P3605076094738197732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380626 ((2 * n + 1) * (n + 3))

end

end A129114.P3605076094738197732

/-!
# A129115: Number of unrooted unlabeled not necessarily connected triangular maps on a compact closed oriented surface with 2n faces (and thus 3n edges).

The programs for A129115, there is no canonical definition to state claims against.
-/

/-! ## A129115.P16909758750811092754

`∑[∑[A064989(A353878(n)+1)]]`
-/

namespace A129115.P16909758750811092754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A353878 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129115.P16909758750811092754

/-!
# A129116: Multifactorial array: A(k,n) = k-tuple factorial of n, for positive n, read by ascending antidiagonals.

The programs for A129116, there is no canonical definition to state claims against.
-/

/-! ## A129116.P5856097231248474545

`A084980(n+1)/(A003056(n)+2)`
-/

namespace A129116.P5856097231248474545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084980 (n + 1) : ℚ) / (A003056 n + 2 : ℚ)

end

end A129116.P5856097231248474545

/-! ## A129116.P10415597205215465495

`A084980(n+1)/A003057(n+2)`
-/

namespace A129116.P10415597205215465495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084980 (n + 1) : ℚ) / (A003057 (n + 2) : ℚ)

end

end A129116.P10415597205215465495

/-! ## A129116.P7475846509376320240

`A084980(n+1)/sqrt(A140978(n+1))`
-/

namespace A129116.P7475846509376320240
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A084980 (n + 1) : ℝ) / Real.sqrt (A140978 (n + 1) : ℝ)

end

end A129116.P7475846509376320240

/-! ## A129116.P566702919408465716

`A084980(n+1)/log2(A098354(n+1))`
-/

namespace A129116.P566702919408465716
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A084980 (n + 1) : ℝ) / Real.logb 2 (A098354 (n + 1) : ℝ)

end

end A129116.P566702919408465716

/-! ## A129116.P8169050402819060655

`A084980(n+1)/(A014132(n+1)-n)`
-/

namespace A129116.P8169050402819060655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084980 (n + 1) : ℚ) / (A014132 (n + 1) - (n : ℤ) : ℚ)

end

end A129116.P8169050402819060655

/-! ## A129116.P4059296564348556577

`A114423(A380649(n+1))`
-/

namespace A129116.P4059296564348556577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114423 (A380649 (n + 1)).toNat

end

end A129116.P4059296564348556577

/-!
# A129118: For each permutation p of {1,2,...,n} define minabsjump(p) = min(|p(i) - i|, 1<=i<=n); a(n) is the sum of minabsjumps of all p.

The programs for A129118, there is no canonical definition to state claims against.
-/

/-! ## A129118.P4117867175933945036

`A237524(A113956(n))`
-/

namespace A129118.P4117867175933945036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237524 (A113956 n).toNat

end

end A129118.P4117867175933945036

/-! ## A129118.P2043971247436137696

`A105519(9*A000142(n+1))`
-/

namespace A129118.P2043971247436137696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105519 (9 * A000142 (n + 1)).toNat

end

end A129118.P2043971247436137696

/-!
# A129119: Numbers of the form 2*p (with p a prime number) such that p^2+4 is prime.

The programs for A129119, there is no canonical definition to state claims against.
-/

/-! ## A129119.P5398175353147870591

`2*A062324(n+1)`
-/

namespace A129119.P5398175353147870591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A062324 (n + 1)

end

end A129119.P5398175353147870591

/-! ## A129119.P12256876478127099195

`lcm(2, A062324(1+n))`
-/

namespace A129119.P12256876478127099195
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A062324 (1 + n))

end

end A129119.P12256876478127099195

/-! ## A129119.P14591762273868756030

`2*floor(sqrt(A045637(1+n)))`
-/

namespace A129119.P14591762273868756030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.sqrt (A045637 (1 + n))

end

end A129119.P14591762273868756030

/-! ## A129119.P1640269315486717044

`2*sqrt(A045637(n+1)-4)`
-/

namespace A129119.P1640269315486717044
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A045637 (n + 1) - 4 : ℝ)

end

end A129119.P1640269315486717044

/-! ## A129119.P8485203062727789445

`A062324(A000027(n+1))+A062324(n+1)`
-/

namespace A129119.P8485203062727789445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062324 (A000027 (n + 1)).toNat + A062324 (n + 1)

end

end A129119.P8485203062727789445

/-! ## A129119.P11365407637038741150

`2*p?[A007591(n+1)]`
-/

namespace A129119.P11365407637038741150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129119.P11365407637038741150

/-! ## A129119.P4674205304553827434

`2*p?[A089747(n+1)-1]`
-/

namespace A129119.P4674205304553827434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089747 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129119.P4674205304553827434

/-! ## A129119.P6534969272189521706

`2*p?[floor(sqrt(A005473(n+2)))]`
-/

namespace A129119.P6534969272189521706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A005473 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129119.P6534969272189521706

/-! ## A129119.P14998823000453359959

`2*∩[A007591(n+1), A042993(n+1)]`
-/

namespace A129119.P14998823000453359959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P14998823000453359959

/-! ## A129119.P3888659814880587233

`2*∩[A007591(n+1), A042986(n+1)]`
-/

namespace A129119.P3888659814880587233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P3888659814880587233

/-! ## A129119.P6352814033739034897

`2*∩[A007591(n+1), A042991(n+1)]`
-/

namespace A129119.P6352814033739034897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P6352814033739034897

/-! ## A129119.P5250130655683361572

`2*∩[A007591(n+1), A040161(n+1)]`
-/

namespace A129119.P5250130655683361572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P5250130655683361572

/-! ## A129119.P4552807163364184527

`2*∩[A007591(n+1), A040169(n+1)]`
-/

namespace A129119.P4552807163364184527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P4552807163364184527

/-! ## A129119.P2285294835050357372

`2*∩[A007591(n+1), A040179(n+1)]`
-/

namespace A129119.P2285294835050357372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P2285294835050357372

/-! ## A129119.P14830300466343538519

`2*∩[A007591(n+1), A040970(n+1)]`
-/

namespace A129119.P14830300466343538519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P14830300466343538519

/-! ## A129119.P7696443779646355154

`2*∩[A007591(n+1), A040972(n+1)]`
-/

namespace A129119.P7696443779646355154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P7696443779646355154

/-! ## A129119.P5166773958276554348

`2*∩[A007591(n+1), A040986(n+1)]`
-/

namespace A129119.P5166773958276554348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P5166773958276554348

/-! ## A129119.P8502326331328028314

`2*∩[A007591(n+1), A040990(n+1)]`
-/

namespace A129119.P8502326331328028314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P8502326331328028314

/-! ## A129119.P8413230333388855109

`2*∩[A007591(n+1), A040159(n+1)]`
-/

namespace A129119.P8413230333388855109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P8413230333388855109

/-! ## A129119.P12099670974451584203

`2*∩[A007591(n+1), A040980(n+1)]`
-/

namespace A129119.P12099670974451584203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129119.P12099670974451584203

/-!
# A129121: Starting numbers x for which the trajectory of x->R(A006370(x)) ends in the cycle 1->4->2->1.

The programs for A129121, there is no canonical definition to state claims against.
-/

/-! ## A129121.P9168680445913007492

`eq[A055396(A272919(n+5)), A333381(n)]`
-/

namespace A129121.P9168680445913007492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A272919 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129121.P9168680445913007492

/-!
# A129122: Numbers k such that A085068(3*k+1) = 7.

The programs for A129122, there is no canonical definition to state claims against.
-/

/-! ## A129122.P2769633784778239991

`eq[7, A083514(n)]`
-/

namespace A129122.P2769633784778239991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083514 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A129122.P2769633784778239991

/-! ## A129122.P1607142236755016090

`eq[8, 1+A085068(3*n+4)]+1`
-/

namespace A129122.P1607142236755016090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A085068 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A129122.P1607142236755016090

/-! ## A129122.P16842819797251774433

`eq[7, A085068(A016777(n))]`
-/

namespace A129122.P16842819797251774433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085068 (A016777 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A129122.P16842819797251774433

/-! ## A129122.P8252479758990817647

`eq[2, A132967(A085068(3*n+1))]`
-/

namespace A129122.P8252479758990817647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132967 (A085068 (3 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A129122.P8252479758990817647

/-!
# A129123: Number of 4-tuples of standard tableau with height less than or equal to 2.

The programs for A129123, the canonical program `A129123.P74839011224601477` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129123 has offset 0).

The definition of A129123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129123.P2630752816402614037

`∑{#}[n, A120730(C(n+1, 2)+#)^4]`
-/

namespace A129123.P2630752816402614037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A120730 (Nat.choose (n + 1) 2 + k) ^ 4

end

end A129123.P2630752816402614037

namespace A129123

/-- `∑{#}[n, A120730(C(n+1, 2)+#)^4]` -/
def P2630752816402614037.Spec : Prop :=
  ∀ n, P2630752816402614037.a n = A129123 n

end A129123

/-! ## A129123.P16419915669097880527

`A357652(n)-A355481(n)`
-/

namespace A129123.P16419915669097880527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357652 n - A355481 n

end

end A129123.P16419915669097880527

namespace A129123

/-- `A357652(n)-A355481(n)` -/
def P16419915669097880527.Spec : Prop :=
  ∀ n, P16419915669097880527.a n = A129123 n

end A129123

/-! ## A129123.P74839011224601477

`∑{#}[floor(n/2), ((n-2*#+1)/(n-#+1))^4*C(n, #)^4]`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129123

/-- `∑{#}[floor(n/2), ((n-2*#+1)/(n-#+1))^4*C(n, #)^4]` -/
def P74839011224601477.Spec : Prop :=
  ∀ n, P74839011224601477.a n = (A129123 n : ℚ)

end A129123

/-! ## A129123.P7777664571374795243

`(A382434(n)+1)/2`
-/

namespace A129123.P7777664571374795243
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382434 n + 1 : ℚ) / 2

end

end A129123.P7777664571374795243

namespace A129123

/-- `(A382434(n)+1)/2` -/
def P7777664571374795243.Spec : Prop :=
  ∀ n, P7777664571374795243.a n = (A129123 n : ℚ)

end A129123

/-! ## A129123.P14548394100111046718

`A001246(n)-2*A355481(n)`
-/

namespace A129123.P14548394100111046718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001246 n - 2 * A355481 n

end

end A129123.P14548394100111046718

namespace A129123

/-- `A001246(n)-2*A355481(n)` -/
def P14548394100111046718.Spec : Prop :=
  ∀ n, P14548394100111046718.a n = A129123 n

end A129123

/-! ## A129123.P2675885535389805387

`2*A357652(n)-A001246(n)`
-/

namespace A129123.P2675885535389805387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A357652 n - A001246 n

end

end A129123.P2675885535389805387

namespace A129123

/-- `2*A357652(n)-A001246(n)` -/
def P2675885535389805387.Spec : Prop :=
  ∀ n, P2675885535389805387.a n = A129123 n

end A129123

/-! ## A129123.P15396375886584829434

`A000108(n)²-2*A355481(n)`
-/

namespace A129123.P15396375886584829434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n ^ 2 - 2 * A355481 n

end

end A129123.P15396375886584829434

namespace A129123

/-- `A000108(n)²-2*A355481(n)` -/
def P15396375886584829434.Spec : Prop :=
  ∀ n, P15396375886584829434.a n = A129123 n

end A129123

/-! ## A129123.P10982663538148696712

`2*A357652(n)-A000108(n)²`
-/

namespace A129123.P10982663538148696712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A357652 n - A000108 n ^ 2

end

end A129123.P10982663538148696712

namespace A129123

/-- `2*A357652(n)-A000108(n)²` -/
def P10982663538148696712.Spec : Prop :=
  ∀ n, P10982663538148696712.a n = A129123 n

end A129123

/-!
# A129125: Prune the tree structure defined in sequence A129129 yielding a new irregular table with shape sequence A027336.

The programs for A129125, there is no canonical definition to state claims against.
-/

/-! ## A129125.P9719860678625440775

`filter[A129129(n), A166486(#)]`
-/

namespace A129125.P9719860678625440775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A129125.P9719860678625440775

/-! ## A129125.P2095693698365051938

`A129129(lt[gcd(4, A129129(n)), 3])`
-/

namespace A129125.P2095693698365051938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A129129 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129129 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A129125.P2095693698365051938

/-! ## A129125.P7543611788790080357

`A333219(record[A267508(n+1)-A071045(n)])`
-/

namespace A129125.P7543611788790080357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267508 (n + 1) - A071045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A129125.P7543611788790080357

/-!
# A129126: Ninth diagonal of table A060850 counting partitions into parts of k kinds.

The programs for A129126, the canonical program `A129126.P6821133942048980675` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129126 has offset 1).

The definition of A129126 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129126.P6821133942048980675

`ogf((22-13x-63x^2+102x^3-63x^4+18x^5-2x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129126

/-- `ogf((22-13x-63x^2+102x^3-63x^4+18x^5-2x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P6821133942048980675.Spec : Prop :=
  ∀ n, P6821133942048980675.a n = A129126 (n + 1)

theorem P6821133942048980675.correct : P6821133942048980675.Spec := by
  intro n
  simp only [A129126, Nat.add_sub_cancel]

end A129126

/-! ## A129126.P5335469587846104984

`A144064(A167499(n+8)+3)`
-/

namespace A129126.P5335469587846104984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144064 (A167499 (n + 8) + 3).toNat

end

end A129126.P5335469587846104984

namespace A129126

/-- `A144064(A167499(n+8)+3)` -/
def P5335469587846104984.Spec : Prop :=
  ∀ n, P5335469587846104984.a n = A129126 (n + 1)

end A129126

/-!
# A129127: An irregular table of node numbers (in order of appearance) which generate two children in the tree described by A128628 and A129129.

The programs for A129127, there is no canonical definition to state claims against.
-/

/-! ## A129127.P180657826409535622

`A129125(∑[A124327(n+1)!])`
-/

namespace A129127.P180657826409535622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A124327 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129125 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129127.P180657826409535622

/-!
# A129128: List of nodes generating two branches in the tree defined in sequence A129129.

The programs for A129128, there is no canonical definition to state claims against.
-/

/-! ## A129128.P865150012972435872

`A252461(2*n+3)`
-/

namespace A129128.P865150012972435872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252461 (2 * n + 3)

end

end A129128.P865150012972435872

/-! ## A129128.P895958510893349989

`A117368(2+n)*A184726(n+3)`
-/

namespace A129128.P895958510893349989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117368 (2 + n) * A184726 (n + 3)

end

end A129128.P895958510893349989

/-! ## A129128.P17470783493946059304

`A032742(2*n+3)*A117368(n+2)`
-/

namespace A129128.P17470783493946059304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (2 * n + 3) * A117368 (n + 2)

end

end A129128.P17470783493946059304

/-!
# A129129: Irregular triangle T(n,k) read by rows: Heinz numbers of the integer partitions of n in graded reverse-lexicographic order, 1 <= k <= A000041(n).

The programs for A129129, there is no canonical definition to state claims against.
-/

/-! ## A129129.P13912586144890275871

`A333219(A114994(n)+1)`
-/

namespace A129129.P13912586144890275871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (A114994 n + 1).toNat

end

end A129129.P13912586144890275871

/-! ## A129129.P17255428246748536330

`∏{e}[A063008(n), A000040(#)]`
-/

namespace A129129.P17255428246748536330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A129129.P17255428246748536330

/-! ## A129129.P11928201938929106835

`∏{e}[A063008(n), A028905(#)]`
-/

namespace A129129.P11928201938929106835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A028905 (Nat.factorization (f1 n).natAbs p)

end

end A129129.P11928201938929106835

/-! ## A129129.P9977390642590934017

`A329900(A228099(n))`
-/

namespace A129129.P9977390642590934017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329900 (A228099 n).toNat

end

end A129129.P9977390642590934017

/-! ## A129129.P10226471277114179190

`A358506(A358521(A358506(A358522(n+1))))`
-/

namespace A129129.P10226471277114179190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358506 (A358521 (A358506 (A358522 (n + 1)).toNat).toNat).toNat

end

end A129129.P10226471277114179190

/-!
# A129130: Number of triples of standard tableaux with the same shape of height less than or equal to three.

The programs for A129130, there is no canonical definition to state claims against.
-/

/-! ## A129130.P9099679014308477092

`A127763(A239373(n))`
-/

namespace A129130.P9099679014308477092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127763 (A239373 n).toNat

end

end A129130.P9099679014308477092

/-! ## A129130.P6907516119682677088

`A127757(∑[A239370(n)])`
-/

namespace A129130.P6907516119682677088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127757 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A129130.P6907516119682677088

/-!
# A129131: Alternately write composite and prime numbers.

The programs for A129131, the canonical program `A129131.P6943603048357520983` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129131 has offset 1).

The definition of A129131 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066249, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129131.P6943603048357520983

`A066249(n+1)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A129131

/-- `A066249(n+1)+1` -/
def P6943603048357520983.Spec : Prop :=
  ∀ n, P6943603048357520983.a n = A129131 (n + 1)

theorem P6943603048357520983.correct : P6943603048357520983.Spec := by
  intro n
  simp only [A129131, Nat.add_sub_cancel]

end A129131

/-! ## A129131.P6228310809910272157

`A067747(1+xor(n, 1))`
-/

namespace A129131.P6228310809910272157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (1 + Nat.xor n 1)

end

end A129131.P6228310809910272157

namespace A129131

/-- `A067747(1+xor(n, 1))` -/
def P6228310809910272157.Spec : Prop :=
  ∀ n, P6228310809910272157.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P16434728393057561257

`A066251(A014681(n+1))+1`
-/

namespace A129131.P16434728393057561257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066251 (A014681 (n + 1)).toNat + 1

end

end A129131.P16434728393057561257

namespace A129131

/-- `A066251(A014681(n+1))+1` -/
def P16434728393057561257.Spec : Prop :=
  ∀ n, P16434728393057561257.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P3388215571595104890

`A066251(A103889(n+1))+1`
-/

namespace A129131.P3388215571595104890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066251 (A103889 (n + 1)).toNat + 1

end

end A129131.P3388215571595104890

namespace A129131

/-- `A066251(A103889(n+1))+1` -/
def P3388215571595104890.Spec : Prop :=
  ∀ n, P3388215571595104890.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P15937409817585702617

`abs(Δ[A073891(n+1)])`
-/

namespace A129131.P15937409817585702617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A129131.P15937409817585702617

namespace A129131

/-- `abs(Δ[A073891(n+1)])` -/
def P15937409817585702617.Spec : Prop :=
  ∀ n, P15937409817585702617.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P897605243058473100

`A073846(xor(1, n+2))`
-/

namespace A129131.P897605243058473100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (Nat.xor 1 (n + 2))

end

end A129131.P897605243058473100

namespace A129131

/-- `A073846(xor(1, n+2))` -/
def P897605243058473100.Spec : Prop :=
  ∀ n, P897605243058473100.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P7134591547879423740

`A066253(A066248(n+1))+1`
-/

namespace A129131.P7134591547879423740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066253 (A066248 (n + 1)).toNat + 1

end

end A129131.P7134591547879423740

namespace A129131

/-- `A066253(A066248(n+1))+1` -/
def P7134591547879423740.Spec : Prop :=
  ∀ n, P7134591547879423740.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P6950864678457810471

`fo[A066248(n+1)-1]+2`
-/

namespace A129131.P6950864678457810471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066248 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A129131.P6950864678457810471

namespace A129131

/-- `fo[A066248(n+1)-1]+2` -/
def P6950864678457810471.Spec : Prop :=
  ∀ n, (P6950864678457810471.a n : ℤ) = A129131 (n + 1)

end A129131

/-! ## A129131.P5367673914323844716

`fo[A073897(n+1)-2]+1`
-/

namespace A129131.P5367673914323844716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073897 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A129131.P5367673914323844716

namespace A129131

/-- `fo[A073897(n+1)-2]+1` -/
def P5367673914323844716.Spec : Prop :=
  ∀ n, (P5367673914323844716.a n : ℤ) = A129131 (n + 1)

end A129131

/-! ## A129131.P14203939750221813266

`A020725(A066249(n+1))`
-/

namespace A129131.P14203939750221813266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A066249 (n + 1)).toNat

end

end A129131.P14203939750221813266

namespace A129131

/-- `A020725(A066249(n+1))` -/
def P14203939750221813266.Spec : Prop :=
  ∀ n, P14203939750221813266.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P5190762765757734549

`A026239(A067747(n+1))`
-/

namespace A129131.P5190762765757734549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A067747 (n + 1)).toNat

end

end A129131.P5190762765757734549

namespace A129131

/-- `A026239(A067747(n+1))` -/
def P5190762765757734549.Spec : Prop :=
  ∀ n, P5190762765757734549.a n = A129131 (n + 1)

end A129131

/-! ## A129131.P3070413863706434448

`A139636(a(n-2))` with `a(0)=4, a(1)=2`
-/

namespace A129131.P3070413863706434448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n a =>
  A139636 (a (n - 2)).toNat

end

end A129131.P3070413863706434448

namespace A129131

/-- `A139636(a(n-2))` -/
def P3070413863706434448.Spec : Prop :=
  ∀ n, P3070413863706434448.a n = A129131 (n + 1)

end A129131

/-!
# A129132: Partial sums of A051903.

The programs for A129132, the canonical program `A129132.P5646603224456410535` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129132 has offset 1).

The definition of A129132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129132.P5646603224456410535

`∑[1+a(floor(n/∏{p}[1+n, #]))]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129132

/-- `∑[1+a(floor(n/∏{p}[1+n, #]))]` -/
def P5646603224456410535.Spec : Prop :=
  ∀ n, (P5646603224456410535.a n : ℤ) = A129132 (n + 1)

theorem P5646603224456410535.correct : P5646603224456410535.Spec := by
  intro n
  simp only [A129132, Nat.add_sub_cancel]

end A129132

/-! ## A129132.P13557067920400487618

`∑[1+a((n+1)/∏{p}[n+1, #]-1)]` with `a(0)=0`
-/

namespace A129132.P13557067920400487618
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + f1 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P13557067920400487618

namespace A129132

/-- `∑[1+a((n+1)/∏{p}[n+1, #]-1)]` -/
def P13557067920400487618.Spec : Prop :=
  ∀ n, (P13557067920400487618.a n : ℤ) = A129132 (n + 1)

end A129132

/-! ## A129132.P17127822446069353851

`∑[A051903(1+n)]`
-/

namespace A129132.P17127822446069353851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P17127822446069353851

namespace A129132

/-- `∑[A051903(1+n)]` -/
def P17127822446069353851.Spec : Prop :=
  ∀ n, P17127822446069353851.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P1479892455143962942

`∑[A067132(1+n)-1]`
-/

namespace A129132.P1479892455143962942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P1479892455143962942

namespace A129132

/-- `∑[A067132(1+n)-1]` -/
def P1479892455143962942.Spec : Prop :=
  ∀ n, P1479892455143962942.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P17367253689847619322

`∑[val(A046523(1+n), 2)]`
-/

namespace A129132.P17367253689847619322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (1 + n)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P17367253689847619322

namespace A129132

/-- `∑[val(A046523(1+n), 2)]` -/
def P17367253689847619322.Spec : Prop :=
  ∀ n, (P17367253689847619322.a n : ℤ) = A129132 (n + 1)

end A129132

/-! ## A129132.P10435606277159376900

`∑[val(A328400(n+1), 2)]`
-/

namespace A129132.P10435606277159376900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A328400 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P10435606277159376900

namespace A129132

/-- `∑[val(A328400(n+1), 2)]` -/
def P10435606277159376900.Spec : Prop :=
  ∀ n, (P10435606277159376900.a n : ℤ) = A129132 (n + 1)

end A129132

/-! ## A129132.P5554621336850682553

`∑[A066301(n+1)]+n`
-/

namespace A129132.P5554621336850682553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A129132.P5554621336850682553

namespace A129132

/-- `∑[A066301(n+1)]+n` -/
def P5554621336850682553.Spec : Prop :=
  ∀ n, P5554621336850682553.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P6191837991152974338

`∑[A188385(n+1)/(n+1)]`
-/

namespace A129132.P6191837991152974338
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188385 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P6191837991152974338

namespace A129132

/-- `∑[A188385(n+1)/(n+1)]` -/
def P6191837991152974338.Spec : Prop :=
  ∀ n, P6191837991152974338.a n = (A129132 (n + 1) : ℚ)

end A129132

/-! ## A129132.P17809789646198875951

`∑[A007814(A046523(n+1))]`
-/

namespace A129132.P17809789646198875951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A046523 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P17809789646198875951

namespace A129132

/-- `∑[A007814(A046523(n+1))]` -/
def P17809789646198875951.Spec : Prop :=
  ∀ n, P17809789646198875951.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P7787465688971195920

`∑[A051282(A101296(n+1))]`
-/

namespace A129132.P7787465688971195920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051282 (A101296 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P7787465688971195920

namespace A129132

/-- `∑[A051282(A101296(n+1))]` -/
def P7787465688971195920.Spec : Prop :=
  ∀ n, P7787465688971195920.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P8271192552700162470

`∑[A067029(A089247(n+1))]`
-/

namespace A129132.P8271192552700162470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A089247 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P8271192552700162470

namespace A129132

/-- `∑[A067029(A089247(n+1))]` -/
def P8271192552700162470.Spec : Prop :=
  ∀ n, P8271192552700162470.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P2051590180353074684

`∑[A001222(A238745(n+1))]`
-/

namespace A129132.P2051590180353074684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A238745 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P2051590180353074684

namespace A129132

/-- `∑[A001222(A238745(n+1))]` -/
def P2051590180353074684.Spec : Prop :=
  ∀ n, P2051590180353074684.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P11474140621234094172

`∑[A061395(A181819(n+1))]`
-/

namespace A129132.P11474140621234094172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A181819 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P11474140621234094172

namespace A129132

/-- `∑[A061395(A181819(n+1))]` -/
def P11474140621234094172.Spec : Prop :=
  ∀ n, P11474140621234094172.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P648359071154120897

`∑[A089309(A046523(n+1)-1)]`
-/

namespace A129132.P648359071154120897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A046523 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P648359071154120897

namespace A129132

/-- `∑[A089309(A046523(n+1)-1)]` -/
def P648359071154120897.Spec : Prop :=
  ∀ n, P648359071154120897.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P494417545330173620

`∑[A001222(A122111(∏{e}[n+1, A000040(#)]))]`
-/

namespace A129132.P494417545330173620
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A122111 (∏ p ∈ Nat.primeFactors (f2 n), A000040 (Nat.factorization (f2 n) p)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P494417545330173620

namespace A129132

/-- `∑[A001222(A122111(∏{e}[n+1, A000040(#)]))]` -/
def P494417545330173620.Spec : Prop :=
  ∀ n, P494417545330173620.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P1483283033234514694

`fp[A387835(n+2)-1]`
-/

namespace A129132.P1483283033234514694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387835 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A129132.P1483283033234514694

namespace A129132

/-- `fp[A387835(n+2)-1]` -/
def P1483283033234514694.Spec : Prop :=
  ∀ n, (P1483283033234514694.a n : ℤ) = A129132 (n + 1)

end A129132

/-! ## A129132.P16815442390565722902

`∑[A051903(∑[A005408(n)])/2]`
-/

namespace A129132.P16815442390565722902
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051903 (∑ j ∈ Finset.range (n + 1), f2 j).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P16815442390565722902

namespace A129132

/-- `∑[A051903(∑[A005408(n)])/2]` -/
def P16815442390565722902.Spec : Prop :=
  ∀ n, P16815442390565722902.a n = (A129132 (n + 1) : ℚ)

end A129132

/-! ## A129132.P12327710710667890916

`∑[A001222(A304180(n+1))]`
-/

namespace A129132.P12327710710667890916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A304180 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P12327710710667890916

namespace A129132

/-- `∑[A001222(A304180(n+1))]` -/
def P12327710710667890916.Spec : Prop :=
  ∀ n, P12327710710667890916.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P7065669200869448382

`∑[A051904(A066638(n+1))]`
-/

namespace A129132.P7065669200869448382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A066638 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P7065669200869448382

namespace A129132

/-- `∑[A051904(A066638(n+1))]` -/
def P7065669200869448382.Spec : Prop :=
  ∀ n, P7065669200869448382.a n = A129132 (n + 1)

end A129132

/-! ## A129132.P3305805901372531363

`∑[A071178(A085079(n+1))]`
-/

namespace A129132.P3305805901372531363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A085079 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129132.P3305805901372531363

namespace A129132

/-- `∑[A071178(A085079(n+1))]` -/
def P3305805901372531363.Spec : Prop :=
  ∀ n, P3305805901372531363.a n = A129132 (n + 1)

end A129132

/-!
# A129134: Expansion of (1 - phi(-q) * phi(-q^2)) / 2 in powers of q where phi() is a Ramanujan theta function.

The programs for A129134, the canonical program `A129134.P13727256071399545709` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129134 has offset 1).

The definition of A129134 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002325, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129134.P13727256071399545709

`A002325(n+1)*(-1)^floor(n/2)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A129134

/-- `A002325(n+1)*(-1)^floor(n/2)` -/
def P13727256071399545709.Spec : Prop :=
  ∀ n, P13727256071399545709.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P5494391760198014801

`(1-and(2, n))*A002325(n+1)`
-/

namespace A129134.P5494391760198014801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.land 2 n : ℤ)) * A002325 (n + 1)

end

end A129134.P5494391760198014801

namespace A129134

/-- `(1-and(2, n))*A002325(n+1)` -/
def P5494391760198014801.Spec : Prop :=
  ∀ n, P5494391760198014801.a n = A129134 (n + 1)

end A129134

/-! ## A129134.P9667624195070681736

`A133692(n+1)/(n+1-xor(2, n+1))`
-/

namespace A129134.P9667624195070681736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133692 (n + 1) : ℚ) / ((n + 1 : ℤ) - (Nat.xor 2 (n + 1) : ℤ) : ℚ)

end

end A129134.P9667624195070681736

namespace A129134

/-- `A133692(n+1)/(n+1-xor(2, n+1))` -/
def P9667624195070681736.Spec : Prop :=
  ∀ n, P9667624195070681736.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P369877298094204392

`(-1)^C(n, 2)*A113411(floor(n/(xor(n, n+1)+1)))`
-/

namespace A129134.P369877298094204392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.choose n 2 * A113411 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat

end

end A129134.P369877298094204392

namespace A129134

/-- `(-1)^C(n, 2)*A113411(floor(n/(xor(n, n+1)+1)))` -/
def P369877298094204392.Spec : Prop :=
  ∀ n, P369877298094204392.a n = A129134 (n + 1)

end A129134

/-! ## A129134.P8244873109351186240

`A133693(A062828(n+1))`
-/

namespace A129134.P8244873109351186240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133693 (A062828 (n + 1)).toNat

end

end A129134.P8244873109351186240

namespace A129134

/-- `A133693(A062828(n+1))` -/
def P8244873109351186240.Spec : Prop :=
  ∀ n, P8244873109351186240.a n = A129134 (n + 1)

end A129134

/-! ## A129134.P10293221364611267956

`A087960(n)*A133693(n+1)`
-/

namespace A129134.P10293221364611267956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n * A133693 (n + 1)

end

end A129134.P10293221364611267956

namespace A129134

/-- `A087960(n)*A133693(n+1)` -/
def P10293221364611267956.Spec : Prop :=
  ∀ n, P10293221364611267956.a n = A129134 (n + 1)

end A129134

/-! ## A129134.P14673417844322879820

`A002325(n+1)-A028572(n+1)`
-/

namespace A129134.P14673417844322879820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002325 (n + 1) - A028572 (n + 1)

end

end A129134.P14673417844322879820

namespace A129134

/-- `A002325(n+1)-A028572(n+1)` -/
def P14673417844322879820.Spec : Prop :=
  ∀ n, P14673417844322879820.a n = A129134 (n + 1)

end A129134

/-! ## A129134.P4644006906801961955

`A033715(n+1)/2-A028572(n+1)`
-/

namespace A129134.P4644006906801961955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033715 (n + 1) : ℚ) / 2 - (A028572 (n + 1) : ℚ)

end

end A129134.P4644006906801961955

namespace A129134

/-- `A033715(n+1)/2-A028572(n+1)` -/
def P4644006906801961955.Spec : Prop :=
  ∀ n, P4644006906801961955.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P14159654978520456862

`A226225(n+1)-A245572(n+1)/2`
-/

namespace A129134.P14159654978520456862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226225 (n + 1) : ℚ) - (A245572 (n + 1) : ℚ) / 2

end

end A129134.P14159654978520456862

namespace A129134

/-- `A226225(n+1)-A245572(n+1)/2` -/
def P14159654978520456862.Spec : Prop :=
  ∀ n, P14159654978520456862.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P6712701891609372708

`A057077(2*n)/2*A139093(n+1)`
-/

namespace A129134.P6712701891609372708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057077 (2 * n) : ℚ) / 2 * (A139093 (n + 1) : ℚ)

end

end A129134.P6712701891609372708

namespace A129134

/-- `A057077(2*n)/2*A139093(n+1)` -/
def P6712701891609372708.Spec : Prop :=
  ∀ n, P6712701891609372708.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P5302333702217616376

`A087960(2*n)/2*A139093(n+1)`
-/

namespace A129134.P5302333702217616376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087960 (2 * n) : ℚ) / 2 * (A139093 (n + 1) : ℚ)

end

end A129134.P5302333702217616376

namespace A129134

/-- `A087960(2*n)/2*A139093(n+1)` -/
def P5302333702217616376.Spec : Prop :=
  ∀ n, P5302333702217616376.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P16572183616307547440

`A188510(2*n+1)/2*A033715(n+1)`
-/

namespace A129134.P16572183616307547440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188510 (2 * n + 1) : ℚ) / 2 * (A033715 (n + 1) : ℚ)

end

end A129134.P16572183616307547440

namespace A129134

/-- `A188510(2*n+1)/2*A033715(n+1)` -/
def P16572183616307547440.Spec : Prop :=
  ∀ n, P16572183616307547440.a n = (A129134 (n + 1) : ℚ)

end A129134

/-! ## A129134.P12465001564726094884

`A257170(2*n+1)/2*A033715(n+1)`
-/

namespace A129134.P12465001564726094884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257170 (2 * n + 1) : ℚ) / 2 * (A033715 (n + 1) : ℚ)

end

end A129134.P12465001564726094884

namespace A129134

/-- `A257170(2*n+1)/2*A033715(n+1)` -/
def P12465001564726094884.Spec : Prop :=
  ∀ n, P12465001564726094884.a n = (A129134 (n + 1) : ℚ)

end A129134

/-!
# A129135: Number of permutations of [n] with exactly 5 fixed points.

The programs for A129135, the canonical program `A129135.P10242064954834372835` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129135 has offset 5).

The definition of A129135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129135.P10242064954834372835

`A008290(C(n+6, 2)+5)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129135

/-- `A008290(C(n+6, 2)+5)` -/
def P10242064954834372835.Spec : Prop :=
  ∀ n, P10242064954834372835.a n = A129135 (n + 5)

theorem P10242064954834372835.correct : P10242064954834372835.Spec := by
  intro n
  simp only [A129135, Nat.add_sub_cancel]

end A129135

/-! ## A129135.P400901323909481642

`(n+5)*a(n-1)-(-1)^(n+5)*C(n+5, 5)` with `a(0)=1`
-/

namespace A129135.P400901323909481642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 5 : ℤ) * a (n - 1) - (-1) ^ (n + 5) * (Nat.choose (n + 5) 5 : ℤ)

end

end A129135.P400901323909481642

namespace A129135

/-- `(n+5)*a(n-1)-(-1)^(n+5)*C(n+5, 5)` -/
def P400901323909481642.Spec : Prop :=
  ∀ n, P400901323909481642.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P17867315149731641876

`C(5+n, 5)*A000166(n)`
-/

namespace A129135.P17867315149731641876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 + n) 5 : ℤ) * A000166 n

end

end A129135.P17867315149731641876

namespace A129135

/-- `C(5+n, 5)*A000166(n)` -/
def P17867315149731641876.Spec : Prop :=
  ∀ n, P17867315149731641876.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P9226078646161003527

`A098825(A055999(n+3))`
-/

namespace A129135.P9226078646161003527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 (A055999 (n + 3)).toNat

end

end A129135.P9226078646161003527

namespace A129135

/-- `A098825(A055999(n+3))` -/
def P9226078646161003527.Spec : Prop :=
  ∀ n, P9226078646161003527.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P4660378467489663731

`∑[A000332(n+4)]*A000166(n)`
-/

namespace A129135.P4660378467489663731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000166 n

end

end A129135.P4660378467489663731

namespace A129135

/-- `∑[A000332(n+4)]*A000166(n)` -/
def P4660378467489663731.Spec : Prop :=
  ∀ n, P4660378467489663731.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P15052122381393490432

`∑[∑[A000292(n+1)]]*A000166(n)`
-/

namespace A129135.P15052122381393490432
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000166 n

end

end A129135.P15052122381393490432

namespace A129135

/-- `∑[∑[A000292(n+1)]]*A000166(n)` -/
def P15052122381393490432.Spec : Prop :=
  ∀ n, P15052122381393490432.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P2465934788895025082

`A007318(A167499(n+4))*A000166(n)`
-/

namespace A129135.P2465934788895025082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A167499 (n + 4)).toNat * A000166 n

end

end A129135.P2465934788895025082

namespace A129135

/-- `A007318(A167499(n+4))*A000166(n)` -/
def P2465934788895025082.Spec : Prop :=
  ∀ n, P2465934788895025082.a n = A129135 (n + 5)

end A129135

/-! ## A129135.P12452632797828304518

`A135803(n+1)+A135803(n)-A135802(n+1)`
-/

namespace A129135.P12452632797828304518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135803 (n + 1) + (A135803 n - A135802 (n + 1))

end

end A129135.P12452632797828304518

namespace A129135

/-- `A135803(n+1)+A135803(n)-A135802(n+1)` -/
def P12452632797828304518.Spec : Prop :=
  ∀ n, P12452632797828304518.a n = A129135 (n + 5)

end A129135

/-!
# A129136: Permutations with exactly 6 fixed points.

The programs for A129136, the canonical program `A129136.P6447927596672888215` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129136 has offset 6).

The definition of A129136 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129136.P6447927596672888215

`A008290(C(n+7, 2)+6)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129136

/-- `A008290(C(n+7, 2)+6)` -/
def P6447927596672888215.Spec : Prop :=
  ∀ n, P6447927596672888215.a n = A129136 (n + 6)

theorem P6447927596672888215.correct : P6447927596672888215.Spec := by
  intro n
  simp only [A129136, Nat.add_sub_cancel]

end A129136

/-! ## A129136.P11711500531253198049

`C(n+6, 6)*A000166(n)`
-/

namespace A129136.P11711500531253198049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 6) 6 : ℤ) * A000166 n

end

end A129136.P11711500531253198049

namespace A129136

/-- `C(n+6, 6)*A000166(n)` -/
def P11711500531253198049.Spec : Prop :=
  ∀ n, P11711500531253198049.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P13244526059573792062

`A098825(eq[7, A193739(n)])`
-/

namespace A129136.P13244526059573792062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A129136.P13244526059573792062

namespace A129136

/-- `A098825(eq[7, A193739(n)])` -/
def P13244526059573792062.Spec : Prop :=
  ∀ n, P13244526059573792062.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P9516051654060595238

`A299338(2*n)*A000166(n)`
-/

namespace A129136.P9516051654060595238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299338 (2 * n) * A000166 n

end

end A129136.P9516051654060595238

namespace A129136

/-- `A299338(2*n)*A000166(n)` -/
def P9516051654060595238.Spec : Prop :=
  ∀ n, P9516051654060595238.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P13686909723284388952

`A000166(n)*A000579(n+6)`
-/

namespace A129136.P13686909723284388952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A000579 (n + 6)

end

end A129136.P13686909723284388952

namespace A129136

/-- `A000166(n)*A000579(n+6)` -/
def P13686909723284388952.Spec : Prop :=
  ∀ n, P13686909723284388952.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P5352973938529224712

`A000166(n)*A299338(A004277(n))`
-/

namespace A129136.P5352973938529224712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A299338 (A004277 n).toNat

end

end A129136.P5352973938529224712

namespace A129136

/-- `A000166(n)*A299338(A004277(n))` -/
def P5352973938529224712.Spec : Prop :=
  ∀ n, P5352973938529224712.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P17080494881766286865

`A000166(n)*A299338(A005408(n))`
-/

namespace A129136.P17080494881766286865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A299338 (A005408 n).toNat

end

end A129136.P17080494881766286865

namespace A129136

/-- `A000166(n)*A299338(A005408(n))` -/
def P17080494881766286865.Spec : Prop :=
  ∀ n, P17080494881766286865.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P8015850387723690083

`A000166(n)*A299338(A005843(n))`
-/

namespace A129136.P8015850387723690083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A299338 (A005843 n).toNat

end

end A129136.P8015850387723690083

namespace A129136

/-- `A000166(n)*A299338(A005843(n))` -/
def P8015850387723690083.Spec : Prop :=
  ∀ n, P8015850387723690083.a n = A129136 (n + 6)

end A129136

/-! ## A129136.P2592773734131832111

`A135804(n+1)+A135804(n)-A135803(n+1)`
-/

namespace A129136.P2592773734131832111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135804 (n + 1) + (A135804 n - A135803 (n + 1))

end

end A129136.P2592773734131832111

namespace A129136

/-- `A135804(n+1)+A135804(n)-A135803(n+1)` -/
def P2592773734131832111.Spec : Prop :=
  ∀ n, P2592773734131832111.a n = A129136 (n + 6)

end A129136

/-!
# A129137: Number of trees on [n], rooted at 1, in which 2 is a descendant of 3.

The programs for A129137, there is no canonical definition to state claims against.
-/

/-! ## A129137.P1255299683432531241

`A057500(n+1)/A028310((n²-n)/2)`
-/

namespace A129137.P1255299683432531241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057500 (n + 1) : ℚ) / (A028310 (SequenceMachineLib.roundAway (((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 2)).toNat : ℚ)

end

end A129137.P1255299683432531241

/-! ## A129137.P11280068488984150434

`A057500(n+1)/A007318(A133263(n))`
-/

namespace A129137.P11280068488984150434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057500 (n + 1) : ℚ) / (A007318 (A133263 n).toNat : ℚ)

end

end A129137.P11280068488984150434

/-! ## A129137.P7590492579118256473

`A057500(n+1)/A179865(A028310(n))`
-/

namespace A129137.P7590492579118256473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057500 (n + 1) : ℚ) / (A179865 (A028310 n).toNat : ℚ)

end

end A129137.P7590492579118256473

/-! ## A129137.P6394352426405745524

`A106239(∑[n]+1)/A028310(A161680(n))`
-/

namespace A129137.P6394352426405745524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106239 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / (A028310 (A161680 n).toNat : ℚ)

end

end A129137.P6394352426405745524

/-! ## A129137.P15566038055332096766

`A057500(n+1)/A049323(A152947(n+1))`
-/

namespace A129137.P15566038055332096766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057500 (n + 1) : ℚ) / (A049323 (A152947 (n + 1)).toNat : ℚ)

end

end A129137.P15566038055332096766

/-!
# A129138: a(n) = number of positive divisors of n that are <= phi(n), where phi(n) = A000010(n).

The programs for A129138, the canonical program `A129138.P16114292618221871354` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129138 has offset 1).

The definition of A129138 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129138.P16114292618221871354

`A243987(∑[n]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129138

/-- `A243987(∑[n]+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])` -/
def P16114292618221871354.Spec : Prop :=
  ∀ n, P16114292618221871354.a n = A129138 (n + 1)

theorem P16114292618221871354.correct : P16114292618221871354.Spec := by
  intro n
  simp only [A129138, Nat.add_sub_cancel]

end A129138

/-! ## A129138.P16218208100146969349

`A000005(n+1)-floor(A118759(n)/A000010(n+1))`
-/

namespace A129138.P16218208100146969349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - ⌊(A118759 n : ℚ) / (A000010 (n + 1) : ℚ)⌋

end

end A129138.P16218208100146969349

namespace A129138

/-- `A000005(n+1)-floor(A118759(n)/A000010(n+1))` -/
def P16218208100146969349.Spec : Prop :=
  ∀ n, P16218208100146969349.a n = A129138 (n + 1)

end A129138

/-! ## A129138.P2683546465724433598

`A226056(A050521(n+1))`
-/

namespace A129138.P2683546465724433598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226056 (A050521 (n + 1)).toNat

end

end A129138.P2683546465724433598

namespace A129138

/-- `A226056(A050521(n+1))` -/
def P2683546465724433598.Spec : Prop :=
  ∀ n, P2683546465724433598.a n = A129138 (n + 1)

end A129138

/-! ## A129138.P388693861034077269

`A163377(A319344(n+1))`
-/

namespace A129138.P388693861034077269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163377 (A319344 (n + 1)).toNat

end

end A129138.P388693861034077269

namespace A129138

/-- `A163377(A319344(n+1))` -/
def P388693861034077269.Spec : Prop :=
  ∀ n, P388693861034077269.a n = A129138 (n + 1)

end A129138

/-! ## A129138.P15619150090023052947

`A056692(A072087(n+1))`
-/

namespace A129138.P15619150090023052947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056692 (A072087 (n + 1)).toNat

end

end A129138.P15619150090023052947

namespace A129138

/-- `A056692(A072087(n+1))` -/
def P15619150090023052947.Spec : Prop :=
  ∀ n, P15619150090023052947.a n = A129138 (n + 1)

end A129138

/-!
# A129139: a(n) = number of positive integers which are coprime to n and are <= d(n), where d(n) = A000005(n).

The programs for A129139, the canonical program `A129139.P17998115618339887966` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129139 has offset 1).

The definition of A129139 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129139.P17998115618339887966

`∑{d}[n+1, A008683(#)*floor(A000005(n+1)/#)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A129139

/-- `∑{d}[n+1, A008683(#)*floor(A000005(n+1)/#)]` -/
def P17998115618339887966.Spec : Prop :=
  ∀ n, P17998115618339887966.a n = A129139 (n + 1)

theorem P17998115618339887966.correct : P17998115618339887966.Spec := by
  intro n
  simp only [A129139, Nat.add_sub_cancel]

end A129139

/-! ## A129139.P17151509889304017392

`A078401(∑[n]+A000005(n+1))`
-/

namespace A129139.P17151509889304017392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078401 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A000005 (n + 1)).toNat

end

end A129139.P17151509889304017392

namespace A129139

/-- `A078401(∑[n]+A000005(n+1))` -/
def P17151509889304017392.Spec : Prop :=
  ∀ n, P17151509889304017392.a n = A129139 (n + 1)

end A129139

/-!
# A129142: Start with the empty sequence and append in step k the consecutive numbers 2^k-1 to 2^k+k-2.

The programs for A129142, there is no canonical definition to state claims against.
-/

/-! ## A129142.P6916054398320943270

`∑[2*T(n-1,k)]+col(n)` with `a(0)=1`
-/

namespace A129142.P6916054398320943270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A129142.P6916054398320943270

/-! ## A129142.P13519398863728077672

`col(n)+∑{d}[2^row(n), #]`
-/

namespace A129142.P13519398863728077672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + ∑ d ∈ Nat.divisors (f1 n), d

end

end A129142.P13519398863728077672

/-! ## A129142.P4033752026830128810

`∏[char[∑[n]]+1]-1+col(n)`
-/

namespace A129142.P4033752026830128810
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 + (SequenceMachineLib.triCol n : ℤ)

end

end A129142.P4033752026830128810

/-! ## A129142.P8686199808444599531

`2^(row(n)+1)+col(n)-1`
-/

namespace A129142.P8686199808444599531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triRow n + 1) : ℤ) + ((SequenceMachineLib.triCol n : ℤ) - 1)

end

end A129142.P8686199808444599531

/-! ## A129142.P17701424500987823857

`1+A127330(n)`
-/

namespace A129142.P17701424500987823857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A127330 n

end

end A129142.P17701424500987823857

/-! ## A129142.P1898395512105884282

`A084634(row(n))+n`
-/

namespace A129142.P1898395512105884282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084634 (SequenceMachineLib.triRow n) + (n : ℤ)

end

end A129142.P1898395512105884282

/-! ## A129142.P1357013027821032240

`A129143(comp[∑[n]])-1`
-/

namespace A129142.P1357013027821032240
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129143 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 1

end

end A129142.P1357013027821032240

/-! ## A129142.P12559791482096163328

`record[A061338(n+1)+n]`
-/

namespace A129142.P12559791482096163328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061338 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129142.P12559791482096163328

/-! ## A129142.P16118824193105130912

`record[A162439(n+1)+n]`
-/

namespace A129142.P16118824193105130912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162439 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129142.P16118824193105130912

/-! ## A129142.P11731681843336391350

`A084634(∑[char[∑[n+1]]])+n`
-/

namespace A129142.P11731681843336391350
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084634 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A129142.P11731681843336391350

/-!
# A129143: Start with the empty sequence and append in step k the consecutive numbers 2^(k-1) to 2^(k-1)+k-1.

The programs for A129143, the canonical program `A129143.P15988714660412797946` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129143 has offset 1).

The definition of A129143 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129143.P8727534711859220621

`2^row(n)+col(n)`
-/

namespace A129143.P8727534711859220621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A129143.P8727534711859220621

namespace A129143

/-- `2^row(n)+col(n)` -/
def P8727534711859220621.Spec : Prop :=
  ∀ n, (P8727534711859220621.a n : ℤ) = A129143 (n + 1)

end A129143

/-! ## A129143.P14667015819226662314

`or(2^row(n), col(n))`
-/

namespace A129143.P14667015819226662314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 ^ SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A129143.P14667015819226662314

namespace A129143

/-- `or(2^row(n), col(n))` -/
def P14667015819226662314.Spec : Prop :=
  ∀ n, (P14667015819226662314.a n : ℤ) = A129143 (n + 1)

end A129143

/-! ## A129143.P5342780072346054512

`xor(2^row(n), col(n))`
-/

namespace A129143.P5342780072346054512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A129143.P5342780072346054512

namespace A129143

/-- `xor(2^row(n), col(n))` -/
def P5342780072346054512.Spec : Prop :=
  ∀ n, (P5342780072346054512.a n : ℤ) = A129143 (n + 1)

end A129143

/-! ## A129143.P15028146632132877044

`∑[2*T(n-1,k)]+col(n)` with `a(0)=1, a(1)=1`
-/

namespace A129143.P15028146632132877044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A129143.P15028146632132877044

namespace A129143

/-- `∑[2*T(n-1,k)]+col(n)` -/
def P15028146632132877044.Spec : Prop :=
  ∀ n, (P15028146632132877044.a n : ℤ) = A129143 (n + 1)

end A129143

/-! ## A129143.P7277989614560056675

`∏[char[∑[n+1]]+1]+col(n)`
-/

namespace A129143.P7277989614560056675
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.triCol n

end

end A129143.P7277989614560056675

namespace A129143

/-- `∏[char[∑[n+1]]+1]+col(n)` -/
def P7277989614560056675.Spec : Prop :=
  ∀ n, (P7277989614560056675.a n : ℤ) = A129143 (n + 1)

end A129143

/-! ## A129143.P15988714660412797946

`A137688(n)+A002262(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129143

/-- `A137688(n)+A002262(n)` -/
def P15988714660412797946.Spec : Prop :=
  ∀ n, P15988714660412797946.a n = A129143 (n + 1)

theorem P15988714660412797946.correct : P15988714660412797946.Spec := by
  intro n
  simp only [A129143, Nat.add_sub_cancel]

end A129143

/-! ## A129143.P18356731133120026786

`A002262(n)+Δ[A007664(n)]`
-/

namespace A129143.P18356731133120026786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n + (f1 (n + 1) - f1 n)

end

end A129143.P18356731133120026786

namespace A129143

/-- `A002262(n)+Δ[A007664(n)]` -/
def P18356731133120026786.Spec : Prop :=
  ∀ n, P18356731133120026786.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P2764155653201741216

`A002262(n)+A140513(n)/2`
-/

namespace A129143.P2764155653201741216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n : ℚ) + (A140513 n : ℚ) / 2

end

end A129143.P2764155653201741216

namespace A129143

/-- `A002262(n)+A140513(n)/2` -/
def P2764155653201741216.Spec : Prop :=
  ∀ n, P2764155653201741216.a n = (A129143 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2764155653201741216.correct : P2764155653201741216.Spec := by
  intro n
  simp only [A129143, Nat.add_sub_cancel, A129143.P2764155653201741216.a, A129143.P15988714660412797946.a, A002262, A002262.P17823619022233514403.a, A137688, A137688.P9746695207037186753.a, A140513, A140513.P13579608035938851890.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A129143

/-! ## A129143.P6259040199673100605

`log2(A059268(n))+A140513(n)/2`
-/

namespace A129143.P6259040199673100605
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A059268 n : ℝ) + ((A140513 n : ℚ) / 2 : ℝ)

end

end A129143.P6259040199673100605

namespace A129143

/-- `log2(A059268(n))+A140513(n)/2` -/
def P6259040199673100605.Spec : Prop :=
  ∀ n, P6259040199673100605.a n = (A129143 (n + 1) : ℝ)

end A129143

/-! ## A129143.P10897633106303926410

`A002260(n+1)+A137688(n)-1`
-/

namespace A129143.P10897633106303926410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + (A137688 n - 1)

end

end A129143.P10897633106303926410

namespace A129143

/-- `A002260(n+1)+A137688(n)-1` -/
def P10897633106303926410.Spec : Prop :=
  ∀ n, P10897633106303926410.a n = A129143 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10897633106303926410.correct : P10897633106303926410.Spec := by
  intro n
  simp only [A129143, Nat.add_sub_cancel, A129143.P10897633106303926410.a, A129143.P15988714660412797946.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A137688, A137688.P9746695207037186753.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A129143

/-! ## A129143.P7869554299572149306

`A002260(n+1)+Δ[A007664(n)]-1`
-/

namespace A129143.P7869554299572149306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + (f1 (n + 1) - f1 n - 1)

end

end A129143.P7869554299572149306

namespace A129143

/-- `A002260(n+1)+Δ[A007664(n)]-1` -/
def P7869554299572149306.Spec : Prop :=
  ∀ n, P7869554299572149306.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P1068412470451006089

`2^A003056(n)+A002260(n+1)-1`
-/

namespace A129143.P1068412470451006089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A003056 n : ℤ) + (A002260 (n + 1) - 1 : ℚ)

end

end A129143.P1068412470451006089

namespace A129143

/-- `2^A003056(n)+A002260(n+1)-1` -/
def P1068412470451006089.Spec : Prop :=
  ∀ n, P1068412470451006089.a n = (A129143 (n + 1) : ℚ)

end A129143

/-! ## A129143.P2831881295876415525

`A002262(n)+A000079(A003056(n))`
-/

namespace A129143.P2831881295876415525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n + A000079 (A003056 n).toNat

end

end A129143.P2831881295876415525

namespace A129143

/-- `A002262(n)+A000079(A003056(n))` -/
def P2831881295876415525.Spec : Prop :=
  ∀ n, P2831881295876415525.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P11266046273850471427

`A223541(A057944(n))+A002262(n)`
-/

namespace A129143.P11266046273850471427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223541 (A057944 n).toNat + A002262 n

end

end A129143.P11266046273850471427

namespace A129143

/-- `A223541(A057944(n))+A002262(n)` -/
def P11266046273850471427.Spec : Prop :=
  ∀ n, P11266046273850471427.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P7022253455354419647

`A002260(n+1)+A000225(A003056(n))`
-/

namespace A129143.P7022253455354419647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + A000225 (A003056 n).toNat

end

end A129143.P7022253455354419647

namespace A129143

/-- `A002260(n+1)+A000225(A003056(n))` -/
def P7022253455354419647.Spec : Prop :=
  ∀ n, P7022253455354419647.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P10605245981925911421

`A011782(A002024(n+1))+A002262(n)`
-/

namespace A129143.P10605245981925911421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002024 (n + 1)).toNat + A002262 n

end

end A129143.P10605245981925911421

namespace A129143

/-- `A011782(A002024(n+1))+A002262(n)` -/
def P10605245981925911421.Spec : Prop :=
  ∀ n, P10605245981925911421.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P10060400640848280389

`A276618(A025581(n)+n)+A002262(n)`
-/

namespace A129143.P10060400640848280389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276618 (A025581 n + (n : ℤ)).toNat + A002262 n

end

end A129143.P10060400640848280389

namespace A129143

/-- `A276618(A025581(n)+n)+A002262(n)` -/
def P10060400640848280389.Spec : Prop :=
  ∀ n, P10060400640848280389.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P13791038092477516759

`A013620(n-A002262(n))+A002262(n)`
-/

namespace A129143.P13791038092477516759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013620 ((n : ℤ) - A002262 n).toNat + A002262 n

end

end A129143.P13791038092477516759

namespace A129143

/-- `A013620(n-A002262(n))+A002262(n)` -/
def P13791038092477516759.Spec : Prop :=
  ∀ n, P13791038092477516759.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P17824841646856094452

`A036561(n-A002262(n))+A002262(n)`
-/

namespace A129143.P17824841646856094452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 ((n : ℤ) - A002262 n).toNat + A002262 n

end

end A129143.P17824841646856094452

namespace A129143

/-- `A036561(n-A002262(n))+A002262(n)` -/
def P17824841646856094452.Spec : Prop :=
  ∀ n, P17824841646856094452.a n = A129143 (n + 1)

end A129143

/-! ## A129143.P5375327605116777635

`A038207(n-A002262(n))+A002262(n)`
-/

namespace A129143.P5375327605116777635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 ((n : ℤ) - A002262 n).toNat + A002262 n

end

end A129143.P5375327605116777635

namespace A129143

/-- `A038207(n-A002262(n))+A002262(n)` -/
def P5375327605116777635.Spec : Prop :=
  ∀ n, P5375327605116777635.a n = A129143 (n + 1)

end A129143

/-!
# A129144: a(1)=a(2)=1; for n>2: a(n) = (s = sum of all previous terms) minus (maximal square less than s).

The programs for A129144, the canonical program `A129144.P14517758672769090595` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129144 has offset 1).

The definition of A129144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 202 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129144.P14517758672769090595

`Δ[A171746(a(n-2))+a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129144

/-- `Δ[A171746(a(n-2))+a(n-1)]` -/
def P14517758672769090595.Spec : Prop :=
  ∀ n, P14517758672769090595.a n = A129144 (n + 1)

theorem P14517758672769090595.correct : P14517758672769090595.Spec := by
  intro n
  simp only [A129144, Nat.add_sub_cancel]

end A129144

/-! ## A129144.P15407489285896439768

`Δ[A094761(a(n-1))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A129144.P15407489285896439768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  A094761 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129144.P15407489285896439768

namespace A129144

/-- `Δ[A094761(a(n-1))]` -/
def P15407489285896439768.Spec : Prop :=
  ∀ n, P15407489285896439768.a n = A129144 (n + 1)

end A129144

/-! ## A129144.P15417120751471767101

`Δ[A071797(a(n-1))+a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A129144.P15417120751471767101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A071797 (f1 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129144.P15417120751471767101

namespace A129144

/-- `Δ[A071797(a(n-1))+a(n-1)]` -/
def P15417120751471767101.Spec : Prop :=
  ∀ n, P15417120751471767101.a n = A129144 (n + 1)

end A129144

/-! ## A129144.P10429271393801375904

`Δ[A053186(a(n-1))+a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A129144.P10429271393801375904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  A053186 (f1 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129144.P10429271393801375904

namespace A129144

/-- `Δ[A053186(a(n-1))+a(n-1)]` -/
def P10429271393801375904.Spec : Prop :=
  ∀ n, P10429271393801375904.a n = A129144 (n + 1)

end A129144

/-! ## A129144.P15826307037023491517

`Δ[2*a(n-1)-A048760(a(n-1))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A129144.P15826307037023491517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  2 * f1 (n - 1) - A048760 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129144.P15826307037023491517

namespace A129144

/-- `Δ[2*a(n-1)-A048760(a(n-1))]` -/
def P15826307037023491517.Spec : Prop :=
  ∀ n, P15826307037023491517.a n = A129144 (n + 1)

end A129144

/-! ## A129144.P16746360060354227789

`A053186(A094763(floor(n-atan(n))))`
-/

namespace A129144.P16746360060354227789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A094763 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat).toNat

end

end A129144.P16746360060354227789

namespace A129144

/-- `A053186(A094763(floor(n-atan(n))))` -/
def P16746360060354227789.Spec : Prop :=
  ∀ n, P16746360060354227789.a n = A129144 (n + 1)

end A129144

/-!
# A129145: Alternately odd prime and odd composite numbers.

The programs for A129145, there is no canonical definition to state claims against.
-/

/-! ## A129145.P11247768540520472445

`A073920(A129131(1+n))`
-/

namespace A129145.P11247768540520472445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073920 (A129131 (1 + n)).toNat

end

end A129145.P11247768540520472445

/-!
# A129146: a(n) = n-th odd prime minus n-th odd composite number.

The programs for A129146, the canonical program `A129146.P11255753064502351239` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129146 has offset 1).

The definition of A129146 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071904, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129146.P11255753064502351239

`A065091(n+1)-A071904(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A129146

/-- `A065091(n+1)-A071904(n+1)` -/
def P11255753064502351239.Spec : Prop :=
  ∀ n, P11255753064502351239.a n = A129146 (n + 1)

theorem P11255753064502351239.correct : P11255753064502351239.Spec := by
  intro n
  simp only [A129146, Nat.add_sub_cancel]

end A129146

/-! ## A129146.P14764576277048436983

`A154115(1+n)-A146538(n+1)`
-/

namespace A129146.P14764576277048436983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (1 + n) - A146538 (n + 1)

end

end A129146.P14764576277048436983

namespace A129146

/-- `A154115(1+n)-A146538(n+1)` -/
def P14764576277048436983.Spec : Prop :=
  ∀ n, P14764576277048436983.a n = A129146 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14764576277048436983.correct : P14764576277048436983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129146] [A129146.P14764576277048436983.a, A129146.P11255753064502351239.a] [A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A146538, A146538.P12198701133024198961.a, A154115, A154115.P220062109648616098.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A086801, A086801.P17699144881820784956.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a]

end A129146

/-! ## A129146.P16509023543411558677

`∑[A001223(n+1)]-A007921(n+1)`
-/

namespace A129146.P16509023543411558677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A007921 (n + 1)

end

end A129146.P16509023543411558677

namespace A129146

/-- `∑[A001223(n+1)]-A007921(n+1)` -/
def P16509023543411558677.Spec : Prop :=
  ∀ n, P16509023543411558677.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P8109902568266248447

`2*A005097(n+1)-A309355(n+1)`
-/

namespace A129146.P8109902568266248447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005097 (n + 1) - A309355 (n + 1)

end

end A129146.P8109902568266248447

namespace A129146

/-- `2*A005097(n+1)-A309355(n+1)` -/
def P8109902568266248447.Spec : Prop :=
  ∀ n, P8109902568266248447.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P5899406721935219304

`2*(A067076(n+1)-comp[A067076(n+1)])`
-/

namespace A129146.P5899406721935219304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A067076 (n + 1) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ))

end

end A129146.P5899406721935219304

namespace A129146

/-- `2*(A067076(n+1)-comp[A067076(n+1)])` -/
def P5899406721935219304.Spec : Prop :=
  ∀ n, P5899406721935219304.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P2233112377024073500

`A067076(n+1)+A067076(n+1)-A146538(n+1)`
-/

namespace A129146.P2233112377024073500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1) + (A067076 (n + 1) - A146538 (n + 1))

end

end A129146.P2233112377024073500

namespace A129146

/-- `A067076(n+1)+A067076(n+1)-A146538(n+1)` -/
def P2233112377024073500.Spec : Prop :=
  ∀ n, P2233112377024073500.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P8189684168495826590

`A210497(n+1)-(A071904(n+1)+A001223(n+1))`
-/

namespace A129146.P8189684168495826590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210497 (n + 1) - (A071904 (n + 1) + A001223 (n + 1))

end

end A129146.P8189684168495826590

namespace A129146

/-- `A210497(n+1)-(A071904(n+1)+A001223(n+1))` -/
def P8189684168495826590.Spec : Prop :=
  ∀ n, P8189684168495826590.a n = A129146 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8189684168495826590.correct : P8189684168495826590.Spec := by
  intro n
  simp only [A129146, Nat.add_sub_cancel, A129146.P8189684168495826590.a, A129146.P11255753064502351239.a, A001223, A001223.P5034056745985311719.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A210497, A210497.P11511747503835237208.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129146

/-! ## A129146.P5256640854338029880

`A040976(n+2)-A007921(n+1)`
-/

namespace A129146.P5256640854338029880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 2) - A007921 (n + 1)

end

end A129146.P5256640854338029880

namespace A129146

/-- `A040976(n+2)-A007921(n+1)` -/
def P5256640854338029880.Spec : Prop :=
  ∀ n, P5256640854338029880.a n = A129146 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5256640854338029880.correct : P5256640854338029880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129146] [A129146.P5256640854338029880.a, A129146.P11255753064502351239.a] [A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A040976, A040976.P11599754272797435513.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A183063, A183063.P14549643650991336837.a]

end A129146

/-! ## A129146.P10599713592273601298

`A000040(n+2)-A071904(n+1)`
-/

namespace A129146.P10599713592273601298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A071904 (n + 1)

end

end A129146.P10599713592273601298

namespace A129146

/-- `A000040(n+2)-A071904(n+1)` -/
def P10599713592273601298.Spec : Prop :=
  ∀ n, P10599713592273601298.a n = A129146 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10599713592273601298.correct : P10599713592273601298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129146] [A129146.P10599713592273601298.a, A129146.P11255753064502351239.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a]

end A129146

/-! ## A129146.P12752599901227086526

`A006005(n+2)-A071904(n+1)`
-/

namespace A129146.P12752599901227086526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 2) - A071904 (n + 1)

end

end A129146.P12752599901227086526

namespace A129146

/-- `A006005(n+2)-A071904(n+1)` -/
def P12752599901227086526.Spec : Prop :=
  ∀ n, P12752599901227086526.a n = A129146 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12752599901227086526.correct : P12752599901227086526.Spec := by
  intro n
  simp only [A129146, Nat.add_sub_cancel, A129146.P12752599901227086526.a, A129146.P11255753064502351239.a, A006005, A006005.P1228063357782503489.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A000007, A000007.P6599383543502402472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129146

/-! ## A129146.P3208646900128644326

`A065091(n+1)-A014076(n+2)`
-/

namespace A129146.P3208646900128644326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) - A014076 (n + 2)

end

end A129146.P3208646900128644326

namespace A129146

/-- `A065091(n+1)-A014076(n+2)` -/
def P3208646900128644326.Spec : Prop :=
  ∀ n, P3208646900128644326.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P7607909568489608638

`A086801(n+2)-A146538(n+1)`
-/

namespace A129146.P7607909568489608638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 2) - A146538 (n + 1)

end

end A129146.P7607909568489608638

namespace A129146

/-- `A086801(n+2)-A146538(n+1)` -/
def P7607909568489608638.Spec : Prop :=
  ∀ n, P7607909568489608638.a n = A129146 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7607909568489608638.correct : P7607909568489608638.Spec := by
  intro n
  simp only [A129146, Nat.add_sub_cancel, A129146.P7607909568489608638.a, A129146.P11255753064502351239.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A086801, A086801.P17699144881820784956.a, A146538, A146538.P12198701133024198961.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129146

/-! ## A129146.P2370398155897092815

`A006093(n+2)-A309355(n+1)`
-/

namespace A129146.P2370398155897092815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 2) - A309355 (n + 1)

end

end A129146.P2370398155897092815

namespace A129146

/-- `A006093(n+2)-A309355(n+1)` -/
def P2370398155897092815.Spec : Prop :=
  ∀ n, P2370398155897092815.a n = A129146 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2370398155897092815.correct : P2370398155897092815.Spec := by
  intro n
  simp only [A129146, Nat.add_sub_cancel, A129146.P2370398155897092815.a, A129146.P11255753064502351239.a, A006093, A006093.P2906174024863549003.a, A065091, A065091.P6971844946592549357.a, A071904, A071904.P5856362877947548596.a, A309355, A309355.P9345418795961828822.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129146

/-! ## A129146.P14630543562928605575

`A039915(n+2)-A309355(n+1)`
-/

namespace A129146.P14630543562928605575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039915 (n + 2) - A309355 (n + 1)

end

end A129146.P14630543562928605575

namespace A129146

/-- `A039915(n+2)-A309355(n+1)` -/
def P14630543562928605575.Spec : Prop :=
  ∀ n, P14630543562928605575.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P9679916485372751111

`A000040(n+2)-A014076(n+2)`
-/

namespace A129146.P9679916485372751111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A014076 (n + 2)

end

end A129146.P9679916485372751111

namespace A129146

/-- `A000040(n+2)-A014076(n+2)` -/
def P9679916485372751111.Spec : Prop :=
  ∀ n, P9679916485372751111.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P6708751386886698971

`A006005(n+2)-A014076(n+2)`
-/

namespace A129146.P6708751386886698971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 2) - A014076 (n + 2)

end

end A129146.P6708751386886698971

namespace A129146

/-- `A006005(n+2)-A014076(n+2)` -/
def P6708751386886698971.Spec : Prop :=
  ∀ n, P6708751386886698971.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P14532884654403090154

`A078916(n+2)-A165955(n+2)`
-/

namespace A129146.P14532884654403090154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078916 (n + 2) - A165955 (n + 2)

end

end A129146.P14532884654403090154

namespace A129146

/-- `A078916(n+2)-A165955(n+2)` -/
def P14532884654403090154.Spec : Prop :=
  ∀ n, P14532884654403090154.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P17686966697192872961

`A174008(n+2)-A165955(n+2)`
-/

namespace A129146.P17686966697192872961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174008 (n + 2) - A165955 (n + 2)

end

end A129146.P17686966697192872961

namespace A129146

/-- `A174008(n+2)-A165955(n+2)` -/
def P17686966697192872961.Spec : Prop :=
  ∀ n, P17686966697192872961.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P2961071469001139255

`A000040(n+2)-eq[1, A107393(n)]`
-/

namespace A129146.P2961071469001139255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A129146.P2961071469001139255

namespace A129146

/-- `A000040(n+2)-eq[1, A107393(n)]` -/
def P2961071469001139255.Spec : Prop :=
  ∀ n, P2961071469001139255.a n = A129146 (n + 1)

end A129146

/-! ## A129146.P12610118128438282189

`sqrt(A001248(n+2))-A014076(n+2)`
-/

namespace A129146.P12610118128438282189
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 2) : ℝ) - (A014076 (n + 2) : ℝ)

end

end A129146.P12610118128438282189

namespace A129146

/-- `sqrt(A001248(n+2))-A014076(n+2)` -/
def P12610118128438282189.Spec : Prop :=
  ∀ n, P12610118128438282189.a n = (A129146 (n + 1) : ℝ)

end A129146

/-!
# A129147: Expansion of c(x(1+2x)), c(x) the g.f. of A000108.

The programs for A129147, the canonical program `A129147.P14959476626845894139` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129147 has offset 0).

The definition of A129147 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129147.P15664471253177783358

`A025229(n+1)-2*a(n-1)` with `a(0)=1`
-/

namespace A129147.P15664471253177783358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025229 (n + 1) - 2 * a (n - 1)

end

end A129147.P15664471253177783358

namespace A129147

/-- `A025229(n+1)-2*a(n-1)` -/
def P15664471253177783358.Spec : Prop :=
  ∀ n, P15664471253177783358.a n = A129147 n

end A129147

/-! ## A129147.P8144824348419823030

`A025239(n+1)-2*a(n-1)` with `a(0)=1`
-/

namespace A129147.P8144824348419823030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025239 (n + 1) - 2 * a (n - 1)

end

end A129147.P8144824348419823030

namespace A129147

/-- `A025239(n+1)-2*a(n-1)` -/
def P8144824348419823030.Spec : Prop :=
  ∀ n, P8144824348419823030.a n = A129147 n

end A129147

/-! ## A129147.P14959476626845894139

`∑{#}[n, (-1)^(n-#)*C(n, #)*A064641(#)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129147

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A064641(#)]` -/
def P14959476626845894139.Spec : Prop :=
  ∀ n, P14959476626845894139.a n = (A129147 n : ℚ)

end A129147

/-!
# A129148: Expansion of (1-x-sqrt(1-6*x-7*x^2))/(2*(1+2*x)).

The programs for A129148, the canonical program `A129148.P12776063486235120176` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129148 has offset 1).

The definition of A129148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129148.P12776063486235120176

`abs(Δ[A166078(n)])`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129148

/-- `abs(Δ[A166078(n)])` -/
def P12776063486235120176.Spec : Prop :=
  ∀ n, P12776063486235120176.a n = A129148 (n + 1)

theorem P12776063486235120176.correct : P12776063486235120176.Spec := by
  intro n
  simp only [A129148, Nat.add_sub_cancel]

end A129148

/-! ## A129148.P6460025482008520976

`record[Δ[A166078(A008611(n))]]`
-/

namespace A129148.P6460025482008520976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166078 (A008611 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129148.P6460025482008520976

namespace A129148

/-- `record[Δ[A166078(A008611(n))]]` -/
def P6460025482008520976.Spec : Prop :=
  ∀ n, P6460025482008520976.a n = A129148 (n + 1)

end A129148

/-! ## A129148.P9991137515722869181

`abs(A166078(1+n)-A166078(n))`
-/

namespace A129148.P9991137515722869181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A166078 (1 + n) - A166078 n|

end

end A129148.P9991137515722869181

namespace A129148

/-- `abs(A166078(1+n)-A166078(n))` -/
def P9991137515722869181.Spec : Prop :=
  ∀ n, P9991137515722869181.a n = A129148 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9991137515722869181.correct : P9991137515722869181.Spec := by
  intro n
  simp only [A129148, Nat.add_sub_cancel, A129148.P9991137515722869181.a, A129148.P12776063486235120176.f1, A129148.P12776063486235120176.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A129148

/-! ## A129148.P1632392810050511849

`lcm(Δ[A166078(n)], A043537(n+1))`
-/

namespace A129148.P1632392810050511849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166078 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A043537 (n + 1))

end

end A129148.P1632392810050511849

namespace A129148

/-- `lcm(Δ[A166078(n)], A043537(n+1))` -/
def P1632392810050511849.Spec : Prop :=
  ∀ n, (P1632392810050511849.a n : ℤ) = A129148 (n + 1)

end A129148

/-! ## A129148.P9501199092962363775

`gcd(A034188(3*(n+1))*(n+1), Δ[A166078(n)])`
-/

namespace A129148.P9501199092962363775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166078 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034188 (3 * (n + 1)) * (n + 1 : ℤ)) (f1 (n + 1) - f1 n)

end

end A129148.P9501199092962363775

namespace A129148

/-- `gcd(A034188(3*(n+1))*(n+1), Δ[A166078(n)])` -/
def P9501199092962363775.Spec : Prop :=
  ∀ n, (P9501199092962363775.a n : ℤ) = A129148 (n + 1)

end A129148

/-! ## A129148.P15130422616196266467

`gcd(A166078(n+1)-A166078(n), A000038(n))`
-/

namespace A129148.P15130422616196266467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A166078 (n + 1) - A166078 n) (A000038 n)

end

end A129148.P15130422616196266467

namespace A129148

/-- `gcd(A166078(n+1)-A166078(n), A000038(n))` -/
def P15130422616196266467.Spec : Prop :=
  ∀ n, (P15130422616196266467.a n : ℤ) = A129148 (n + 1)

end A129148

/-! ## A129148.P14140769044650875857

`∑{#}[n, (-1)^(n-#)*C(n, #)*A062992(#)]`
-/

namespace A129148.P14140769044650875857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A062992 k : ℚ)

end

end A129148.P14140769044650875857

namespace A129148

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A062992(#)]` -/
def P14140769044650875857.Spec : Prop :=
  ∀ n, P14140769044650875857.a n = (A129148 (n + 1) : ℚ)

end A129148

/-!
# A129149: Permutations with exactly 7 fixed points.

The programs for A129149, the canonical program `A129149.P5471276828600148510` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129149 has offset 7).

The definition of A129149 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129149.P5471276828600148510

`A008290(C(n+8, 2)+7)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129149

/-- `A008290(C(n+8, 2)+7)` -/
def P5471276828600148510.Spec : Prop :=
  ∀ n, P5471276828600148510.a n = A129149 (n + 7)

theorem P5471276828600148510.correct : P5471276828600148510.Spec := by
  intro n
  simp only [A129149, Nat.add_sub_cancel]

end A129149

/-! ## A129149.P16390952741171932457

`C(n+7, 7)*A000166(n)`
-/

namespace A129149.P16390952741171932457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 7) 7 : ℤ) * A000166 n

end

end A129149.P16390952741171932457

namespace A129149

/-- `C(n+7, 7)*A000166(n)` -/
def P16390952741171932457.Spec : Prop :=
  ∀ n, P16390952741171932457.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P8047084552476070010

`abs(A182386(n))*C(n+7, 7)`
-/

namespace A129149.P8047084552476070010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A182386 n| * (Nat.choose (n + 7) 7 : ℤ)

end

end A129149.P8047084552476070010

namespace A129149

/-- `abs(A182386(n))*C(n+7, 7)` -/
def P8047084552476070010.Spec : Prop :=
  ∀ n, P8047084552476070010.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P6122213008898062385

`∑{#}[n, C(n, #)*(-1)^(n-#)*#!]*A000580(n+7)`
-/

namespace A129149.P6122213008898062385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.factorial k : ℚ)) * (A000580 (n + 7) : ℚ)

end

end A129149.P6122213008898062385

namespace A129149

/-- `∑{#}[n, C(n, #)*(-1)^(n-#)*#!]*A000580(n+7)` -/
def P6122213008898062385.Spec : Prop :=
  ∀ n, P6122213008898062385.a n = (A129149 (n + 7) : ℚ)

end A129149

/-! ## A129149.P651395449699290586

`A000166(n)*A000580(n+7)`
-/

namespace A129149.P651395449699290586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A000580 (n + 7)

end

end A129149.P651395449699290586

namespace A129149

/-- `A000166(n)*A000580(n+7)` -/
def P651395449699290586.Spec : Prop :=
  ∀ n, P651395449699290586.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P127156188963197560

`∑[A299338(2*n)]*A000166(n)`
-/

namespace A129149.P127156188963197560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299338 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000166 n

end

end A129149.P127156188963197560

namespace A129149

/-- `∑[A299338(2*n)]*A000166(n)` -/
def P127156188963197560.Spec : Prop :=
  ∀ n, P127156188963197560.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P10508971867301718911

`A000580(n+7)*A008290(A000217(n))`
-/

namespace A129149.P10508971867301718911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7) * A008290 (A000217 n).toNat

end

end A129149.P10508971867301718911

namespace A129149

/-- `A000580(n+7)*A008290(A000217(n))` -/
def P10508971867301718911.Spec : Prop :=
  ∀ n, P10508971867301718911.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P18127106161318621082

`A000580(n+7)*A047920(A000096(n))`
-/

namespace A129149.P18127106161318621082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7) * A047920 (A000096 n).toNat

end

end A129149.P18127106161318621082

namespace A129149

/-- `A000580(n+7)*A047920(A000096(n))` -/
def P18127106161318621082.Spec : Prop :=
  ∀ n, P18127106161318621082.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P13636020389184960248

`A135805(n+1)+A135805(n)-A135804(n+1)`
-/

namespace A129149.P13636020389184960248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135805 (n + 1) + (A135805 n - A135804 (n + 1))

end

end A129149.P13636020389184960248

namespace A129149

/-- `A135805(n+1)+A135805(n)-A135804(n+1)` -/
def P13636020389184960248.Spec : Prop :=
  ∀ n, P13636020389184960248.a n = A129149 (n + 7)

end A129149

/-! ## A129149.P1641575219318574323

`A098825(eq[8, A193739(n)])`
-/

namespace A129149.P1641575219318574323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A129149.P1641575219318574323

namespace A129149

/-- `A098825(eq[8, A193739(n)])` -/
def P1641575219318574323.Spec : Prop :=
  ∀ n, P1641575219318574323.a n = A129149 (n + 7)

end A129149

/-!
# A129150: The n-th arithmetic derivative of 2^3.

The programs for A129150, there is no canonical definition to state claims against.
-/

/-! ## A129150.P1834622579099791095

`A090636(n+2)`
-/

namespace A129150.P1834622579099791095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090636 (n + 2)

end

end A129150.P1834622579099791095

/-! ## A129150.P17033784080869594313

`4*A129284(n)`
-/

namespace A129150.P17033784080869594313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A129284 n

end

end A129150.P17033784080869594313

/-! ## A129150.P17754856175930106965

`A258651(A000096(n+7)+9)`
-/

namespace A129150.P17754856175930106965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258651 (A000096 (n + 7) + 9).toNat

end

end A129150.P17754856175930106965

/-! ## A129150.P1091658720857033785

`record[4*(A129285(A008611(n))-A000038(n))]`
-/

namespace A129150.P1091658720857033785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A129285 (A008611 n).toNat - A000038 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129150.P1091658720857033785

/-! ## A129150.P1034375022233088136

`A003415(a(n-1))` with `a(0)=8`
-/

namespace A129150.P1034375022233088136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  A003415 (a (n - 1)).toNat

end

end A129150.P1034375022233088136

/-!
# A129151: The n-th arithmetic derivative of 3^4.

The programs for A129151, there is no canonical definition to state claims against.
-/

/-! ## A129151.P16145239259148006265

`27*A129285(n)`
-/

namespace A129151.P16145239259148006265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 * A129285 n

end

end A129151.P16145239259148006265

/-! ## A129151.P7050308837008191117

`27*A129284(n+1)`
-/

namespace A129151.P7050308837008191117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 * A129284 (n + 1)

end

end A129151.P7050308837008191117

/-! ## A129151.P17361385722942961895

`Δ[27*∑[A129284(n)]]`
-/

namespace A129151.P17361385722942961895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129284 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129151.P17361385722942961895

/-! ## A129151.P3167314838789245127

`27*A129150(n+1)/4`
-/

namespace A129151.P3167314838789245127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  27 * ((A129150 (n + 1) : ℚ) / 4)

end

end A129151.P3167314838789245127

/-! ## A129151.P4315882078110769962

`27*record[A129284(abs(1-n))]`
-/

namespace A129151.P4315882078110769962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129284 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129151.P4315882078110769962

/-!
# A129153: Rencontres numbers: permutations with exactly 8 fixed points.

The programs for A129153, the canonical program `A129153.P12492241732546876965` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129153 has offset 8).

The definition of A129153 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129153.P12492241732546876965

`A008290(C(n+9, 2)+8)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129153

/-- `A008290(C(n+9, 2)+8)` -/
def P12492241732546876965.Spec : Prop :=
  ∀ n, P12492241732546876965.a n = A129153 (n + 8)

theorem P12492241732546876965.correct : P12492241732546876965.Spec := by
  intro n
  simp only [A129153, Nat.add_sub_cancel]

end A129153

/-! ## A129153.P760929483092357481

`C(n+8, 8)*A000166(n)`
-/

namespace A129153.P760929483092357481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 8) 8 : ℤ) * A000166 n

end

end A129153.P760929483092357481

namespace A129153

/-- `C(n+8, 8)*A000166(n)` -/
def P760929483092357481.Spec : Prop :=
  ∀ n, P760929483092357481.a n = A129153 (n + 8)

end A129153

/-! ## A129153.P4233044899963854288

`A000166(n)*A000581(n+8)`
-/

namespace A129153.P4233044899963854288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n * A000581 (n + 8)

end

end A129153.P4233044899963854288

namespace A129153

/-- `A000166(n)*A000581(n+8)` -/
def P4233044899963854288.Spec : Prop :=
  ∀ n, P4233044899963854288.a n = A129153 (n + 8)

end A129153

/-! ## A129153.P7427709397854625820

`∑[A000580(n+7)]*A000166(n)`
-/

namespace A129153.P7427709397854625820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000166 n

end

end A129153.P7427709397854625820

namespace A129153

/-- `∑[A000580(n+7)]*A000166(n)` -/
def P7427709397854625820.Spec : Prop :=
  ∀ n, P7427709397854625820.a n = A129153 (n + 8)

end A129153

/-! ## A129153.P12222618858584540438

`A000581(n+8)*A047920(A000096(n))`
-/

namespace A129153.P12222618858584540438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8) * A047920 (A000096 n).toNat

end

end A129153.P12222618858584540438

namespace A129153

/-- `A000581(n+8)*A047920(A000096(n))` -/
def P12222618858584540438.Spec : Prop :=
  ∀ n, P12222618858584540438.a n = A129153 (n + 8)

end A129153

/-! ## A129153.P5567295967347468084

`A135806(n+1)+A135806(n)-A135805(n+1)`
-/

namespace A129153.P5567295967347468084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135806 (n + 1) + (A135806 n - A135805 (n + 1))

end

end A129153.P5567295967347468084

namespace A129153

/-- `A135806(n+1)+A135806(n)-A135805(n+1)` -/
def P5567295967347468084.Spec : Prop :=
  ∀ n, P5567295967347468084.a n = A129153 (n + 8)

end A129153

/-! ## A129153.P3604360400964718718

`A098825(A134227(n+7)-3)`
-/

namespace A129153.P3604360400964718718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 (A134227 (n + 7) - 3).toNat

end

end A129153.P3604360400964718718

namespace A129153

/-- `A098825(A134227(n+7)-3)` -/
def P3604360400964718718.Spec : Prop :=
  ∀ n, P3604360400964718718.a n = A129153 (n + 8)

end A129153

/-!
# A129154: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k primitive Dyck factors (n >= 0; 0 <= k <= n).

The programs for A129154, there is no canonical definition to state claims against.
-/

/-! ## A129154.P4405477000945093874

`or(A010051(A088022(n)), A349727(n))`
-/

namespace A129154.P4405477000945093874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010051 (A088022 n).toNat) (A349727 n)

end

end A129154.P4405477000945093874

/-! ## A129154.P14217704137884197103

`or(A092573(A131577(n)), A349727(n))`
-/

namespace A129154.P14217704137884197103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A092573 (A131577 n).toNat) (A349727 n)

end

end A129154.P14217704137884197103

/-! ## A129154.P931042000329694390

`or(A284948(A017006(n)), A349727(n))`
-/

namespace A129154.P931042000329694390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A284948 (A017006 n).toNat) (A349727 n)

end

end A129154.P931042000329694390

/-! ## A129154.P12722981835821866449

`or(A198317(A125278(n)), A349727(n))`
-/

namespace A129154.P12722981835821866449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A198317 (A125278 n).toNat) (A349727 n)

end

end A129154.P12722981835821866449

/-! ## A129154.P13959251008443066798

`or(A010052(A213623(n+2)), A349727(n))`
-/

namespace A129154.P13959251008443066798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010052 (A213623 (n + 2)).toNat) (A349727 n)

end

end A129154.P13959251008443066798

/-!
# A129155: Number of skew Dyck paths of semilength n that have no primitive Dyck factors.

The programs for A129155, there is no canonical definition to state claims against.
-/

/-! ## A129155.P16229396145017112190

`A129154(∑[n])`
-/

namespace A129155.P16229396145017112190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129154 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129155.P16229396145017112190

/-! ## A129155.P813143568771781733

`A194519(A149044(n+1))`
-/

namespace A129155.P813143568771781733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194519 (A149044 (n + 1)).toNat

end

end A129155.P813143568771781733

/-!
# A129156: Number of primitive Dyck factors in all skew Dyck paths of semilength n.

The programs for A129156, there is no canonical definition to state claims against.
-/

/-! ## A129156.P10586801177313114745

`Δ[A033321(n)]-A129158(n)`
-/

namespace A129156.P10586801177313114745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A129158 n

end

end A129156.P10586801177313114745

/-! ## A129156.P18418830403786692360

`A128714(n+1)-A129158(n)`
-/

namespace A129156.P18418830403786692360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 (n + 1) - A129158 n

end

end A129156.P18418830403786692360

/-! ## A129156.P8721053353299564598

`A004526(A184954(n)+A071356(n))`
-/

namespace A129156.P8721053353299564598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A184954 n + A071356 n).toNat

end

end A129156.P8721053353299564598

/-!
# A129157: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k primitive non-Dyck factors (n>=0; 0<=k<=floor((n+1)/3)).

The programs for A129157, there is no canonical definition to state claims against.
-/

/-! ## A129157.P17578148003898114769

`A137940(A345958(n+1)%A124202(n+1))`
-/

namespace A129157.P17578148003898114769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137940 (Int.tmod (A345958 (n + 1)) (A124202 (n + 1))).toNat

end

end A129157.P17578148003898114769

/-!
# A129158: Number of primitive non-Dyck factors in all skew Dyck paths of semilength n.

The programs for A129158, there is no canonical definition to state claims against.
-/

/-! ## A129158.P12437618958802072649

`Δ[A033321(n)]-A129156(n)`
-/

namespace A129158.P12437618958802072649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A129156 n

end

end A129158.P12437618958802072649

/-! ## A129158.P13837266089006987507

`A128714(n+1)-A129156(n)`
-/

namespace A129158.P13837266089006987507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 (n + 1) - A129156 n

end

end A129158.P13837266089006987507

/-! ## A129158.P1686166258858178195

`A129169(n)-A129156(n)%A033321(n)`
-/

namespace A129158.P1686166258858178195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129169 n - Int.tmod (A129156 n) (A033321 n)

end

end A129158.P1686166258858178195

/-! ## A129158.P15806916653153391018

`A033321(n+1)-(A129156(n)+A033321(n))`
-/

namespace A129158.P15806916653153391018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 (n + 1) - (A129156 n + A033321 n)

end

end A129158.P15806916653153391018

/-!
# A129160: Sum of the semi-abscissae of the first returns to the axis over all skew Dyck paths of semilength n.

The programs for A129160, the canonical program `A129160.P1319237836063940696` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129160 has offset 1).

The definition of A129160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129160.P5966073927331593666

`∑{#}[n, (#+1)*A129159(C(n+1, 2)+#+1)]`
-/

namespace A129160.P5966073927331593666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A129159 (Nat.choose (n + 1) 2 + (k + 1))

end

end A129160.P5966073927331593666

namespace A129160

/-- `∑{#}[n, (#+1)*A129159(C(n+1, 2)+#+1)]` -/
def P5966073927331593666.Spec : Prop :=
  ∀ n, P5966073927331593666.a n = A129160 (n + 1)

end A129160

/-! ## A129160.P11340943530583954130

`A045868(n)+Δ[A128743(n)]`
-/

namespace A129160.P11340943530583954130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045868 n + (f1 (n + 1) - f1 n)

end

end A129160.P11340943530583954130

namespace A129160

/-- `A045868(n)+Δ[A128743(n)]` -/
def P11340943530583954130.Spec : Prop :=
  ∀ n, P11340943530583954130.a n = A129160 (n + 1)

end A129160

/-! ## A129160.P14245686473879312418

`Δ[A128743(n)+Δ[A181768(n)]]`
-/

namespace A129160.P14245686473879312418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129160.P14245686473879312418

namespace A129160

/-- `Δ[A128743(n)+Δ[A181768(n)]]` -/
def P14245686473879312418.Spec : Prop :=
  ∀ n, P14245686473879312418.a n = A129160 (n + 1)

end A129160

/-! ## A129160.P11590557958316073466

`Δ[A002212(n)+A128743(n)+A057427(n)]`
-/

namespace A129160.P11590557958316073466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n + (A128743 n + A057427 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129160.P11590557958316073466

namespace A129160

/-- `Δ[A002212(n)+A128743(n)+A057427(n)]` -/
def P11590557958316073466.Spec : Prop :=
  ∀ n, P11590557958316073466.a n = A129160 (n + 1)

end A129160

/-! ## A129160.P1319237836063940696

`A026378(n+1)+A026378(n+1)%A085362(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129160

/-- `A026378(n+1)+A026378(n+1)%A085362(n)` -/
def P1319237836063940696.Spec : Prop :=
  ∀ n, P1319237836063940696.a n = A129160 (n + 1)

theorem P1319237836063940696.correct : P1319237836063940696.Spec := by
  intro n
  simp only [A129160, Nat.add_sub_cancel]

end A129160

/-! ## A129160.P13287999311818434780

`Δ[A085362(n)-A163841(A161680(n))]`
-/

namespace A129160.P13287999311818434780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085362 n - A163841 (A161680 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129160.P13287999311818434780

namespace A129160

/-- `Δ[A085362(n)-A163841(A161680(n))]` -/
def P13287999311818434780.Spec : Prop :=
  ∀ n, P13287999311818434780.a n = A129160 (n + 1)

end A129160

/-!
# A129161: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having height k (1 <= k <= n).

The programs for A129161, there is no canonical definition to state claims against.
-/

/-! ## A129161.P17937725255638807053

`A274384(ceil(sqrt(A282629(n))))`
-/

namespace A129161.P17937725255638807053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274384 ⌈Real.sqrt (A282629 n : ℝ)⌉.toNat

end

end A129161.P17937725255638807053

/-! ## A129161.P15151242386216516713

`A300076(A208919(n+1)+A157221(n))`
-/

namespace A129161.P15151242386216516713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A208919 (n + 1) + A157221 n).toNat

end

end A129161.P15151242386216516713

/-!
# A129162: Sum of heights of all skew Dyck paths of semilength n.

The programs for A129162, there is no canonical definition to state claims against.
-/

/-! ## A129162.P15921518848852701114

`∑{#}[n, (#+1)*A129161(C(n+1, 2)+#+1)]`
-/

namespace A129162.P15921518848852701114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A129161 (Nat.choose (n + 1) 2 + (k + 1))

end

end A129162.P15921518848852701114

/-!
# A129164: Sum of pyramid weights in all skew Dyck paths of semilength n.

The programs for A129164, the canonical program `A129164.P8107668007795355796` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129164 has offset 1).

The definition of A129164 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129164.P8107668007795355796

`∑{#}[n, C(n+1, #+1)*C(2*(#+1), #+1)/2]`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129164

/-- `∑{#}[n, C(n+1, #+1)*C(2*(#+1), #+1)/2]` -/
def P8107668007795355796.Spec : Prop :=
  ∀ n, P8107668007795355796.a n = (A129164 (n + 1) : ℚ)

end A129164

/-! ## A129164.P8741667050706397257

`∑{#}[n, (#+1)*A129163(C(n+1, 2)+#+1)]`
-/

namespace A129164.P8741667050706397257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A129163 (Nat.choose (n + 1) 2 + (k + 1))

end

end A129164.P8741667050706397257

namespace A129164

/-- `∑{#}[n, (#+1)*A129163(C(n+1, 2)+#+1)]` -/
def P8741667050706397257.Spec : Prop :=
  ∀ n, P8741667050706397257.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P7476505957551266865

`∑[A026378(1+n)]`
-/

namespace A129164.P7476505957551266865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026378 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P7476505957551266865

namespace A129164

/-- `∑[A026378(1+n)]` -/
def P7476505957551266865.Spec : Prop :=
  ∀ n, P7476505957551266865.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P9243682647455337067

`∑[A026380(2*n)]`
-/

namespace A129164.P9243682647455337067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026380 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P9243682647455337067

namespace A129164

/-- `∑[A026380(2*n)]` -/
def P9243682647455337067.Spec : Prop :=
  ∀ n, P9243682647455337067.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P2366846281586926703

`∑[A026387(n)/2]`
-/

namespace A129164.P2366846281586926703
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026387 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P2366846281586926703

namespace A129164

/-- `∑[A026387(n)/2]` -/
def P2366846281586926703.Spec : Prop :=
  ∀ n, P2366846281586926703.a n = (A129164 (n + 1) : ℚ)

end A129164

/-! ## A129164.P15070643211201540800

`∑[abs(Δ[A242586(n)])]`
-/

namespace A129164.P15070643211201540800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242586 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P15070643211201540800

namespace A129164

/-- `∑[abs(Δ[A242586(n)])]` -/
def P15070643211201540800.Spec : Prop :=
  ∀ n, P15070643211201540800.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P10719255808023690091

`∑[A026392(Δ[n²])]`
-/

namespace A129164.P10719255808023690091
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026392 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P10719255808023690091

namespace A129164

/-- `∑[A026392(Δ[n²])]` -/
def P10719255808023690091.Spec : Prop :=
  ∀ n, P10719255808023690091.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P17896769914137806429

`A242586(n+1)-1`
-/

namespace A129164.P17896769914137806429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242586 (n + 1) - 1

end

end A129164.P17896769914137806429

namespace A129164

/-- `A242586(n+1)-1` -/
def P17896769914137806429.Spec : Prop :=
  ∀ n, P17896769914137806429.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P1067304365043308557

`∑[A085362(n+1)/2]`
-/

namespace A129164.P1067304365043308557
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085362 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P1067304365043308557

namespace A129164

/-- `∑[A085362(n+1)/2]` -/
def P1067304365043308557.Spec : Prop :=
  ∀ n, P1067304365043308557.a n = (A129164 (n + 1) : ℚ)

end A129164

/-! ## A129164.P8563351956543737258

`∑{#}[n, C(n, #)*A165205(#)]`
-/

namespace A129164.P8563351956543737258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A165205 k

end

end A129164.P8563351956543737258

namespace A129164

/-- `∑{#}[n, C(n, #)*A165205(#)]` -/
def P8563351956543737258.Spec : Prop :=
  ∀ n, P8563351956543737258.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P9573252517495326125

`A026380(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A129164.P9573252517495326125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026380 (n + n) + a (n - 1)

end

end A129164.P9573252517495326125

namespace A129164

/-- `A026380(n+n)+a(n-1)` -/
def P9573252517495326125.Spec : Prop :=
  ∀ n, P9573252517495326125.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P15124523193939474250

`A102319(n+1)-(A097861(n+1)+1)`
-/

namespace A129164.P15124523193939474250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102319 (n + 1) - (A097861 (n + 1) + 1)

end

end A129164.P15124523193939474250

namespace A129164

/-- `A102319(n+1)-(A097861(n+1)+1)` -/
def P15124523193939474250.Spec : Prop :=
  ∀ n, P15124523193939474250.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P12125812687941869458

`∑[Δ[A026375(n)]/2]`
-/

namespace A129164.P12125812687941869458
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026375 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P12125812687941869458

namespace A129164

/-- `∑[Δ[A026375(n)]/2]` -/
def P12125812687941869458.Spec : Prop :=
  ∀ n, P12125812687941869458.a n = (A129164 (n + 1) : ℚ)

end A129164

/-! ## A129164.P10979974593345751980

`floor(A026375(n+1)/2)`
-/

namespace A129164.P10979974593345751980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026375 (n + 1) : ℚ) / 2⌋

end

end A129164.P10979974593345751980

namespace A129164

/-- `floor(A026375(n+1)/2)` -/
def P10979974593345751980.Spec : Prop :=
  ∀ n, P10979974593345751980.a n = A129164 (n + 1)

end A129164

/-! ## A129164.P12251436395275804501

`(A026380(2*n+1)-1)/2`
-/

namespace A129164.P12251436395275804501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026380 (2 * n + 1) - 1 : ℚ) / 2

end

end A129164.P12251436395275804501

namespace A129164

/-- `(A026380(2*n+1)-1)/2` -/
def P12251436395275804501.Spec : Prop :=
  ∀ n, P12251436395275804501.a n = (A129164 (n + 1) : ℚ)

end A129164

/-! ## A129164.P16149542922474376651

`∑[A126791(∑[n])]`
-/

namespace A129164.P16149542922474376651
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126791 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129164.P16149542922474376651

namespace A129164

/-- `∑[A126791(∑[n])]` -/
def P16149542922474376651.Spec : Prop :=
  ∀ n, P16149542922474376651.a n = A129164 (n + 1)

end A129164

/-!
# A129166: Number of skew Dyck paths of semilength n with no base pyramids.

The programs for A129166, there is no canonical definition to state claims against.
-/

/-! ## A129166.P3398311128291727568

`A129165(∑[n])`
-/

namespace A129166.P3398311128291727568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129165 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129166.P3398311128291727568

/-!
# A129167: Number of base pyramids in all skew Dyck paths of semilength n.

The programs for A129167, the canonical program `A129167.P2551358773714472388` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129167 has offset 0).

The definition of A129167 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129167.P1956393233139223144

`∑{#}[n, #*A129165(C(n+1, 2)+#)]`
-/

namespace A129167.P1956393233139223144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℤ) * A129165 (Nat.choose (n + 1) 2 + k)

end

end A129167.P1956393233139223144

namespace A129167

/-- `∑{#}[n, #*A129165(C(n+1, 2)+#)]` -/
def P1956393233139223144.Spec : Prop :=
  ∀ n, P1956393233139223144.a n = A129167 n

end A129167

/-! ## A129167.P11999286463751513250

`abs(A091699(n+1))`
-/

namespace A129167.P11999286463751513250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091699 (n + 1)|

end

end A129167.P11999286463751513250

namespace A129167

/-- `abs(A091699(n+1))` -/
def P11999286463751513250.Spec : Prop :=
  ∀ n, P11999286463751513250.a n = A129167 n

end A129167

/-! ## A129167.P2551358773714472388

`∑[A033321(n)]-1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129167

/-- `∑[A033321(n)]-1` -/
def P2551358773714472388.Spec : Prop :=
  ∀ n, P2551358773714472388.a n = A129167 n

theorem P2551358773714472388.correct : P2551358773714472388.Spec := by
  intro n
  simp only [A129167]

end A129167

/-! ## A129167.P11743296697789748988

`A138415(1+n)-1`
-/

namespace A129167.P11743296697789748988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138415 (1 + n) - 1

end

end A129167.P11743296697789748988

namespace A129167

/-- `A138415(1+n)-1` -/
def P11743296697789748988.Spec : Prop :=
  ∀ n, P11743296697789748988.a n = A129167 n

end A129167

/-! ## A129167.P3908795742202393562

`∑[∑[A128714(n)]]+n`
-/

namespace A129167.P3908795742202393562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A129167.P3908795742202393562

namespace A129167

/-- `∑[∑[A128714(n)]]+n` -/
def P3908795742202393562.Spec : Prop :=
  ∀ n, P3908795742202393562.a n = A129167 n

end A129167

/-! ## A129167.P16184045364091169083

`∑[∑[A128714(A254667(n))]]`
-/

namespace A129167.P16184045364091169083
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 (A254667 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129167.P16184045364091169083

namespace A129167

/-- `∑[∑[A128714(A254667(n))]]` -/
def P16184045364091169083.Spec : Prop :=
  ∀ n, P16184045364091169083.a n = A129167 n

end A129167

/-! ## A129167.P7638275513359137014

`∑[A033321(n)*A057427(n)]`
-/

namespace A129167.P7638275513359137014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n * A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129167.P7638275513359137014

namespace A129167

/-- `∑[A033321(n)*A057427(n)]` -/
def P7638275513359137014.Spec : Prop :=
  ∀ n, P7638275513359137014.a n = A129167 n

end A129167

/-! ## A129167.P2947543010605400881

`∑[xor(A000007(n), A033321(n))]`
-/

namespace A129167.P2947543010605400881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A033321 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129167.P2947543010605400881

namespace A129167

/-- `∑[xor(A000007(n), A033321(n))]` -/
def P2947543010605400881.Spec : Prop :=
  ∀ n, P2947543010605400881.a n = A129167 n

end A129167

/-! ## A129167.P15148892599759239639

`A033999(n)*A091699(n+1)`
-/

namespace A129167.P15148892599759239639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A091699 (n + 1)

end

end A129167.P15148892599759239639

namespace A129167

/-- `A033999(n)*A091699(n+1)` -/
def P15148892599759239639.Spec : Prop :=
  ∀ n, P15148892599759239639.a n = A129167 n

end A129167

/-! ## A129167.P4440906317106539932

`lcm(A033999(n+1), A091699(n+1))`
-/

namespace A129167.P4440906317106539932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033999 (n + 1)) (A091699 (n + 1))

end

end A129167.P4440906317106539932

namespace A129167

/-- `lcm(A033999(n+1), A091699(n+1))` -/
def P4440906317106539932.Spec : Prop :=
  ∀ n, (P4440906317106539932.a n : ℤ) = A129167 n

end A129167

/-! ## A129167.P5591746795761559855

`A007317(n+1)-A033321(n)`
-/

namespace A129167.P5591746795761559855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (n + 1) - A033321 n

end

end A129167.P5591746795761559855

namespace A129167

/-- `A007317(n+1)-A033321(n)` -/
def P5591746795761559855.Spec : Prop :=
  ∀ n, P5591746795761559855.a n = A129167 n

end A129167

/-! ## A129167.P12316240579214664134

`A181768(n+1)-A033321(n)`
-/

namespace A129167.P12316240579214664134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 (n + 1) - A033321 n

end

end A129167.P12316240579214664134

namespace A129167

/-- `A181768(n+1)-A033321(n)` -/
def P12316240579214664134.Spec : Prop :=
  ∀ n, P12316240579214664134.a n = A129167 n

end A129167

/-! ## A129167.P11799012760336115028

`A055879(2*(n+1))-A033321(n)`
-/

namespace A129167.P11799012760336115028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055879 (2 * (n + 1)) - A033321 n

end

end A129167.P11799012760336115028

namespace A129167

/-- `A055879(2*(n+1))-A033321(n)` -/
def P11799012760336115028.Spec : Prop :=
  ∀ n, P11799012760336115028.a n = A129167 n

end A129167

/-! ## A129167.P4315190133670802122

`A007317(n+1)+A128714(n)-A002212(n)`
-/

namespace A129167.P4315190133670802122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (n + 1) + (A128714 n - A002212 n)

end

end A129167.P4315190133670802122

namespace A129167

/-- `A007317(n+1)+A128714(n)-A002212(n)` -/
def P4315190133670802122.Spec : Prop :=
  ∀ n, P4315190133670802122.a n = A129167 n

end A129167

/-! ## A129167.P4830295518343471509

`A007317(n+2)%A033321(n+1)`
-/

namespace A129167.P4830295518343471509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007317 (n + 2)) (A033321 (n + 1))

end

end A129167.P4830295518343471509

namespace A129167

/-- `A007317(n+2)%A033321(n+1)` -/
def P4830295518343471509.Spec : Prop :=
  ∀ n, P4830295518343471509.a n = A129167 n

end A129167

/-! ## A129167.P1929364624968027187

`A128730(n+1)-A128726(n+1)`
-/

namespace A129167.P1929364624968027187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128730 (n + 1) - A128726 (n + 1)

end

end A129167.P1929364624968027187

namespace A129167

/-- `A128730(n+1)-A128726(n+1)` -/
def P1929364624968027187.Spec : Prop :=
  ∀ n, P1929364624968027187.a n = A129167 n

end A129167

/-! ## A129167.P11543645801932924268

`A128732(n+1)-2*A128726(n+1)`
-/

namespace A129167.P11543645801932924268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 (n + 1) - 2 * A128726 (n + 1)

end

end A129167.P11543645801932924268

namespace A129167

/-- `A128732(n+1)-2*A128726(n+1)` -/
def P11543645801932924268.Spec : Prop :=
  ∀ n, P11543645801932924268.a n = A129167 n

end A129167

/-! ## A129167.P7984858903765904401

`2*A128730(n+1)-A128732(n+1)`
-/

namespace A129167.P7984858903765904401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128730 (n + 1) - A128732 (n + 1)

end

end A129167.P7984858903765904401

namespace A129167

/-- `2*A128730(n+1)-A128732(n+1)` -/
def P7984858903765904401.Spec : Prop :=
  ∀ n, P7984858903765904401.a n = A129167 n

end A129167

/-! ## A129167.P5773915139601643819

`A303952(n+1)-(A262664(n+1)+1)`
-/

namespace A129167.P5773915139601643819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303952 (n + 1) - (A262664 (n + 1) + 1)

end

end A129167.P5773915139601643819

namespace A129167

/-- `A303952(n+1)-(A262664(n+1)+1)` -/
def P5773915139601643819.Spec : Prop :=
  ∀ n, P5773915139601643819.a n = A129167 n

end A129167

/-! ## A129167.P9712988529576506601

`∑[A110877(∑[n])]-1`
-/

namespace A129167.P9712988529576506601
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110877 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A129167.P9712988529576506601

namespace A129167

/-- `∑[A110877(∑[n])]-1` -/
def P9712988529576506601.Spec : Prop :=
  ∀ n, P9712988529576506601.a n = A129167 n

end A129167

/-!
# A129169: Number of UU's starting at level 0 in all skew Dyck paths of semilength n.

The programs for A129169, the canonical program `A129169.P1929904711446876169` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129169 has offset 0).

The definition of A129169 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129169.P1929904711446876169

`A122737(n+2)%A033321(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A129169

/-- `A122737(n+2)%A033321(n+1)` -/
def P1929904711446876169.Spec : Prop :=
  ∀ n, P1929904711446876169.a n = A129169 n

theorem P1929904711446876169.correct : P1929904711446876169.Spec := by
  intro n
  simp only [A129169]

end A129169

/-! ## A129169.P14718104914309667152

`A002215(A005408(n+1))%A033321(n+1)`
-/

namespace A129169.P14718104914309667152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002215 (A005408 (n + 1)).toNat) (A033321 (n + 1))

end

end A129169.P14718104914309667152

namespace A129169

/-- `A002215(A005408(n+1))%A033321(n+1)` -/
def P14718104914309667152.Spec : Prop :=
  ∀ n, P14718104914309667152.a n = A129169 n

end A129169

/-! ## A129169.P5849619285688275709

`A002215(A004273(n+2))%A033321(n+1)`
-/

namespace A129169.P5849619285688275709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002215 (A004273 (n + 2)).toNat) (A033321 (n + 1))

end

end A129169.P5849619285688275709

namespace A129169

/-- `A002215(A004273(n+2))%A033321(n+1)` -/
def P5849619285688275709.Spec : Prop :=
  ∀ n, P5849619285688275709.a n = A129169 n

end A129169

/-! ## A129169.P13516446824670274680

`Δ[A033321(n)-A007317(n+1)%A033321(n)]`
-/

namespace A129169.P13516446824670274680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n - Int.tmod (A007317 (n + 1)) (A033321 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129169.P13516446824670274680

namespace A129169

/-- `Δ[A033321(n)-A007317(n+1)%A033321(n)]` -/
def P13516446824670274680.Spec : Prop :=
  ∀ n, P13516446824670274680.a n = A129169 n

end A129169

/-! ## A129169.P12067778590331512020

`A110877(A000124(n))-A033321(n)`
-/

namespace A129169.P12067778590331512020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110877 (A000124 n).toNat - A033321 n

end

end A129169.P12067778590331512020

namespace A129169

/-- `A110877(A000124(n))-A033321(n)` -/
def P12067778590331512020.Spec : Prop :=
  ∀ n, P12067778590331512020.a n = A129169 n

end A129169

/-! ## A129169.P198539799730910794

`A110877(A000124(n))-A110877(A000217(n))`
-/

namespace A129169.P198539799730910794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110877 (A000124 n).toNat - A110877 (A000217 n).toNat

end

end A129169.P198539799730910794

namespace A129169

/-- `A110877(A000124(n))-A110877(A000217(n))` -/
def P198539799730910794.Spec : Prop :=
  ∀ n, P198539799730910794.a n = A129169 n

end A129169

/-!
# A129171: Sum of the heights of the peaks in all skew Dyck paths of semilength n.

The programs for A129171, there is no canonical definition to state claims against.
-/

/-! ## A129171.P2954955858601738658

`A027868(A184884(2*n+1))`
-/

namespace A129171.P2954955858601738658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 (A184884 (2 * n + 1)).toNat

end

end A129171.P2954955858601738658

/-! ## A129171.P7659093027517375258

`(n²-floor(atan(n)))*A239701(A031973(n))`
-/

namespace A129171.P7659093027517375258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - ⌊Real.arctan (n : ℝ)⌋) * A239701 (A031973 n).toNat

end

end A129171.P7659093027517375258

/-!
# A129172: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n such that the area between the x-axis and the path is k (n >= 0, 0 <= k <= n^2).

The programs for A129172, there is no canonical definition to state claims against.
-/

/-! ## A129172.P1707709369055055807

`A001221(A060100(A123547(n)))`
-/

namespace A129172.P1707709369055055807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A060100 (A123547 n).toNat).toNat

end

end A129172.P1707709369055055807

/-! ## A129172.P4923326797534099975

`A000120(A167151(A123547(n)²))`
-/

namespace A129172.P4923326797534099975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A167151 (A123547 n ^ 2).toNat).toNat

end

end A129172.P4923326797534099975

/-! ## A129172.P7593908164366160173

`A001222(A000108(A123547(n)+1))`
-/

namespace A129172.P7593908164366160173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000108 (A123547 n + 1).toNat).toNat

end

end A129172.P7593908164366160173

/-! ## A129172.P6476257523711461890

`∑{e}[A000108(A123547(n)+1), A000032(#)]`
-/

namespace A129172.P6476257523711461890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A123547 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000032 (Nat.factorization (f1 n).natAbs p)

end

end A129172.P6476257523711461890

/-! ## A129172.P13478242460181666229

`∑{e}[A000108(A123547(n)+1), A005117(#)]`
-/

namespace A129172.P13478242460181666229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A123547 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005117 (Nat.factorization (f1 n).natAbs p)

end

end A129172.P13478242460181666229

/-!
# A129173: Total area below all skew Dyck paths of semilength n.

The programs for A129173, there is no canonical definition to state claims against.
-/

/-! ## A129173.P3116802142559738573

`Δ[A129171(n)]-A026378(n+1)`
-/

namespace A129173.P3116802142559738573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129171 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A026378 (n + 1)

end

end A129173.P3116802142559738573

/-! ## A129173.P3370431126900313881

`A002266(A257285(n)-A006483(n))`
-/

namespace A129173.P3370431126900313881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A257285 n - A006483 n).toNat

end

end A129173.P3370431126900313881

/-!
# A129174: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n such that the sum of the peak-abscissae is k (0 <= k <= n^2).

The programs for A129174, there is no canonical definition to state claims against.
-/

/-! ## A129174.P15645165443090469981

`A226464((n+9)*A069232(n+1))`
-/

namespace A129174.P15645165443090469981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226464 ((n + 9 : ℤ) * A069232 (n + 1)).toNat

end

end A129174.P15645165443090469981

/-! ## A129174.P13673534598447334497

`A323239(A109588(p?[A245289(n+1)]))`
-/

namespace A129174.P13673534598447334497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323239 (A109588 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A129174.P13673534598447334497

/-! ## A129174.P9959242644815596313

`A145361(A128333(n+1))`
-/

namespace A129174.P9959242644815596313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145361 (A128333 (n + 1)).toNat

end

end A129174.P9959242644815596313

/-! ## A129174.P4727306192629176323

`A344617(gcd(A107742(3*n+4), A327263(3*n+4)))`
-/

namespace A129174.P4727306192629176323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344617 (Int.gcd (A107742 (3 * n + 4)) (A327263 (3 * n + 4)))

end

end A129174.P4727306192629176323

/-! ## A129174.P15534280781427088216

`A071002(A046124(n+1))`
-/

namespace A129174.P15534280781427088216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071002 (A046124 (n + 1)).toNat

end

end A129174.P15534280781427088216

/-!
# A129175: Triangle read by rows: MacMahon's q-analog of the Catalan numbers.

The programs for A129175, there is no canonical definition to state claims against.
-/

/-! ## A129175.P828204925144881798

`A129174(lt[0, A129172(n)])`
-/

namespace A129175.P828204925144881798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129174 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A129175.P828204925144881798

/-! ## A129175.P2030545471270264240

`A001221(A150360(A081285(n)))`
-/

namespace A129175.P2030545471270264240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A150360 (A081285 n).toNat).toNat

end

end A129175.P2030545471270264240

/-! ## A129175.P9785832754835248899

`∑{e}[A150360(A081285(n)), A000265(#)]`
-/

namespace A129175.P9785832754835248899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150360 (A081285 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000265 (Nat.factorization (f1 n).natAbs p)

end

end A129175.P9785832754835248899

/-! ## A129175.P17504655163321362716

`∑{e}[A150360(A081285(n)), A002487(#)]`
-/

namespace A129175.P17504655163321362716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150360 (A081285 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A002487 (Nat.factorization (f1 n).natAbs p)

end

end A129175.P17504655163321362716

/-! ## A129175.P3532276541394719519

`A125005(A024556(n+1))`
-/

namespace A129175.P3532276541394719519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (A024556 (n + 1)).toNat

end

end A129175.P3532276541394719519

/-!
# A129180: Total area below all Schroeder paths of semilength n.

The programs for A129180, the canonical program `A129180.P7619671228952585693` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129180 has offset 0).

The definition of A129180 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129180.P7619671228952585693

`Δ[A001108(n)-A123164(n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129180

/-- `Δ[A001108(n)-A123164(n)]` -/
def P7619671228952585693.Spec : Prop :=
  ∀ n, P7619671228952585693.a n = A129180 n

theorem P7619671228952585693.correct : P7619671228952585693.Spec := by
  intro n
  simp only [A129180]

end A129180

/-! ## A129180.P13885219157403447501

`A002315(n)-Δ[A123164(n)]`
-/

namespace A129180.P13885219157403447501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n - (f1 (n + 1) - f1 n)

end

end A129180.P13885219157403447501

namespace A129180

/-- `A002315(n)-Δ[A123164(n)]` -/
def P13885219157403447501.Spec : Prop :=
  ∀ n, P13885219157403447501.a n = A129180 n

end A129180

/-! ## A129180.P16269020015792989886

`Δ[A277661(n)]-A002002(n)`
-/

namespace A129180.P16269020015792989886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277661 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002002 n

end

end A129180.P16269020015792989886

namespace A129180

/-- `Δ[A277661(n)]-A002002(n)` -/
def P16269020015792989886.Spec : Prop :=
  ∀ n, P16269020015792989886.a n = A129180 n

end A129180

/-! ## A129180.P1493693718535615377

`A110127(n+1)+A110127(n)`
-/

namespace A129180.P1493693718535615377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110127 (n + 1) + A110127 n

end

end A129180.P1493693718535615377

namespace A129180

/-- `A110127(n+1)+A110127(n)` -/
def P1493693718535615377.Spec : Prop :=
  ∀ n, P1493693718535615377.a n = A129180 n

end A129180

/-! ## A129180.P13390315486621993088

`Δ[A111352(2*n+1)-A123164(n)]`
-/

namespace A129180.P13390315486621993088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111352 (2 * n + 1) - A123164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129180.P13390315486621993088

namespace A129180

/-- `Δ[A111352(2*n+1)-A123164(n)]` -/
def P13390315486621993088.Spec : Prop :=
  ∀ n, P13390315486621993088.a n = A129180 n

end A129180

/-!
# A129182: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n such that the area between the x-axis and the path is k (n>=0; 0<=k<=n^2).

The programs for A129182, there is no canonical definition to state claims against.
-/

/-! ## A129182.P9686816468560108434

`A154537(A250486(n))*A215530(A247160(n+1))`
-/

namespace A129182.P9686816468560108434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154537 (A250486 n).toNat * A215530 (A247160 (n + 1)).toNat

end

end A129182.P9686816468560108434

/-! ## A129182.P12850396823692369958

`and(A088534(A005067(n+1)), A288905(n))`
-/

namespace A129182.P12850396823692369958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088534 (A005067 (n + 1)).toNat) (A288905 n)

end

end A129182.P12850396823692369958

/-! ## A129182.P17557619314038750414

`and(A080956(A334251(n)), A333254(n+1))`
-/

namespace A129182.P17557619314038750414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A080956 (A334251 n).toNat) (A333254 (n + 1))

end

end A129182.P17557619314038750414

/-! ## A129182.P15737765188626837334

`A147645(or(A008892(n), A298008(n+1)))`
-/

namespace A129182.P15737765188626837334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147645 (Int.lor (A008892 n) (A298008 (n + 1))).toNat

end

end A129182.P15737765188626837334

/-! ## A129182.P17323315169303120635

`and(A054576(2*n+1), A080956(A334251(n)))`
-/

namespace A129182.P17323315169303120635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054576 (2 * n + 1)) (A080956 (A334251 n).toNat)

end

end A129182.P17323315169303120635

/-!
# A129183: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n such that the sum of the height of the peaks is k (n>=0; n<=k<=floor((n+1)^2/4)).

The programs for A129183, there is no canonical definition to state claims against.
-/

/-! ## A129183.P5868527777821259619

`and(∑[A130058(2*n+5)], A130070(3*n+2))`
-/

namespace A129183.P5868527777821259619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130058 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A130070 (3 * n + 2))

end

end A129183.P5868527777821259619

/-! ## A129183.P18131827673421020879

`A173611(n)%A066012(A240911(n+1))`
-/

namespace A129183.P18131827673421020879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A173611 n) (A066012 (A240911 (n + 1)).toNat)

end

end A129183.P18131827673421020879

/-! ## A129183.P17873017511825227775

`and(A117592(A192633(n)), A124084(n+3))`
-/

namespace A129183.P17873017511825227775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A117592 (A192633 n).toNat) (A124084 (n + 3))

end

end A129183.P17873017511825227775

/-! ## A129183.P16412912426763880270

`A234696(n+1)%A124844(A020639(n+2))`
-/

namespace A129183.P16412912426763880270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A234696 (n + 1)) (A124844 (A020639 (n + 2)).toNat)

end

end A129183.P16412912426763880270

/-!
# A129184: Shift operator, right.

The programs for A129184, the canonical program `A129184.P10440994507416109383` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129184 has offset 1).

The definition of A129184 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129184.P10440994507416109383

`A010054(n+2)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129184

/-- `A010054(n+2)` -/
def P10440994507416109383.Spec : Prop :=
  ∀ n, P10440994507416109383.a n = A129184 (n + 1)

theorem P10440994507416109383.correct : P10440994507416109383.Spec := by
  intro n
  simp only [A129184, Nat.add_sub_cancel]

end A129184

/-! ## A129184.P1588952241016000161

`T(n-1,k-1)` with `a(0)=0, a(1)=1`
-/

namespace A129184.P1588952241016000161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n

end

end A129184.P1588952241016000161

namespace A129184

/-- `T(n-1,k-1)` -/
def P1588952241016000161.Spec : Prop :=
  ∀ n, (P1588952241016000161.a n : ℤ) = A129184 (n + 1)

end A129184

/-! ## A129184.P17385099593900774898

`char[∑[n]-2]`
-/

namespace A129184.P17385099593900774898
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129184.P17385099593900774898

namespace A129184

/-- `char[∑[n]-2]` -/
def P17385099593900774898.Spec : Prop :=
  ∀ n, (P17385099593900774898.a n : ℤ) = A129184 (n + 1)

end A129184

/-! ## A129184.P1067620916194810727

`Δ[row(1+n)]`
-/

namespace A129184.P1067620916194810727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129184.P1067620916194810727

namespace A129184

/-- `Δ[row(1+n)]` -/
def P1067620916194810727.Spec : Prop :=
  ∀ n, P1067620916194810727.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P1150576830399386583

`Δ[fp[∑[n-1]]]`
-/

namespace A129184.P1150576830399386583
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129184.P1150576830399386583

namespace A129184

/-- `Δ[fp[∑[n-1]]]` -/
def P1150576830399386583.Spec : Prop :=
  ∀ n, P1150576830399386583.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P16380729377688545935

`abs(Δ[fp[∑[n+2]]])`
-/

namespace A129184.P16380729377688545935
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A129184.P16380729377688545935

namespace A129184

/-- `abs(Δ[fp[∑[n+2]]])` -/
def P16380729377688545935.Spec : Prop :=
  ∀ n, P16380729377688545935.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P12024347739635317796

`Δ[fp[∑[n+2]]]²`
-/

namespace A129184.P12024347739635317796
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A129184.P12024347739635317796

namespace A129184

/-- `Δ[fp[∑[n+2]]]²` -/
def P12024347739635317796.Spec : Prop :=
  ∀ n, P12024347739635317796.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P14133288832550416686

`sqrt(Δ[fp[∑[n+2]]])`
-/

namespace A129184.P14133288832550416686
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)

end

end A129184.P14133288832550416686

namespace A129184

/-- `sqrt(Δ[fp[∑[n+2]]])` -/
def P14133288832550416686.Spec : Prop :=
  ∀ n, P14133288832550416686.a n = (A129184 (n + 1) : ℝ)

end A129184

/-! ## A129184.P11160474686041669796

`1-char[row(n)+n]`
-/

namespace A129184.P11160474686041669796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A129184.P11160474686041669796

namespace A129184

/-- `1-char[row(n)+n]` -/
def P11160474686041669796.Spec : Prop :=
  ∀ n, P11160474686041669796.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P2379805691675126090

`a(n-fp[∑[n]])` with `a(0)=0, a(1)=1`
-/

namespace A129184.P2379805691675126090
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A129184.P2379805691675126090

namespace A129184

/-- `a(n-fp[∑[n]])` -/
def P2379805691675126090.Spec : Prop :=
  ∀ n, (P2379805691675126090.a n : ℤ) = A129184 (n + 1)

end A129184

/-! ## A129184.P15465232753050834319

`Δ[fp[∑[n+2]]]^3`
-/

namespace A129184.P15465232753050834319
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 3

end

end A129184.P15465232753050834319

namespace A129184

/-- `Δ[fp[∑[n+2]]]^3` -/
def P15465232753050834319.Spec : Prop :=
  ∀ n, P15465232753050834319.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P6025885570509000017

`log(ratio[exp(fp[∑[n-1]])])`
-/

namespace A129184.P6025885570509000017
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (f1 (n + 1) / f1 n)

end

end A129184.P6025885570509000017

namespace A129184

/-- `log(ratio[exp(fp[∑[n-1]])])` -/
def P6025885570509000017.Spec : Prop :=
  ∀ n, P6025885570509000017.a n = (A129184 (n + 1) : ℝ)

end A129184

/-! ## A129184.P9664177000112339278

`ceil(log(ratio[fp[∑[n-1]]]))`
-/

namespace A129184.P9664177000112339278
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)⌉

end

end A129184.P9664177000112339278

namespace A129184

/-- `ceil(log(ratio[fp[∑[n-1]]]))` -/
def P9664177000112339278.Spec : Prop :=
  ∀ n, P9664177000112339278.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P2723536262789524567

`ceil(log2(ratio[fp[∑[n-1]]]))`
-/

namespace A129184.P2723536262789524567
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)⌉

end

end A129184.P2723536262789524567

namespace A129184

/-- `ceil(log2(ratio[fp[∑[n-1]]]))` -/
def P2723536262789524567.Spec : Prop :=
  ∀ n, P2723536262789524567.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P3518767733440815968

`ceil(sin(Δ[char[∑[n+2]]]))`
-/

namespace A129184.P3518767733440815968
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)⌉

end

end A129184.P3518767733440815968

namespace A129184

/-- `ceil(sin(Δ[char[∑[n+2]]]))` -/
def P3518767733440815968.Spec : Prop :=
  ∀ n, P3518767733440815968.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P34035690198199384

`ceil(atan(Δ[char[∑[n+2]]]))`
-/

namespace A129184.P34035690198199384
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)⌉

end

end A129184.P34035690198199384

namespace A129184

/-- `ceil(atan(Δ[char[∑[n+2]]]))` -/
def P34035690198199384.Spec : Prop :=
  ∀ n, P34035690198199384.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P7779739745221589011

`ceil(Δ[cosh(char[∑[n+2]])])`
-/

namespace A129184.P7779739745221589011
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cosh ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A129184.P7779739745221589011

namespace A129184

/-- `ceil(Δ[cosh(char[∑[n+2]])])` -/
def P7779739745221589011.Spec : Prop :=
  ∀ n, P7779739745221589011.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P5508953057602294052

`ceil(tanh(Δ[char[∑[n+2]]]))`
-/

namespace A129184.P5508953057602294052
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)⌉

end

end A129184.P5508953057602294052

namespace A129184

/-- `ceil(tanh(Δ[char[∑[n+2]]]))` -/
def P5508953057602294052.Spec : Prop :=
  ∀ n, P5508953057602294052.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P10096797581334724378

`Δ[Δ[∑[fp[∑[n]]]+n]]`
-/

namespace A129184.P10096797581334724378
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f4 j) 0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129184.P10096797581334724378

namespace A129184

/-- `Δ[Δ[∑[fp[∑[n]]]+n]]` -/
def P10096797581334724378.Spec : Prop :=
  ∀ n, P10096797581334724378.a n = A129184 (n + 1)

end A129184

/-! ## A129184.P14979353637758970459

`col(C(2, row(n)-col(n)))`
-/

namespace A129184.P14979353637758970459
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat)

end

end A129184.P14979353637758970459

namespace A129184

/-- `col(C(2, row(n)-col(n)))` -/
def P14979353637758970459.Spec : Prop :=
  ∀ n, (P14979353637758970459.a n : ℤ) = A129184 (n + 1)

end A129184

/-!
# A129185: Shift operator, left.

The programs for A129185, there is no canonical definition to state claims against.
-/

/-! ## A129185.P5628738584981776639

`char[∑[n%15]-2]`
-/

namespace A129185.P5628738584981776639
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 15

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129185.P5628738584981776639

/-! ## A129185.P453596088832733968

`char[∑[and(15, n)]-2]`
-/

namespace A129185.P453596088832733968
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 15 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129185.P453596088832733968

/-! ## A129185.P12537045651564360586

`char[floor(∑[log(7)+n])]`
-/

namespace A129185.P12537045651564360586
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (7 : ℝ) + (n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129185.P12537045651564360586

/-! ## A129185.P16034154510091822109

`Δ[row(n+1)%21]`
-/

namespace A129185.P16034154510091822109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n + 1) % 21

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129185.P16034154510091822109

/-! ## A129185.P18132514634172780371

`C(16, col(n+2))%2`
-/

namespace A129185.P18132514634172780371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 16 (SequenceMachineLib.triCol (n + 2)) % 2

end

end A129185.P18132514634172780371

/-! ## A129185.P7825819933645498534

`floor(n/144)+T(n-1,k-1)` with `a(0)=0, a(1)=1`
-/

namespace A129185.P7825819933645498534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌊(n : ℚ) / 144⌋ + SequenceMachineLib.triUpLeft a n

end

end A129185.P7825819933645498534

/-! ## A129185.P8873914881582131195

`Δ[xor(16, row(n+1)-1)]`
-/

namespace A129185.P8873914881582131195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 16 ((SequenceMachineLib.triRow (n + 1) : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129185.P8873914881582131195

/-! ## A129185.P7658324383133411098

`val(row(n)-col(n)+14, 15)`
-/

namespace A129185.P7658324383133411098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 14).toNat 15

end

end A129185.P7658324383133411098

/-! ## A129185.P7561158827975853157

`Δ[round(sqrt(2*(n+2)))%15]`
-/

namespace A129185.P7561158827975853157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 2) : ℝ))) 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129185.P7561158827975853157

/-! ## A129185.P12793235148325165293

`gcd(17, n+1)*char[∑[n]-2]`
-/

namespace A129185.P12793235148325165293
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 17 (n + 1) * (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A129185.P12793235148325165293

/-!
# A129186: Right shift operator generating 1's in shifted spaces.

The programs for A129186, the canonical program `A129186.P263001865278607852` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129186 has offset 0).

The definition of A129186 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129186.P263001865278607852

`T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129186

/-- `T(n-1,k-1)` -/
def P263001865278607852.Spec : Prop :=
  ∀ n, (P263001865278607852.a n : ℤ) = A129186 n

theorem P263001865278607852.correct : P263001865278607852.Spec := by
  intro n
  simp only [A129186]

end A129186

/-! ## A129186.P14125656629702560578

`char[∑[or(n, -char[1])]]`
-/

namespace A129186.P14125656629702560578
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129186.P14125656629702560578

namespace A129186

/-- `char[∑[or(n, -char[1])]]` -/
def P14125656629702560578.Spec : Prop :=
  ∀ n, (P14125656629702560578.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P4655522519158365110

`char[∑[floor(atan(n)+n)]]`
-/

namespace A129186.P4655522519158365110
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n : ℝ) + (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129186.P4655522519158365110

namespace A129186

/-- `char[∑[floor(atan(n)+n)]]` -/
def P4655522519158365110.Spec : Prop :=
  ∀ n, (P4655522519158365110.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P6906528943472548777

`Δ[row(n+1)]^n`
-/

namespace A129186.P6906528943472548777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n

end

end A129186.P6906528943472548777

namespace A129186

/-- `Δ[row(n+1)]^n` -/
def P6906528943472548777.Spec : Prop :=
  ∀ n, P6906528943472548777.a n = A129186 n

end A129186

/-! ## A129186.P14277896366711339401

`C(col(1+n), row(n))`
-/

namespace A129186.P14277896366711339401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol (1 + n)) (SequenceMachineLib.triRow n)

end

end A129186.P14277896366711339401

namespace A129186

/-- `C(col(1+n), row(n))` -/
def P14277896366711339401.Spec : Prop :=
  ∀ n, (P14277896366711339401.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P560656997030386077

`char[abs(∑[1-n])-1]`
-/

namespace A129186.P560656997030386077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j| - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A129186.P560656997030386077

namespace A129186

/-- `char[abs(∑[1-n])-1]` -/
def P560656997030386077.Spec : Prop :=
  ∀ n, (P560656997030386077.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P16172603905924080896

`Δ[fp[∑[n-1]]]^n`
-/

namespace A129186.P16172603905924080896
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n

end

end A129186.P16172603905924080896

namespace A129186

/-- `Δ[fp[∑[n-1]]]^n` -/
def P16172603905924080896.Spec : Prop :=
  ∀ n, P16172603905924080896.a n = A129186 n

end A129186

/-! ## A129186.P14565431058106409821

`Δ[fp[record[abs(∑[1-n])]]]`
-/

namespace A129186.P14565431058106409821
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f4 j|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129186.P14565431058106409821

namespace A129186

/-- `Δ[fp[record[abs(∑[1-n])]]]` -/
def P14565431058106409821.Spec : Prop :=
  ∀ n, P14565431058106409821.a n = A129186 n

end A129186

/-! ## A129186.P8131038934520971679

`C(Δ[row(n+1)]*n, n)`
-/

namespace A129186.P8131038934520971679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (n : ℤ)).toNat n

end

end A129186.P8131038934520971679

namespace A129186

/-- `C(Δ[row(n+1)]*n, n)` -/
def P8131038934520971679.Spec : Prop :=
  ∀ n, (P8131038934520971679.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P75888832506726042

`char[a(n-1)+n]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A129186.P75888832506726042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 1) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A129186.P75888832506726042

namespace A129186

/-- `char[a(n-1)+n]` -/
def P75888832506726042.Spec : Prop :=
  ∀ n, (P75888832506726042.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P17052359532851956905

`xor(1, char[comp[∑[n-2]]+1])`
-/

namespace A129186.P17052359532851956905
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A129186.P17052359532851956905

namespace A129186

/-- `xor(1, char[comp[∑[n-2]]+1])` -/
def P17052359532851956905.Spec : Prop :=
  ∀ n, (P17052359532851956905.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P13341805688412576832

`T(T(n-1,k+1), col(n)+1-row(n))` with `a(0)=1`
-/

namespace A129186.P13341805688412576832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triCol n + 1 : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A129186.P13341805688412576832

namespace A129186

/-- `T(T(n-1,k+1), col(n)+1-row(n))` -/
def P13341805688412576832.Spec : Prop :=
  ∀ n, (P13341805688412576832.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P16454530168343759976

`T(col(n), T(n-1,k)+row(n)-2)` with `a(0)=1`
-/

namespace A129186.P16454530168343759976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n : ℤ) - 2)

end

end A129186.P16454530168343759976

namespace A129186

/-- `T(col(n), T(n-1,k)+row(n)-2)` -/
def P16454530168343759976.Spec : Prop :=
  ∀ n, (P16454530168343759976.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P12817704530613582362

`1-char[comp[C(n, 2)-3]+1]`
-/

namespace A129186.P12817704530613582362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A129186.P12817704530613582362

namespace A129186

/-- `1-char[comp[C(n, 2)-3]+1]` -/
def P12817704530613582362.Spec : Prop :=
  ∀ n, P12817704530613582362.a n = A129186 n

end A129186

/-! ## A129186.P3448900252395192961

`a(n-∑[char[∑[n]]])` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A129186.P3448900252395192961
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  a (n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129186.P3448900252395192961

namespace A129186

/-- `a(n-∑[char[∑[n]]])` -/
def P3448900252395192961.Spec : Prop :=
  ∀ n, (P3448900252395192961.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P5394502623739921578

`T(1, row(n)-(col(n)+1))` with `a(0)=1, a(1)=1`
-/

namespace A129186.P5394502623739921578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ))

end

end A129186.P5394502623739921578

namespace A129186

/-- `T(1, row(n)-(col(n)+1))` -/
def P5394502623739921578.Spec : Prop :=
  ∀ n, (P5394502623739921578.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P6501440458203162707

`T(col(n)-T(n-1,k), row(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A129186.P6501440458203162707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) ((SequenceMachineLib.triRow n : ℤ) - 2)

end

end A129186.P6501440458203162707

namespace A129186

/-- `T(col(n)-T(n-1,k), row(n)-2)` -/
def P6501440458203162707.Spec : Prop :=
  ∀ n, (P6501440458203162707.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P11485728541148772400

`Δ[a(n-a(n-2))+1]` with `a(0)=1, a(1)=2`
-/

namespace A129186.P11485728541148772400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - f1 (n - 2)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129186.P11485728541148772400

namespace A129186

/-- `Δ[a(n-a(n-2))+1]` -/
def P11485728541148772400.Spec : Prop :=
  ∀ n, P11485728541148772400.a n = A129186 n

end A129186

/-! ## A129186.P65021871574690059

`or(char[∑[n+2]-1], char[n^14])`
-/

namespace A129186.P65021871574690059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 14

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = (n : ℤ) then 1 else 0) (if ∃ j, f3 j = n then 1 else 0)

end

end A129186.P65021871574690059

namespace A129186

/-- `or(char[∑[n+2]-1], char[n^14])` -/
def P65021871574690059.Spec : Prop :=
  ∀ n, (P65021871574690059.a n : ℤ) = A129186 n

end A129186

/-! ## A129186.P379488859048734489

`T(T(n-1,k+1), 2-2*(row(n)-col(n)))` with `a(0)=1`
-/

namespace A129186.P379488859048734489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (2 - 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)))

end

end A129186.P379488859048734489

namespace A129186

/-- `T(T(n-1,k+1), 2-2*(row(n)-col(n)))` -/
def P379488859048734489.Spec : Prop :=
  ∀ n, (P379488859048734489.a n : ℤ) = A129186 n

end A129186

/-!
# A129188: n + n-th prime + n-th composite.

The programs for A129188, the canonical program `A129188.P9160643260024677217` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129188 has offset 1).

The definition of A129188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129188.P9160643260024677217

`n+1+A064799(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A129188

/-- `n+1+A064799(n+1)` -/
def P9160643260024677217.Spec : Prop :=
  ∀ n, P9160643260024677217.a n = A129188 (n + 1)

theorem P9160643260024677217.correct : P9160643260024677217.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel]

end A129188

/-! ## A129188.P13160750411879953924

`1+A064799(n+1)+n`
-/

namespace A129188.P13160750411879953924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A064799 (n + 1) + (n : ℤ)

end

end A129188.P13160750411879953924

namespace A129188

/-- `1+A064799(n+1)+n` -/
def P13160750411879953924.Spec : Prop :=
  ∀ n, P13160750411879953924.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13160750411879953924.correct : P13160750411879953924.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P13160750411879953924.a, A129188.P9160643260024677217.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A129188

/-! ## A129188.P16509438672199975405

`A129189(n+1)+2*(n+1)`
-/

namespace A129188.P16509438672199975405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129189 (n + 1) + (2 * (n + 1) : ℤ)

end

end A129188.P16509438672199975405

namespace A129188

/-- `A129189(n+1)+2*(n+1)` -/
def P16509438672199975405.Spec : Prop :=
  ∀ n, P16509438672199975405.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16509438672199975405.correct : P16509438672199975405.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P16509438672199975405.a, A129188.P9160643260024677217.a, A064799, A064799.P13450618005534133469.a, A129189, A129189.P3252235154664414244.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P4497636637944938592

`A014688(1+n)+Δ[A053767(n)]`
-/

namespace A129188.P4497636637944938592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (1 + n) + (f1 (n + 1) - f1 n)

end

end A129188.P4497636637944938592

namespace A129188

/-- `A014688(1+n)+Δ[A053767(n)]` -/
def P4497636637944938592.Spec : Prop :=
  ∀ n, P4497636637944938592.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P2372916724692865973

`A014688(n+1)+comp[A351078(n)]`
-/

namespace A129188.P2372916724692865973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351078 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A129188.P2372916724692865973

namespace A129188

/-- `A014688(n+1)+comp[A351078(n)]` -/
def P2372916724692865973.Spec : Prop :=
  ∀ n, P2372916724692865973.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P433601198687616935

`A014688(n+1)+A002808(n+1)`
-/

namespace A129188.P433601198687616935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) + A002808 (n + 1)

end

end A129188.P433601198687616935

namespace A129188

/-- `A014688(n+1)+A002808(n+1)` -/
def P433601198687616935.Spec : Prop :=
  ∀ n, P433601198687616935.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P14465224556481538251

`A078916(n+1)+A073169(n+1)`
-/

namespace A129188.P14465224556481538251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078916 (n + 1) + A073169 (n + 1)

end

end A129188.P14465224556481538251

namespace A129188

/-- `A078916(n+1)+A073169(n+1)` -/
def P14465224556481538251.Spec : Prop :=
  ∀ n, P14465224556481538251.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14465224556481538251.correct : P14465224556481538251.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P14465224556481538251.a, A129188.P9160643260024677217.a, A064799, A064799.P13450618005534133469.a, A073169, A073169.P14738260624206914448.a, A078916, A078916.P17748288243755169363.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P5081691143831192896

`A161537(n+1)+A000040(n+1)`
-/

namespace A129188.P5081691143831192896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1) + A000040 (n + 1)

end

end A129188.P5081691143831192896

namespace A129188

/-- `A161537(n+1)+A000040(n+1)` -/
def P5081691143831192896.Spec : Prop :=
  ∀ n, P5081691143831192896.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5081691143831192896.correct : P5081691143831192896.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P5081691143831192896.a, A129188.P9160643260024677217.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064799, A064799.P13450618005534133469.a, A161537, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P16046764126649924248

`A095116(n+1)+A079696(n+1)`
-/

namespace A129188.P16046764126649924248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095116 (n + 1) + A079696 (n + 1)

end

end A129188.P16046764126649924248

namespace A129188

/-- `A095116(n+1)+A079696(n+1)` -/
def P16046764126649924248.Spec : Prop :=
  ∀ n, P16046764126649924248.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16046764126649924248.correct : P16046764126649924248.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P16046764126649924248.a, A129188.P9160643260024677217.a, A064799, A064799.P13450618005534133469.a, A079696, A079696.P2621453534582977077.a, A095116, A095116.P2789422422958858773.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P695581972577311704

`A014688(n+1)+A018252(n+2)`
-/

namespace A129188.P695581972577311704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) + A018252 (n + 2)

end

end A129188.P695581972577311704

namespace A129188

/-- `A014688(n+1)+A018252(n+2)` -/
def P695581972577311704.Spec : Prop :=
  ∀ n, P695581972577311704.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P4401970195602874262

`A141468(n+3)+A014688(n+1)`
-/

namespace A129188.P4401970195602874262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3) + A014688 (n + 1)

end

end A129188.P4401970195602874262

namespace A129188

/-- `A141468(n+3)+A014688(n+1)` -/
def P4401970195602874262.Spec : Prop :=
  ∀ n, P4401970195602874262.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P2493340163895080353

`A002808(n+1)+A008864(n+1)+n`
-/

namespace A129188.P2493340163895080353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A008864 (n + 1) + (n : ℤ))

end

end A129188.P2493340163895080353

namespace A129188

/-- `A002808(n+1)+A008864(n+1)+n` -/
def P2493340163895080353.Spec : Prop :=
  ∀ n, P2493340163895080353.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2493340163895080353.correct : P2493340163895080353.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P2493340163895080353.a, A129188.P9160643260024677217.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A008864, A008864.P9177617808325052279.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P15601771436559892310

`A000040(n+1)+A079696(n+1)+n`
-/

namespace A129188.P15601771436559892310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A079696 (n + 1) + (n : ℤ))

end

end A129188.P15601771436559892310

namespace A129188

/-- `A000040(n+1)+A079696(n+1)+n` -/
def P15601771436559892310.Spec : Prop :=
  ∀ n, P15601771436559892310.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15601771436559892310.correct : P15601771436559892310.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P15601771436559892310.a, A129188.P9160643260024677217.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064799, A064799.P13450618005534133469.a, A079696, A079696.P2621453534582977077.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P3142873499037358946

`A008864(n+1)+A018252(n+2)+n`
-/

namespace A129188.P3142873499037358946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + A018252 (n + 2) + (n : ℤ)

end

end A129188.P3142873499037358946

namespace A129188

/-- `A008864(n+1)+A018252(n+2)+n` -/
def P3142873499037358946.Spec : Prop :=
  ∀ n, P3142873499037358946.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P1754188182330449167

`A002808(n+1)+A000040(n+1)+1+n`
-/

namespace A129188.P1754188182330449167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A000040 (n + 1) + 1 + (n : ℤ))

end

end A129188.P1754188182330449167

namespace A129188

/-- `A002808(n+1)+A000040(n+1)+1+n` -/
def P1754188182330449167.Spec : Prop :=
  ∀ n, P1754188182330449167.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1754188182330449167.correct : P1754188182330449167.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P1754188182330449167.a, A129188.P9160643260024677217.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P14491648603828725999

`n+1+A018252(n+2)+A000040(n+1)`
-/

namespace A129188.P14491648603828725999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A018252 (n + 2) + A000040 (n + 1))

end

end A129188.P14491648603828725999

namespace A129188

/-- `n+1+A018252(n+2)+A000040(n+1)` -/
def P14491648603828725999.Spec : Prop :=
  ∀ n, P14491648603828725999.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P11971594656713355782

`A006093(n+1)+2+A018252(n+2)+n`
-/

namespace A129188.P11971594656713355782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 2 + (A018252 (n + 2) + (n : ℤ))

end

end A129188.P11971594656713355782

namespace A129188

/-- `A006093(n+1)+2+A018252(n+2)+n` -/
def P11971594656713355782.Spec : Prop :=
  ∀ n, P11971594656713355782.a n = A129188 (n + 1)

end A129188

/-! ## A129188.P4558183280775274295

`A002808(n+1)+A040976(n+1)+3+n`
-/

namespace A129188.P4558183280775274295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A040976 (n + 1) + 3 + (n : ℤ))

end

end A129188.P4558183280775274295

namespace A129188

/-- `A002808(n+1)+A040976(n+1)+3+n` -/
def P4558183280775274295.Spec : Prop :=
  ∀ n, P4558183280775274295.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4558183280775274295.correct : P4558183280775274295.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P4558183280775274295.a, A129188.P9160643260024677217.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A040976, A040976.P11599754272797435513.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P8144786844803380486

`lt[2, A000005(n+1)]+A000040(n+1)+n+2`
-/

namespace A129188.P8144786844803380486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) + (A000040 (n + 1) + (n + 2 : ℤ))

end

end A129188.P8144786844803380486

namespace A129188

/-- `lt[2, A000005(n+1)]+A000040(n+1)+n+2` -/
def P8144786844803380486.Spec : Prop :=
  ∀ n, P8144786844803380486.a n = A129188 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8144786844803380486.correct : P8144786844803380486.Spec := by
  intro n
  simp only [A129188, Nat.add_sub_cancel, A129188.P8144786844803380486.f1, A129188.P8144786844803380486.f2, A129188.P8144786844803380486.a, A129188.P9160643260024677217.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064799, A064799.P13450618005534133469.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129188

/-! ## A129188.P17869026147017185157

`lt[A020639(n+1), n]+A000040(n+1)+n+2`
-/

namespace A129188.P17869026147017185157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) + A000040 (n + 1) + (n : ℤ) + 2

end

end A129188.P17869026147017185157

namespace A129188

/-- `lt[A020639(n+1), n]+A000040(n+1)+n+2` -/
def P17869026147017185157.Spec : Prop :=
  ∀ n, P17869026147017185157.a n = A129188 (n + 1)

end A129188

/-!
# A129189: n-th prime + n-th composite - n.

The programs for A129189, the canonical program `A129189.P3252235154664414244` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129189 has offset 1).

The definition of A129189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129189.P3252235154664414244

`A064799(n+1)-(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A129189

/-- `A064799(n+1)-(n+1)` -/
def P3252235154664414244.Spec : Prop :=
  ∀ n, P3252235154664414244.a n = A129189 (n + 1)

theorem P3252235154664414244.correct : P3252235154664414244.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel]

end A129189

/-! ## A129189.P672851929222392577

`A129188(1+n)-2*(n+1)`
-/

namespace A129189.P672851929222392577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129188 (1 + n) - (2 * (n + 1) : ℤ)

end

end A129189.P672851929222392577

namespace A129189

/-- `A129188(1+n)-2*(n+1)` -/
def P672851929222392577.Spec : Prop :=
  ∀ n, P672851929222392577.a n = A129189 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P672851929222392577.correct : P672851929222392577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129189] [A129189.P672851929222392577.a, A129189.P3252235154664414244.a] [A064799, A064799.P13450618005534133469.a, A129188, A129188.P9160643260024677217.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A129189

/-! ## A129189.P1790274362510926149

`A163248(1+n)+A075526(n)`
-/

namespace A129189.P1790274362510926149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163248 (1 + n) + A075526 n

end

end A129189.P1790274362510926149

namespace A129189

/-- `A163248(1+n)+A075526(n)` -/
def P1790274362510926149.Spec : Prop :=
  ∀ n, P1790274362510926149.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P13909859001543196068

`A014689(n+1)+Δ[A053767(n)]`
-/

namespace A129189.P13909859001543196068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) + (f1 (n + 1) - f1 n)

end

end A129189.P13909859001543196068

namespace A129189

/-- `A014689(n+1)+Δ[A053767(n)]` -/
def P13909859001543196068.Spec : Prop :=
  ∀ n, P13909859001543196068.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P3648934827177199558

`A073169(n+1)+Δ[A007504(n)]`
-/

namespace A129189.P3648934827177199558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073169 (n + 1) + (f1 (n + 1) - f1 n)

end

end A129189.P3648934827177199558

namespace A129189

/-- `A073169(n+1)+Δ[A007504(n)]` -/
def P3648934827177199558.Spec : Prop :=
  ∀ n, P3648934827177199558.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P9891416393498717749

`A014689(n+1)+A002808(n+1)`
-/

namespace A129189.P9891416393498717749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) + A002808 (n + 1)

end

end A129189.P9891416393498717749

namespace A129189

/-- `A014689(n+1)+A002808(n+1)` -/
def P9891416393498717749.Spec : Prop :=
  ∀ n, P9891416393498717749.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9891416393498717749.correct : P9891416393498717749.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P9891416393498717749.a, A129189.P3252235154664414244.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A014689, A014689.P6286543075765329050.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P17327226283506741111

`A073169(n+1)+A000040(n+1)`
-/

namespace A129189.P17327226283506741111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073169 (n + 1) + A000040 (n + 1)

end

end A129189.P17327226283506741111

namespace A129189

/-- `A073169(n+1)+A000040(n+1)` -/
def P17327226283506741111.Spec : Prop :=
  ∀ n, P17327226283506741111.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17327226283506741111.correct : P17327226283506741111.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P17327226283506741111.a, A129189.P3252235154664414244.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064799, A064799.P13450618005534133469.a, A073169, A073169.P14738260624206914448.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P16509070169887886436

`A072668(n+1)+A014692(n+1)`
-/

namespace A129189.P16509070169887886436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1) + A014692 (n + 1)

end

end A129189.P16509070169887886436

namespace A129189

/-- `A072668(n+1)+A014692(n+1)` -/
def P16509070169887886436.Spec : Prop :=
  ∀ n, P16509070169887886436.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16509070169887886436.correct : P16509070169887886436.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P16509070169887886436.a, A129189.P3252235154664414244.a, A014692, A014692.P2004927767556050134.a, A064799, A064799.P13450618005534133469.a, A072668, A072668.P5648318357023435289.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P4053220881240588156

`A079696(n+1)+A065890(n+1)`
-/

namespace A129189.P4053220881240588156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1) + A065890 (n + 1)

end

end A129189.P4053220881240588156

namespace A129189

/-- `A079696(n+1)+A065890(n+1)` -/
def P4053220881240588156.Spec : Prop :=
  ∀ n, P4053220881240588156.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4053220881240588156.correct : P4053220881240588156.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P4053220881240588156.a, A129189.P3252235154664414244.a, A064799, A064799.P13450618005534133469.a, A065890, A065890.P15936493256530540462.a, A079696, A079696.P2621453534582977077.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A014689, A014689.P6286543075765329050.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P4716244240626229141

`A163249(n+1)+A065310(n+1)`
-/

namespace A129189.P4716244240626229141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163249 (n + 1) + A065310 (n + 1)

end

end A129189.P4716244240626229141

namespace A129189

/-- `A163249(n+1)+A065310(n+1)` -/
def P4716244240626229141.Spec : Prop :=
  ∀ n, P4716244240626229141.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P7821643751042496825

`A014689(n+1)+A018252(n+2)`
-/

namespace A129189.P7821643751042496825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) + A018252 (n + 2)

end

end A129189.P7821643751042496825

namespace A129189

/-- `A014689(n+1)+A018252(n+2)` -/
def P7821643751042496825.Spec : Prop :=
  ∀ n, P7821643751042496825.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P221454543333545228

`A141468(n+3)+A014689(n+1)`
-/

namespace A129189.P221454543333545228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3) + A014689 (n + 1)

end

end A129189.P221454543333545228

namespace A129189

/-- `A141468(n+3)+A014689(n+1)` -/
def P221454543333545228.Spec : Prop :=
  ∀ n, P221454543333545228.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P13394555503102402866

`A002808(n+1)+A065890(n+1)+1`
-/

namespace A129189.P13394555503102402866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A065890 (n + 1) + 1)

end

end A129189.P13394555503102402866

namespace A129189

/-- `A002808(n+1)+A065890(n+1)+1` -/
def P13394555503102402866.Spec : Prop :=
  ∀ n, P13394555503102402866.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13394555503102402866.correct : P13394555503102402866.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P13394555503102402866.a, A129189.P3252235154664414244.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A064799, A064799.P13450618005534133469.a, A065890, A065890.P15936493256530540462.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P15096536681082645740

`A002808(n+1)+A014692(n+1)-1`
-/

namespace A129189.P15096536681082645740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A014692 (n + 1) - 1)

end

end A129189.P15096536681082645740

namespace A129189

/-- `A002808(n+1)+A014692(n+1)-1` -/
def P15096536681082645740.Spec : Prop :=
  ∀ n, P15096536681082645740.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15096536681082645740.correct : P15096536681082645740.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P15096536681082645740.a, A129189.P3252235154664414244.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A014692, A014692.P2004927767556050134.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P17301806940965660227

`A014689(n+1)+A079696(n+1)-1`
-/

namespace A129189.P17301806940965660227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) + (A079696 (n + 1) - 1)

end

end A129189.P17301806940965660227

namespace A129189

/-- `A014689(n+1)+A079696(n+1)-1` -/
def P17301806940965660227.Spec : Prop :=
  ∀ n, P17301806940965660227.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17301806940965660227.correct : P17301806940965660227.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P17301806940965660227.a, A129189.P3252235154664414244.a, A014689, A014689.P6286543075765329050.a, A064799, A064799.P13450618005534133469.a, A079696, A079696.P2621453534582977077.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P15393927721652626676

`A002808(n+1)+A006093(n+1)-n`
-/

namespace A129189.P15393927721652626676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + (A006093 (n + 1) - (n : ℤ))

end

end A129189.P15393927721652626676

namespace A129189

/-- `A002808(n+1)+A006093(n+1)-n` -/
def P15393927721652626676.Spec : Prop :=
  ∀ n, P15393927721652626676.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15393927721652626676.correct : P15393927721652626676.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P15393927721652626676.a, A129189.P3252235154664414244.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A006093, A006093.P2906174024863549003.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P17766280551205741320

`A000040(n+1)+A072668(n+1)-n`
-/

namespace A129189.P17766280551205741320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A072668 (n + 1) - (n : ℤ))

end

end A129189.P17766280551205741320

namespace A129189

/-- `A000040(n+1)+A072668(n+1)-n` -/
def P17766280551205741320.Spec : Prop :=
  ∀ n, P17766280551205741320.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17766280551205741320.correct : P17766280551205741320.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P17766280551205741320.a, A129189.P3252235154664414244.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064799, A064799.P13450618005534133469.a, A072668, A072668.P5648318357023435289.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P14963955338299636974

`A000040(n+1)+A002808(n+1)-(n+1)`
-/

namespace A129189.P14963955338299636974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A002808 (n + 1) - (n + 1 : ℤ))

end

end A129189.P14963955338299636974

namespace A129189

/-- `A000040(n+1)+A002808(n+1)-(n+1)` -/
def P14963955338299636974.Spec : Prop :=
  ∀ n, P14963955338299636974.a n = A129189 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14963955338299636974.correct : P14963955338299636974.Spec := by
  intro n
  simp only [A129189, Nat.add_sub_cancel, A129189.P14963955338299636974.a, A129189.P3252235154664414244.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A064799, A064799.P13450618005534133469.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129189

/-! ## A129189.P5017113743172509712

`A000040(n+1)+A018252(n+2)-(n+1)`
-/

namespace A129189.P5017113743172509712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A018252 (n + 2) - (n + 1 : ℤ))

end

end A129189.P5017113743172509712

namespace A129189

/-- `A000040(n+1)+A018252(n+2)-(n+1)` -/
def P5017113743172509712.Spec : Prop :=
  ∀ n, P5017113743172509712.a n = A129189 (n + 1)

end A129189

/-! ## A129189.P972626292035815946

`A018252(n+2)+A040976(n+1)+1-n`
-/

namespace A129189.P972626292035815946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2) + (A040976 (n + 1) + 1) - (n : ℤ)

end

end A129189.P972626292035815946

namespace A129189

/-- `A018252(n+2)+A040976(n+1)+1-n` -/
def P972626292035815946.Spec : Prop :=
  ∀ n, P972626292035815946.a n = A129189 (n + 1)

end A129189

/-!
# A129192: Least J such that J*p(n+1)#-K*p(n)#-1 and J*p(n+1)#-K*p(n)#+1 are twin primes for some K>0 and K<p(n+1) with p(n)=n-th prime and p(n)#=product of the first n primes = primorial(n).

The programs for A129192, there is no canonical definition to state claims against.
-/

/-! ## A129192.P16258011539352450631

`A165092(A033630(n²)+1)`
-/

namespace A129192.P16258011539352450631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165092 (A033630 (n ^ 2) + 1).toNat

end

end A129192.P16258011539352450631

/-! ## A129192.P10073415714060123615

`gcd(A000028(n+1), A109649(A109393(3*n)))`
-/

namespace A129192.P10073415714060123615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000028 (n + 1)) (A109649 (A109393 (3 * n)).toNat)

end

end A129192.P10073415714060123615

/-! ## A129192.P4936288316089231768

`A386068(A386084(n+1))%A188794(n+7)`
-/

namespace A129192.P4936288316089231768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A386068 (A386084 (n + 1)).toNat) (A188794 (n + 7))

end

end A129192.P4936288316089231768

/-! ## A129192.P11677117714628862090

`gcd(A067659(A284463(n)), A168111(3*n+4))`
-/

namespace A129192.P11677117714628862090
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A067659 (A284463 n).toNat) (A168111 (3 * n + 4))

end

end A129192.P11677117714628862090

/-! ## A129192.P5547872429188628073

`A070939(and(A128902(n+3), A336466(n+1)))`
-/

namespace A129192.P5547872429188628073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Int.land (A128902 (n + 3)) (A336466 (n + 1))).toNat

end

end A129192.P5547872429188628073

/-!
# A129194: a(n) = (n/2)^2*(3 - (-1)^n).

The programs for A129194, the canonical program `A129194.P14466208917237569440` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129194 has offset 0).

The definition of A129194 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n/2)²*(3-(-1)^n)` (program `A129194.P5942616168204646020`, by `A129194.P5942616168204646020.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129194.P16204510156970846432

`lcm(2, n²)/2`
-/

namespace A129194.P16204510156970846432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n ^ 2) : ℚ) / 2

end

end A129194.P16204510156970846432

namespace A129194

/-- `lcm(2, n²)/2` -/
def P16204510156970846432.Spec : Prop :=
  ∀ n, P16204510156970846432.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P5141058284685393084

`n²*(1+n%2)/2`
-/

namespace A129194.P5141058284685393084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 * (1 + n % 2) : ℕ) : ℚ) / 2

end

end A129194.P5141058284685393084

namespace A129194

/-- `n²*(1+n%2)/2` -/
def P5141058284685393084.Spec : Prop :=
  ∀ n, P5141058284685393084.a n = (A129194 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P5141058284685393084.correct : P5141058284685393084.Spec := by
  sequence_tactic Tactics.keepers_merged [A129194] [A129194.P5141058284685393084.a, A129194.P14466208917237569440.a] []

end A129194

/-! ## A129194.P5942616168204646020

`(n/2)²*(3-(-1)^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129194.P5942616168204646020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2) ^ 2 * (3 - (-1) ^ n : ℚ)

end

end A129194.P5942616168204646020

namespace A129194

/-- `(n/2)²*(3-(-1)^n)` -/
def P5942616168204646020.Spec : Prop :=
  ∀ n, P5942616168204646020.a n = (A129194 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5942616168204646020.correct : P5942616168204646020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [A129194, Nat.add_sub_cancel, A129194.P5942616168204646020.a, A129194.P14466208917237569440.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 6 =>
      have h2 := ih (m + 4) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h6 := ih m (by omega)
      simp only [A129194, Nat.add_sub_cancel, A129194.P5942616168204646020.a, A129194.P14466208917237569440.a, SequenceMachineLib.memo_apply] at h2 h4 h6 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega, show m + 4 < m + 6 by omega, show m + 2 < m + 6 by omega, show m < m + 6 by omega, ↓reduceIte]
      push_cast at h2 h4 h6 ⊢
      rw [← h2, ← h4, ← h6]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A129194

/-! ## A129194.P12759414189985797414

`ogf((x+2x^2+6x^3+2x^4+x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A129194.P12759414189985797414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 6, 2, 1] [1, 0, -3, 0, 3, 0, -1] n

end

end A129194.P12759414189985797414

namespace A129194

/-- `ogf((x+2x^2+6x^3+2x^4+x^5)/(1-3x^2+3x^4-x^6))` -/
def P12759414189985797414.Spec : Prop :=
  ∀ n, P12759414189985797414.a n = A129194 n

/-- Found by the tactic `generating_function`. -/
theorem P12759414189985797414.correct : P12759414189985797414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129194, Nat.add_sub_cancel, A129194.P12759414189985797414.a, A129194.P14466208917237569440.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A129194

/-! ## A129194.P14466208917237569440

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=9, a(4)=8, a(5)=25`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129194

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P14466208917237569440.Spec : Prop :=
  ∀ n, P14466208917237569440.a n = A129194 n

theorem P14466208917237569440.correct : P14466208917237569440.Spec := by
  intro n
  simp only [A129194]

end A129194

/-! ## A129194.P17838502966929691391

`A000290(n)/A040001(n)`
-/

namespace A129194.P17838502966929691391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 n : ℚ) / (A040001 n : ℚ)

end

end A129194.P17838502966929691391

namespace A129194

/-- `A000290(n)/A040001(n)` -/
def P17838502966929691391.Spec : Prop :=
  ∀ n, P17838502966929691391.a n = (A129194 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17838502966929691391.correct : P17838502966929691391.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129194] [A129194.P17838502966929691391.a, A129194.P14466208917237569440.a] [A000290, A000290.P12206242496348924484.a, A040001, A040001.P3736219326973752799.a]

end A129194

/-! ## A129194.P3061706291602054232

`n²/gcd(2, n)`
-/

namespace A129194.P3061706291602054232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A129194.P3061706291602054232

namespace A129194

/-- `n²/gcd(2, n)` -/
def P3061706291602054232.Spec : Prop :=
  ∀ n, P3061706291602054232.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P18071787675924070070

`gcd(C(n², 2), n²)`
-/

namespace A129194.P18071787675924070070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.choose (n ^ 2) 2) (n ^ 2)

end

end A129194.P18071787675924070070

namespace A129194

/-- `gcd(C(n², 2), n²)` -/
def P18071787675924070070.Spec : Prop :=
  ∀ n, (P18071787675924070070.a n : ℤ) = A129194 n

end A129194

/-! ## A129194.P7072475020770486626

`sqrt(lcm(4, n^4))/2`
-/

namespace A129194.P7072475020770486626
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.lcm 4 (n ^ 4) : ℝ) / 2

end

end A129194.P7072475020770486626

namespace A129194

/-- `sqrt(lcm(4, n^4))/2` -/
def P7072475020770486626.Spec : Prop :=
  ∀ n, P7072475020770486626.a n = (A129194 n : ℝ)

end A129194

/-! ## A129194.P960462494927211821

`n²/(2-n%2)`
-/

namespace A129194.P960462494927211821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ)

end

end A129194.P960462494927211821

namespace A129194

/-- `n²/(2-n%2)` -/
def P960462494927211821.Spec : Prop :=
  ∀ n, P960462494927211821.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P11257177066237126821

`n²/(2-and(1, n))`
-/

namespace A129194.P11257177066237126821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)

end

end A129194.P11257177066237126821

namespace A129194

/-- `n²/(2-and(1, n))` -/
def P11257177066237126821.Spec : Prop :=
  ∀ n, P11257177066237126821.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P15378726485280167790

`abs(n²/or(n, -2))`
-/

namespace A129194.P15378726485280167790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ)|

end

end A129194.P15378726485280167790

namespace A129194

/-- `abs(n²/or(n, -2))` -/
def P15378726485280167790.Spec : Prop :=
  ∀ n, P15378726485280167790.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P347157397267253812

`-(n²/or(n, -2))`
-/

namespace A129194.P347157397267253812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n ^ 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))

end

end A129194.P347157397267253812

namespace A129194

/-- `-(n²/or(n, -2))` -/
def P347157397267253812.Spec : Prop :=
  ∀ n, P347157397267253812.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P12421461276658883369

`n*gcd(n^3, ∑[n])`
-/

namespace A129194.P12421461276658883369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd (n ^ 3) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129194.P12421461276658883369

namespace A129194

/-- `n*gcd(n^3, ∑[n])` -/
def P12421461276658883369.Spec : Prop :=
  ∀ n, (P12421461276658883369.a n : ℤ) = A129194 n

end A129194

/-! ## A129194.P16236014341336187422

`gcd(n*∑[n], n²²)`
-/

namespace A129194.P16236014341336187422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n * (∑ j ∈ Finset.range (n + 1), f1 j)) ((n ^ 2) ^ 2)

end

end A129194.P16236014341336187422

namespace A129194

/-- `gcd(n*∑[n], n²²)` -/
def P16236014341336187422.Spec : Prop :=
  ∀ n, (P16236014341336187422.a n : ℤ) = A129194 n

end A129194

/-! ## A129194.P2962455227898621945

`Δ[C(n, 2)*floor(n/2)]`
-/

namespace A129194.P2962455227898621945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129194.P2962455227898621945

namespace A129194

/-- `Δ[C(n, 2)*floor(n/2)]` -/
def P2962455227898621945.Spec : Prop :=
  ∀ n, P2962455227898621945.a n = A129194 n

end A129194

/-! ## A129194.P9755195104885227066

`n²/(and(1, n+1)+1)`
-/

namespace A129194.P9755195104885227066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (Nat.land 1 (n + 1) + 1 : ℚ)

end

end A129194.P9755195104885227066

namespace A129194

/-- `n²/(and(1, n+1)+1)` -/
def P9755195104885227066.Spec : Prop :=
  ∀ n, P9755195104885227066.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P14469512862063443702

`n²/val(2*or(2, n), 2)`
-/

namespace A129194.P14469512862063443702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (SequenceMachineLib.valuation (2 * Nat.lor 2 n) 2 : ℚ)

end

end A129194.P14469512862063443702

namespace A129194

/-- `n²/val(2*or(2, n), 2)` -/
def P14469512862063443702.Spec : Prop :=
  ∀ n, P14469512862063443702.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P3447633124675838415

`n²/(or(1, n)-(n-1))`
-/

namespace A129194.P3447633124675838415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1) : ℚ)

end

end A129194.P3447633124675838415

namespace A129194

/-- `n²/(or(1, n)-(n-1))` -/
def P3447633124675838415.Spec : Prop :=
  ∀ n, P3447633124675838415.a n = (A129194 n : ℚ)

end A129194

/-! ## A129194.P2942246025596482704

`lcm(n, and(n-1, -2))+n`
-/

namespace A129194.P2942246025596482704
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (Int.land ((n : ℤ) - 1) (-2)) + n

end

end A129194.P2942246025596482704

namespace A129194

/-- `lcm(n, and(n-1, -2))+n` -/
def P2942246025596482704.Spec : Prop :=
  ∀ n, (P2942246025596482704.a n : ℤ) = A129194 n

end A129194

/-!
# A129195: a(n) = denominator(n!/4^n).

The programs for A129195, the canonical program `A129195.P4035285138527206210` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129195 has offset 0).

The definition of A129195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129195.P4035285138527206210

`2^A092391(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129195

/-- `2^A092391(n)` -/
def P4035285138527206210.Spec : Prop :=
  ∀ n, P4035285138527206210.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P8362031609058418732

`∏[4/gcd(n, 2^(n+2))]`
-/

namespace A129195.P8362031609058418732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (Nat.gcd n (2 ^ (n + 2)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A129195.P8362031609058418732

namespace A129195

/-- `∏[4/gcd(n, 2^(n+2))]` -/
def P8362031609058418732.Spec : Prop :=
  ∀ n, P8362031609058418732.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P16540828392977246330

`4*a(n-1)/and(n, -n)` with `a(0)=1`
-/

namespace A129195.P16540828392977246330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * (a (n - 1) / (Int.land (n : ℤ) (-(n : ℤ)) : ℚ))

end

end A129195.P16540828392977246330

namespace A129195

/-- `4*a(n-1)/and(n, -n)` -/
def P16540828392977246330.Spec : Prop :=
  ∀ n, P16540828392977246330.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P422531048400039185

`2^(∑[∑{e}[xor(n, -n), 2-#]]+n)`
-/

namespace A129195.P422531048400039185
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, (2 - (Nat.factorization (f2 n).natAbs p : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) : ℤ)

end

end A129195.P422531048400039185

namespace A129195

/-- `2^(∑[∑{e}[xor(n, -n), 2-#]]+n)` -/
def P422531048400039185.Spec : Prop :=
  ∀ n, P422531048400039185.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P5462862979893558481

`2^(∑[1-∑{e}[or(n, -n), #]]-1+n)`
-/

namespace A129195.P5462862979893558481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j - 1 + (n : ℤ) : ℤ)

end

end A129195.P5462862979893558481

namespace A129195

/-- `2^(∑[1-∑{e}[or(n, -n), #]]-1+n)` -/
def P5462862979893558481.Spec : Prop :=
  ∀ n, P5462862979893558481.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P13619610582537631292

`2^(∑[1-∑{e}[or(n, -n), #]]-(1-n))`
-/

namespace A129195.P13619610582537631292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j - (1 - (n : ℤ)) : ℤ)

end

end A129195.P13619610582537631292

namespace A129195

/-- `2^(∑[1-∑{e}[or(n, -n), #]]-(1-n))` -/
def P13619610582537631292.Spec : Prop :=
  ∀ n, P13619610582537631292.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P13165740889656119840

`2^(n+A000120(n))`
-/

namespace A129195.P13165740889656119840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) + A000120 n : ℤ)

end

end A129195.P13165740889656119840

namespace A129195

/-- `2^(n+A000120(n))` -/
def P13165740889656119840.Spec : Prop :=
  ∀ n, P13165740889656119840.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P2276756188069228470

`2^n*A001316(n)`
-/

namespace A129195.P2276756188069228470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001316 n

end

end A129195.P2276756188069228470

namespace A129195

/-- `2^n*A001316(n)` -/
def P2276756188069228470.Spec : Prop :=
  ∀ n, P2276756188069228470.a n = A129195 n

end A129195

/-! ## A129195.P10320084088316722812

`2^(A230300(n+1)-1)`
-/

namespace A129195.P10320084088316722812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A230300 (n + 1) - 1 : ℤ)

end

end A129195.P10320084088316722812

namespace A129195

/-- `2^(A230300(n+1)-1)` -/
def P10320084088316722812.Spec : Prop :=
  ∀ n, P10320084088316722812.a n = (A129195 n : ℚ)

end A129195

/-! ## A129195.P4599047882950881142

`A000079(A092391(n))`
-/

namespace A129195.P4599047882950881142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A092391 n).toNat

end

end A129195.P4599047882950881142

namespace A129195

/-- `A000079(A092391(n))` -/
def P4599047882950881142.Spec : Prop :=
  ∀ n, P4599047882950881142.a n = A129195 n

end A129195

/-! ## A129195.P15049312256197021399

`A131577(A092391(n)+1)`
-/

namespace A129195.P15049312256197021399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A092391 n + 1).toNat

end

end A129195.P15049312256197021399

namespace A129195

/-- `A131577(A092391(n)+1)` -/
def P15049312256197021399.Spec : Prop :=
  ∀ n, P15049312256197021399.a n = A129195 n

end A129195

/-! ## A129195.P17236176624530779127

`A011782(A230300(n+1))`
-/

namespace A129195.P17236176624530779127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A230300 (n + 1)).toNat

end

end A129195.P17236176624530779127

namespace A129195

/-- `A011782(A230300(n+1))` -/
def P17236176624530779127.Spec : Prop :=
  ∀ n, P17236176624530779127.a n = A129195 n

end A129195

/-! ## A129195.P13541181896812296108

`A056450(n)*A060632(n)`
-/

namespace A129195.P13541181896812296108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056450 n * A060632 n

end

end A129195.P13541181896812296108

namespace A129195

/-- `A056450(n)*A060632(n)` -/
def P13541181896812296108.Spec : Prop :=
  ∀ n, P13541181896812296108.a n = A129195 n

end A129195

/-! ## A129195.P13714304301442962832

`A060818(n)*A102376(n)`
-/

namespace A129195.P13714304301442962832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060818 n * A102376 n

end

end A129195.P13714304301442962832

namespace A129195

/-- `A060818(n)*A102376(n)` -/
def P13714304301442962832.Spec : Prop :=
  ∀ n, P13714304301442962832.a n = A129195 n

end A129195

/-! ## A129195.P13850190426515485194

`A011782(n)*A167275(n)`
-/

namespace A129195.P13850190426515485194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A167275 n

end

end A129195.P13850190426515485194

namespace A129195

/-- `A011782(n)*A167275(n)` -/
def P13850190426515485194.Spec : Prop :=
  ∀ n, P13850190426515485194.a n = A129195 n

end A129195

/-! ## A129195.P6032180276180022701

`A048896(n)*A130188(n)`
-/

namespace A129195.P6032180276180022701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 n * A130188 n

end

end A129195.P6032180276180022701

namespace A129195

/-- `A048896(n)*A130188(n)` -/
def P6032180276180022701.Spec : Prop :=
  ∀ n, P6032180276180022701.a n = A129195 n

end A129195

/-! ## A129195.P17202094624228678304

`A001316(n)²*A060818(n)`
-/

namespace A129195.P17202094624228678304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n ^ 2 * A060818 n

end

end A129195.P17202094624228678304

namespace A129195

/-- `A001316(n)²*A060818(n)` -/
def P17202094624228678304.Spec : Prop :=
  ∀ n, P17202094624228678304.a n = A129195 n

end A129195

/-! ## A129195.P1637096027887214958

`A166444(A000120(n)+n+2)`
-/

namespace A129195.P1637096027887214958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (A000120 n + (n + 2 : ℤ)).toNat

end

end A129195.P1637096027887214958

namespace A129195

/-- `A166444(A000120(n)+n+2)` -/
def P1637096027887214958.Spec : Prop :=
  ∀ n, P1637096027887214958.a n = A129195 n

end A129195

/-! ## A129195.P2242542964523205876

`A001316(n)*A011782(n+1)`
-/

namespace A129195.P2242542964523205876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n * A011782 (n + 1)

end

end A129195.P2242542964523205876

namespace A129195

/-- `A001316(n)*A011782(n+1)` -/
def P2242542964523205876.Spec : Prop :=
  ∀ n, P2242542964523205876.a n = A129195 n

end A129195

/-! ## A129195.P15681396099006260443

`A054243(n)*A189007(n+1)`
-/

namespace A129195.P15681396099006260443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054243 n * A189007 (n + 1)

end

end A129195.P15681396099006260443

namespace A129195

/-- `A054243(n)*A189007(n+1)` -/
def P15681396099006260443.Spec : Prop :=
  ∀ n, P15681396099006260443.a n = A129195 n

end A129195

/-!
# A129196: a(n) = denominator(3*(3+(-1)^n)/(n+1)^3).

The programs for A129196, the canonical program `A129196.P8034916602911307826` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129196 has offset 0).

The definition of A129196 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129196.P8034916602911307826

`(n+1)^3/(gcd(n+1, 2)*gcd(n+1, 3))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129196

/-- `(n+1)^3/(gcd(n+1, 2)*gcd(n+1, 3))` -/
def P8034916602911307826.Spec : Prop :=
  ∀ n, P8034916602911307826.a n = (A129196 n : ℚ)

end A129196

/-! ## A129196.P16140998272919986085

`(n+1)*A129202(n)`
-/

namespace A129196.P16140998272919986085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A129202 n

end

end A129196.P16140998272919986085

namespace A129196

/-- `(n+1)*A129202(n)` -/
def P16140998272919986085.Spec : Prop :=
  ∀ n, P16140998272919986085.a n = A129196 n

end A129196

/-! ## A129196.P11694156040482977248

`(n+1)²*A060789(n+1)`
-/

namespace A129196.P11694156040482977248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A060789 (n + 1)

end

end A129196.P11694156040482977248

namespace A129196

/-- `(n+1)²*A060789(n+1)` -/
def P11694156040482977248.Spec : Prop :=
  ∀ n, P11694156040482977248.a n = A129196 n

end A129196

/-! ## A129196.P16170507978918416373

`lcm(6, Δ[∑[n]²])/6`
-/

namespace A129196.P16170507978918416373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 6 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 6

end

end A129196.P16170507978918416373

namespace A129196

/-- `lcm(6, Δ[∑[n]²])/6` -/
def P16170507978918416373.Spec : Prop :=
  ∀ n, P16170507978918416373.a n = (A129196 n : ℚ)

end A129196

/-! ## A129196.P10364245814809672974

`(n+1)^3/gcd(6, n+1)`
-/

namespace A129196.P10364245814809672974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℚ) / (Nat.gcd 6 (n + 1) : ℚ)

end

end A129196.P10364245814809672974

namespace A129196

/-- `(n+1)^3/gcd(6, n+1)` -/
def P10364245814809672974.Spec : Prop :=
  ∀ n, P10364245814809672974.a n = (A129196 n : ℚ)

end A129196

/-! ## A129196.P10369958687007803030

`gcd((n+1)^3, C((n+1)^3, 6))`
-/

namespace A129196.P10369958687007803030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd ((n + 1) ^ 3) (Nat.choose ((n + 1) ^ 3) 6)

end

end A129196.P10369958687007803030

namespace A129196

/-- `gcd((n+1)^3, C((n+1)^3, 6))` -/
def P10369958687007803030.Spec : Prop :=
  ∀ n, (P10369958687007803030.a n : ℤ) = A129196 n

end A129196

/-! ## A129196.P6746579273723823099

`(n+1)²*gcd((n+1)², ∑[n²])`
-/

namespace A129196.P6746579273723823099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 * Nat.gcd ((n + 1) ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129196.P6746579273723823099

namespace A129196

/-- `(n+1)²*gcd((n+1)², ∑[n²])` -/
def P6746579273723823099.Spec : Prop :=
  ∀ n, (P6746579273723823099.a n : ℤ) = A129196 n

end A129196

/-! ## A129196.P7142763932081372769

`(n+1)²²/A385555(n+1)`
-/

namespace A129196.P7142763932081372769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℚ) / (A385555 (n + 1) : ℚ)

end

end A129196.P7142763932081372769

namespace A129196

/-- `(n+1)²²/A385555(n+1)` -/
def P7142763932081372769.Spec : Prop :=
  ∀ n, P7142763932081372769.a n = (A129196 n : ℚ)

end A129196

/-! ## A129196.P15306877910509414348

`(n+1)²*A051176(A026741(n+1))`
-/

namespace A129196.P15306877910509414348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A051176 (A026741 (n + 1)).toNat

end

end A129196.P15306877910509414348

namespace A129196

/-- `(n+1)²*A051176(A026741(n+1))` -/
def P15306877910509414348.Spec : Prop :=
  ∀ n, P15306877910509414348.a n = A129196 n

end A129196

/-! ## A129196.P9271609352957476876

`(n+1)^3/A089128(n+1)`
-/

namespace A129196.P9271609352957476876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℚ) / (A089128 (n + 1) : ℚ)

end

end A129196.P9271609352957476876

namespace A129196

/-- `(n+1)^3/A089128(n+1)` -/
def P9271609352957476876.Spec : Prop :=
  ∀ n, P9271609352957476876.a n = (A129196 n : ℚ)

end A129196

/-! ## A129196.P13671963126995022870

`A051176(n+1)*A129194(n+1)`
-/

namespace A129196.P13671963126995022870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (n + 1) * A129194 (n + 1)

end

end A129196.P13671963126995022870

namespace A129196

/-- `A051176(n+1)*A129194(n+1)` -/
def P13671963126995022870.Spec : Prop :=
  ∀ n, P13671963126995022870.a n = A129196 n

end A129196

/-! ## A129196.P1528840889703153008

`A026741(n+1)*A046162(n+2)`
-/

namespace A129196.P1528840889703153008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1) * A046162 (n + 2)

end

end A129196.P1528840889703153008

namespace A129196

/-- `A026741(n+1)*A046162(n+2)` -/
def P1528840889703153008.Spec : Prop :=
  ∀ n, P1528840889703153008.a n = A129196 n

end A129196

/-! ## A129196.P12372786415813632800

`A051176(n+1)*A186646(n+1)*A283971(n+1)`
-/

namespace A129196.P12372786415813632800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (n + 1) * A186646 (n + 1) * A283971 (n + 1)

end

end A129196.P12372786415813632800

namespace A129196

/-- `A051176(n+1)*A186646(n+1)*A283971(n+1)` -/
def P12372786415813632800.Spec : Prop :=
  ∀ n, P12372786415813632800.a n = A129196 n

end A129196

/-! ## A129196.P16564302538642971528

`(n+1)²*A051724(A022998(n+1))`
-/

namespace A129196.P16564302538642971528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A051724 (A022998 (n + 1)).toNat

end

end A129196.P16564302538642971528

namespace A129196

/-- `(n+1)²*A051724(A022998(n+1))` -/
def P16564302538642971528.Spec : Prop :=
  ∀ n, P16564302538642971528.a n = A129196 n

end A129196

/-! ## A129196.P7886553897658864663

`(n+1)²*A060819(A145064(2*n))`
-/

namespace A129196.P7886553897658864663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A060819 (A145064 (2 * n)).toNat

end

end A129196.P7886553897658864663

namespace A129196

/-- `(n+1)²*A060819(A145064(2*n))` -/
def P7886553897658864663.Spec : Prop :=
  ∀ n, P7886553897658864663.a n = A129196 n

end A129196

/-! ## A129196.P7366364936574876214

`A026741(n+1)²*A237109(2*(n+1))`
-/

namespace A129196.P7366364936574876214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1) ^ 2 * A237109 (2 * (n + 1))

end

end A129196.P7366364936574876214

namespace A129196

/-- `A026741(n+1)²*A237109(2*(n+1))` -/
def P7366364936574876214.Spec : Prop :=
  ∀ n, P7366364936574876214.a n = A129196 n

end A129196

/-! ## A129196.P862243678476028187

`A060819(2*(n+1))²*A146307(2*(n+1))`
-/

namespace A129196.P862243678476028187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (2 * (n + 1)) ^ 2 * A146307 (2 * (n + 1))

end

end A129196.P862243678476028187

namespace A129196

/-- `A060819(2*(n+1))²*A146307(2*(n+1))` -/
def P862243678476028187.Spec : Prop :=
  ∀ n, P862243678476028187.a n = A129196 n

end A129196

/-! ## A129196.P13396549667198414141

`gcd(A000330(n+1), A079097(2*n+1))*A079097(2*n+1)`
-/

namespace A129196.P13396549667198414141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000330 (n + 1)) (A079097 (2 * n + 1)) : ℤ) * A079097 (2 * n + 1)

end

end A129196.P13396549667198414141

namespace A129196

/-- `gcd(A000330(n+1), A079097(2*n+1))*A079097(2*n+1)` -/
def P13396549667198414141.Spec : Prop :=
  ∀ n, P13396549667198414141.a n = A129196 n

end A129196

/-! ## A129196.P17676324520489595935

`gcd(A066023(n+1), A331353(n+1))`
-/

namespace A129196.P17676324520489595935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A066023 (n + 1)) (A331353 (n + 1))

end

end A129196.P17676324520489595935

namespace A129196

/-- `gcd(A066023(n+1), A331353(n+1))` -/
def P17676324520489595935.Spec : Prop :=
  ∀ n, (P17676324520489595935.a n : ℤ) = A129196 n

end A129196

/-! ## A129196.P7681991296917292475

`A129202(n)-A181983(A129202(n))*A181983(n)`
-/

namespace A129196.P7681991296917292475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129202 n - A181983 (A129202 n).toNat * A181983 n

end

end A129196.P7681991296917292475

namespace A129196

/-- `A129202(n)-A181983(A129202(n))*A181983(n)` -/
def P7681991296917292475.Spec : Prop :=
  ∀ n, P7681991296917292475.a n = A129196 n

end A129196

/-!
# A129197: a(n) = numerator( 3*(3+(-1)^n)/(n+1)^3 ).

The programs for A129197, the canonical program `A129197.P12782640569636084377` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129197 has offset 0).

The definition of A129197 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129197.P12782640569636084377

`ogf((12+3x+4x^2+3x^3+12x^4+x^5)/(1-x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129197

/-- `ogf((12+3x+4x^2+3x^3+12x^4+x^5)/(1-x^6))` -/
def P12782640569636084377.Spec : Prop :=
  ∀ n, P12782640569636084377.a n = A129197 n

theorem P12782640569636084377.correct : P12782640569636084377.Spec := by
  intro n
  simp only [A129197]

end A129197

/-!
# A129198: Slater-Velez permutation sequence of the 2nd kind.

The programs for A129198, there is no canonical definition to state claims against.
-/

/-! ## A129198.P7243101229951758838

`A345941(C(A072946(n), A302776(2*(n+1))))`
-/

namespace A129198.P7243101229951758838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345941 (Nat.choose (A072946 n).toNat (A302776 (2 * (n + 1))).toNat)

end

end A129198.P7243101229951758838

/-!
# A129199: Absolute differences of A129198.

The programs for A129199, there is no canonical definition to state claims against.
-/

/-! ## A129199.P16071234042844918299

`abs(Δ[A129198(n+1)])`
-/

namespace A129199.P16071234042844918299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A129199.P16071234042844918299

/-! ## A129199.P12718232437259080292

`gcd(Δ[A129198(n+1)], A000038(n))`
-/

namespace A129199.P12718232437259080292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129198 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A000038 n)

end

end A129199.P12718232437259080292

/-! ## A129199.P3340190385721818806

`lcm(Δ[A129198(n+1)], A020985(n))`
-/

namespace A129199.P3340190385721818806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129198 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A020985 n)

end

end A129199.P3340190385721818806

/-! ## A129199.P12290203988421995482

`abs(A129198(n+1)-A129198(n+2))`
-/

namespace A129199.P12290203988421995482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A129198 (n + 1) - A129198 (n + 2)|

end

end A129199.P12290203988421995482

