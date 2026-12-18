import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C025
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A396801: Main diagonal of table A396800.

The programs for A396801, there is no canonical definition to state claims against.
-/

/-! ## A396801.P8094954514702614095

`A396800(C(n+1+n+1-1, 2)+n+1)`
-/

namespace A396801.P8094954514702614095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 (Nat.choose ((n + 1 + (n + 1) : ℤ) - 1).toNat 2 + (n + 1))

end

end A396801.P8094954514702614095

/-! ## A396801.P17193297624696418516

`A396800((n+1)²+n²)`
-/

namespace A396801.P17193297624696418516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 ((n + 1) ^ 2 + n ^ 2)

end

end A396801.P17193297624696418516

/-!
# A396802: Antidiagonal sums of table A396800.

The programs for A396802, there is no canonical definition to state claims against.
-/

/-! ## A396802.P15357033061611166150

`A390677(A191803(n)+n)`
-/

namespace A396802.P15357033061611166150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390677 (A191803 n + (n : ℤ)).toNat

end

end A396802.P15357033061611166150

/-!
# A396803: E.g.f. satisfies A(x) = x*exp( A^3(x) ).

The programs for A396803, there is no canonical definition to state claims against.
-/

/-! ## A396803.P7390443308074121538

`A396800(eq[0, T(n-1,k-1)+T(n-2,k)])` with `a(0)=7, a(1)=1, a(2)=-1, a(3)=-1, a(4)=0`
-/

namespace A396803.P7390443308074121538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7, 1, -1, -1, 0] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp2 f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A396803.P7390443308074121538

/-!
# A396804: E.g.f. satisfies A(x) = x*exp( A^4(x) ).

The programs for A396804, there is no canonical definition to state claims against.
-/

/-! ## A396804.P8374845660796105095

`A396800(A055998(n+2))`
-/

namespace A396804.P8374845660796105095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 (A055998 (n + 2)).toNat

end

end A396804.P8374845660796105095

/-!
# A396805: E.g.f. satisfies A(x) = x*exp( A^5(x) ).

The programs for A396805, there is no canonical definition to state claims against.
-/

/-! ## A396805.P16958586455990676657

`A396800(Δ[A264443(n)])`
-/

namespace A396805.P16958586455990676657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 (f1 (n + 1) - f1 n).toNat

end

end A396805.P16958586455990676657

/-!
# A396806: E.g.f. satisfies A(x) = x*exp( A^6(x) ).

The programs for A396806, there is no canonical definition to state claims against.
-/

/-! ## A396806.P15487382477147486754

`A396800(A052905(n+3))`
-/

namespace A396806.P15487382477147486754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396800 (A052905 (n + 3)).toNat

end

end A396806.P15487382477147486754

/-!
# A396807: G.f. satisfies A(x) = x + A^5(x)*A^6(x).

The programs for A396807, there is no canonical definition to state claims against.
-/

/-! ## A396807.P3627642246672044240

`A268335(A000260(n)*A335788(n))`
-/

namespace A396807.P3627642246672044240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (A000260 n * A335788 n).toNat

end

end A396807.P3627642246672044240

/-!
# A396808: G.f. A(x) satisfies (n+1) * [x^n] A(x)^(n+1) = n * [x^n] A(x)^(n+2) for n > 1.

The programs for A396808, there is no canonical definition to state claims against.
-/

/-! ## A396808.P1787095769925872660

`A001068(A129247(n)*A129271(n))`
-/

namespace A396808.P1787095769925872660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001068 (A129247 n * A129271 n).toNat

end

end A396808.P1787095769925872660

/-!
# A396811: Lower (1,1/2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396811, the canonical program `A396811.P3599046288112504341` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396811 has offset 0).

The definition of A396811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396811.P3599046288112504341

`ogf((x^2+2x^3+2x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396811

/-- `ogf((x^2+2x^3+2x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P3599046288112504341.Spec : Prop :=
  ∀ n, P3599046288112504341.a n = A396811 n

theorem P3599046288112504341.correct : P3599046288112504341.Spec := by
  intro n
  simp only [A396811]

end A396811

/-! ## A396811.P8902630611959478645

`Δ[floor(floor(((n-1)/2)²)*n/2)]`
-/

namespace A396811.P8902630611959478645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(((n : ℤ) - 1 : ℚ) / 2) ^ 2⌋ : ℚ) * ((n : ℚ) / 2)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A396811.P8902630611959478645

namespace A396811

/-- `Δ[floor(floor(((n-1)/2)²)*n/2)]` -/
def P8902630611959478645.Spec : Prop :=
  ∀ n, P8902630611959478645.a n = A396811 n

end A396811

/-! ## A396811.P5501033037990759544

`floor((∑[abs(a(n-2))]²+2)/6)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A396811.P5501033037990759544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 2 : ℕ) : ℚ) / 6⌋

end

end A396811.P5501033037990759544

namespace A396811

/-- `floor((∑[abs(a(n-2))]²+2)/6)` -/
def P5501033037990759544.Spec : Prop :=
  ∀ n, P5501033037990759544.a n = A396811 n

end A396811

/-! ## A396811.P1474537010145375271

`∑[a(n-2)+a(n-4)-a(n-6)]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=3, a(5)=2, a(6)=5`
-/

namespace A396811.P1474537010145375271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 2, 3, 2, 5] fun n f1 =>
  f1 (n - 2) + f1 (n - 4) - f1 (n - 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396811.P1474537010145375271

namespace A396811

/-- `∑[a(n-2)+a(n-4)-a(n-6)]` -/
def P1474537010145375271.Spec : Prop :=
  ∀ n, P1474537010145375271.a n = A396811 n

end A396811

/-! ## A396811.P16435928937820396590

`floor(A397108(n)/2)`
-/

namespace A396811.P16435928937820396590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A397108 n : ℚ) / 2⌋

end

end A396811.P16435928937820396590

namespace A396811

/-- `floor(A397108(n)/2)` -/
def P16435928937820396590.Spec : Prop :=
  ∀ n, P16435928937820396590.a n = A396811 n

end A396811

/-! ## A396811.P96192517420944595

`floor(((A004526(n)+n)²+2)/6)`
-/

namespace A396811.P96192517420944595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A004526 n + (n : ℤ)) ^ 2 + 2 : ℚ) / 6⌋

end

end A396811.P96192517420944595

namespace A396811

/-- `floor(((A004526(n)+n)²+2)/6)` -/
def P96192517420944595.Spec : Prop :=
  ∀ n, P96192517420944595.a n = A396811 n

end A396811

/-! ## A396811.P2165965788237703060

`∑[A240828(1+n)]-floor(n/2)`
-/

namespace A396811.P2165965788237703060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240828 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊(n : ℚ) / 2⌋

end

end A396811.P2165965788237703060

namespace A396811

/-- `∑[A240828(1+n)]-floor(n/2)` -/
def P2165965788237703060.Spec : Prop :=
  ∀ n, P2165965788237703060.a n = A396811 n

end A396811

/-! ## A396811.P999224903955279338

`ceil(n²/2)-A000982(ceil(n/2))`
-/

namespace A396811.P999224903955279338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 2⌉ - A000982 ⌈(n : ℚ) / 2⌉.toNat

end

end A396811.P999224903955279338

namespace A396811

/-- `ceil(n²/2)-A000982(ceil(n/2))` -/
def P999224903955279338.Spec : Prop :=
  ∀ n, P999224903955279338.a n = A396811 n

end A396811

/-! ## A396811.P3366068091821481228

`A144065(n)-A265430(n)`
-/

namespace A396811.P3366068091821481228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144065 n - A265430 n

end

end A396811.P3366068091821481228

namespace A396811

/-- `A144065(n)-A265430(n)` -/
def P3366068091821481228.Spec : Prop :=
  ∀ n, P3366068091821481228.a n = A396811 n

end A396811

/-! ## A396811.P14078255827404368286

`A186423(n)-A285869(n)`
-/

namespace A396811.P14078255827404368286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186423 n - A285869 n

end

end A396811.P14078255827404368286

namespace A396811

/-- `A186423(n)-A285869(n)` -/
def P14078255827404368286.Spec : Prop :=
  ∀ n, P14078255827404368286.a n = A396811 n

end A396811

/-! ## A396811.P14345537965673481007

`A330133(n)-A302406(n)`
-/

namespace A396811.P14345537965673481007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330133 n - A302406 n

end

end A396811.P14345537965673481007

namespace A396811

/-- `A330133(n)-A302406(n)` -/
def P14345537965673481007.Spec : Prop :=
  ∀ n, P14345537965673481007.a n = A396811 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14345537965673481007.correct : P14345537965673481007.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396811, Nat.add_sub_cancel, A396811.P14345537965673481007.a, A396811.P3599046288112504341.a, A302406, A302406.P3731408639943378739.a, A330133, A330133.P7212063563680173353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 0, 2] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396811

/-! ## A396811.P15411922502167805928

`A397108(n)-A396812(n)`
-/

namespace A396811.P15411922502167805928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397108 n - A396812 n

end

end A396811.P15411922502167805928

namespace A396811

/-- `A397108(n)-A396812(n)` -/
def P15411922502167805928.Spec : Prop :=
  ∀ n, P15411922502167805928.a n = A396811 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15411922502167805928.correct : P15411922502167805928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396811, Nat.add_sub_cancel, A396811.P15411922502167805928.a, A396811.P3599046288112504341.a, A396812, A396812.P15073648604974252272.a, A397108, A397108.P5735509425177347241.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 2, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396811

/-! ## A396811.P12066239662912351179

`A211538(n+1)+A057353(n)`
-/

namespace A396811.P12066239662912351179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211538 (n + 1) + A057353 n

end

end A396811.P12066239662912351179

namespace A396811

/-- `A211538(n+1)+A057353(n)` -/
def P12066239662912351179.Spec : Prop :=
  ∀ n, P12066239662912351179.a n = A396811 n

end A396811

/-! ## A396811.P13429001418244200442

`A031878(n+1)-A166515(n)`
-/

namespace A396811.P13429001418244200442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031878 (n + 1) - A166515 n

end

end A396811.P13429001418244200442

namespace A396811

/-- `A031878(n+1)-A166515(n)` -/
def P13429001418244200442.Spec : Prop :=
  ∀ n, P13429001418244200442.a n = A396811 n

end A396811

/-! ## A396811.P13627692287878568397

`A211539(n)-A059169(n+1)`
-/

namespace A396811.P13627692287878568397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211539 n - A059169 (n + 1)

end

end A396811.P13627692287878568397

namespace A396811

/-- `A211539(n)-A059169(n+1)` -/
def P13627692287878568397.Spec : Prop :=
  ∀ n, P13627692287878568397.a n = A396811 n

end A396811

/-! ## A396811.P2510212142831280075

`A397990(n)-A378790(n+1)`
-/

namespace A396811.P2510212142831280075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397990 n - A378790 (n + 1)

end

end A396811.P2510212142831280075

namespace A396811

/-- `A397990(n)-A378790(n+1)` -/
def P2510212142831280075.Spec : Prop :=
  ∀ n, P2510212142831280075.a n = A396811 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2510212142831280075.correct : P2510212142831280075.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396811, Nat.add_sub_cancel, A396811.P2510212142831280075.a, A396811.P3599046288112504341.a, A378790, A378790.P5769147238918900530.a, A397990, A397990.P7415381113754661748.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 2, 1, 1, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396811

/-! ## A396811.P10199239678059011385

`A186423(n)-A212831(A186421(n))`
-/

namespace A396811.P10199239678059011385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186423 n - A212831 (A186421 n).toNat

end

end A396811.P10199239678059011385

namespace A396811

/-- `A186423(n)-A212831(A186421(n))` -/
def P10199239678059011385.Spec : Prop :=
  ∀ n, P10199239678059011385.a n = A396811 n

end A396811

/-! ## A396811.P13524848070040083522

`A008794(n)+A007590(A004526(n+1))`
-/

namespace A396811.P13524848070040083522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n + A007590 (A004526 (n + 1)).toNat

end

end A396811.P13524848070040083522

namespace A396811

/-- `A008794(n)+A007590(A004526(n+1))` -/
def P13524848070040083522.Spec : Prop :=
  ∀ n, P13524848070040083522.a n = A396811 n

end A396811

/-! ## A396811.P6875663947744598230

`A061925(n)-A061925(A004526(n+1))`
-/

namespace A396811.P6875663947744598230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061925 n - A061925 (A004526 (n + 1)).toNat

end

end A396811.P6875663947744598230

namespace A396811

/-- `A061925(n)-A061925(A004526(n+1))` -/
def P6875663947744598230.Spec : Prop :=
  ∀ n, P6875663947744598230.a n = A396811 n

end A396811

/-! ## A396811.P18111433255928058277

`A396813(n+1)+A396812(n)-A396814(n+1)`
-/

namespace A396811.P18111433255928058277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396813 (n + 1) + (A396812 n - A396814 (n + 1))

end

end A396811.P18111433255928058277

namespace A396811

/-- `A396813(n+1)+A396812(n)-A396814(n+1)` -/
def P18111433255928058277.Spec : Prop :=
  ∀ n, P18111433255928058277.a n = A396811 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18111433255928058277.correct : P18111433255928058277.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396811, Nat.add_sub_cancel, A396811.P18111433255928058277.a, A396811.P3599046288112504341.a, A396812, A396812.P15073648604974252272.a, A396813, A396813.P17724190331950591389.a, A396814, A396814.P11618353801760511473.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 2, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396811

/-!
# A396812: Upper (1,1/2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396812, the canonical program `A396812.P15073648604974252272` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396812 has offset 0).

The definition of A396812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396812.P15073648604974252272

`ogf((x+x^2+2x^4+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396812

/-- `ogf((x+x^2+2x^4+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P15073648604974252272.Spec : Prop :=
  ∀ n, P15073648604974252272.a n = A396812 n

theorem P15073648604974252272.correct : P15073648604974252272.Spec := by
  intro n
  simp only [A396812]

end A396812

/-! ## A396812.P13406750902787101603

`ceil(floor(3*n/2)²/6)`
-/

namespace A396812.P13406750902787101603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌊(3 * n : ℚ) / 2⌋ ^ 2 : ℚ) / 6⌉

end

end A396812.P13406750902787101603

namespace A396812

/-- `ceil(floor(3*n/2)²/6)` -/
def P13406750902787101603.Spec : Prop :=
  ∀ n, P13406750902787101603.a n = A396812 n

end A396812

/-! ## A396812.P15183205315634955401

`∑[n-1-n%2*a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A396812.P15183205315634955401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (n : ℤ) - 1 - ((n % 2 : ℕ) : ℤ) * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396812.P15183205315634955401

namespace A396812

/-- `∑[n-1-n%2*a(n-2)]` -/
def P15183205315634955401.Spec : Prop :=
  ∀ n, P15183205315634955401.a n = A396812 n

end A396812

/-! ## A396812.P4585387032615770489

`round(A397108(n)/2)`
-/

namespace A396812.P4585387032615770489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A397108 n : ℚ) / 2)

end

end A396812.P4585387032615770489

namespace A396812

/-- `round(A397108(n)/2)` -/
def P4585387032615770489.Spec : Prop :=
  ∀ n, P4585387032615770489.a n = A396812 n

end A396812

/-! ## A396812.P12642287488782048447

`A186423(n)-floor(n/2)`
-/

namespace A396812.P12642287488782048447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186423 n - ⌊(n : ℚ) / 2⌋

end

end A396812.P12642287488782048447

namespace A396812

/-- `A186423(n)-floor(n/2)` -/
def P12642287488782048447.Spec : Prop :=
  ∀ n, P12642287488782048447.a n = A396812 n

end A396812

/-! ## A396812.P13819050240185447784

`A144065(n)-A187322(n)`
-/

namespace A396812.P13819050240185447784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144065 n - A187322 n

end

end A396812.P13819050240185447784

namespace A396812

/-- `A144065(n)-A187322(n)` -/
def P13819050240185447784.Spec : Prop :=
  ∀ n, P13819050240185447784.a n = A396812 n

end A396812

/-! ## A396812.P15316131571833056310

`A397108(n)-A396811(n)`
-/

namespace A396812.P15316131571833056310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397108 n - A396811 n

end

end A396812.P15316131571833056310

namespace A396812

/-- `A397108(n)-A396811(n)` -/
def P15316131571833056310.Spec : Prop :=
  ∀ n, P15316131571833056310.a n = A396812 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15316131571833056310.correct : P15316131571833056310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396812, Nat.add_sub_cancel, A396812.P15316131571833056310.a, A396812.P15073648604974252272.a, A396811, A396811.P3599046288112504341.a, A397108, A397108.P5735509425177347241.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 2, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396812

/-! ## A396812.P4509710953926639197

`∑[A215495(n)]-A215495(n)`
-/

namespace A396812.P4509710953926639197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A215495 n

end

end A396812.P4509710953926639197

namespace A396812

/-- `∑[A215495(n)]-A215495(n)` -/
def P4509710953926639197.Spec : Prop :=
  ∀ n, P4509710953926639197.a n = A396812 n

end A396812

/-! ## A396812.P18020907580303083637

`A378790(n+1)-A026741(n)`
-/

namespace A396812.P18020907580303083637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378790 (n + 1) - A026741 n

end

end A396812.P18020907580303083637

namespace A396812

/-- `A378790(n+1)-A026741(n)` -/
def P18020907580303083637.Spec : Prop :=
  ∀ n, P18020907580303083637.a n = A396812 n

end A396812

/-! ## A396812.P17694658258241735207

`∪[A238410(n+1), A393677(n)]`
-/

namespace A396812.P17694658258241735207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393677 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396812.P17694658258241735207

namespace A396812

/-- `∪[A238410(n+1), A393677(n)]` -/
def P17694658258241735207.Spec : Prop :=
  ∀ n, (P17694658258241735207.a n : ℤ) = A396812 n

end A396812

/-! ## A396812.P10752528138308163685

`A111712(n+1)-A391537(n+1)`
-/

namespace A396812.P10752528138308163685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111712 (n + 1) - A391537 (n + 1)

end

end A396812.P10752528138308163685

namespace A396812

/-- `A111712(n+1)-A391537(n+1)` -/
def P10752528138308163685.Spec : Prop :=
  ∀ n, P10752528138308163685.a n = A396812 n

end A396812

/-! ## A396812.P4540279711999544332

`A000982(n)-A007590(A004526(n+1))`
-/

namespace A396812.P4540279711999544332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n - A007590 (A004526 (n + 1)).toNat

end

end A396812.P4540279711999544332

namespace A396812

/-- `A000982(n)-A007590(A004526(n+1))` -/
def P4540279711999544332.Spec : Prop :=
  ∀ n, P4540279711999544332.a n = A396812 n

end A396812

/-! ## A396812.P12263368457915312169

`A396814(n+1)+A396811(n)-A396813(n+1)`
-/

namespace A396812.P12263368457915312169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396814 (n + 1) + (A396811 n - A396813 (n + 1))

end

end A396812.P12263368457915312169

namespace A396812

/-- `A396814(n+1)+A396811(n)-A396813(n+1)` -/
def P12263368457915312169.Spec : Prop :=
  ∀ n, P12263368457915312169.a n = A396812 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12263368457915312169.correct : P12263368457915312169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396812, Nat.add_sub_cancel, A396812.P12263368457915312169.a, A396812.P15073648604974252272.a, A396811, A396811.P3599046288112504341.a, A396813, A396813.P17724190331950591389.a, A396814, A396814.P11618353801760511473.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 2, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396812

/-! ## A396812.P12066893314063882069

`A396814(n+1)-A215495(2*n)`
-/

namespace A396812.P12066893314063882069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396814 (n + 1) - A215495 (2 * n)

end

end A396812.P12066893314063882069

namespace A396812

/-- `A396814(n+1)-A215495(2*n)` -/
def P12066893314063882069.Spec : Prop :=
  ∀ n, P12066893314063882069.a n = A396812 n

end A396812

/-! ## A396812.P7185380213475732853

`A110654(A397108(n))`
-/

namespace A396812.P7185380213475732853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A397108 n).toNat

end

end A396812.P7185380213475732853

namespace A396812

/-- `A110654(A397108(n))` -/
def P7185380213475732853.Spec : Prop :=
  ∀ n, P7185380213475732853.a n = A396812 n

end A396812

/-!
# A396813: Lower (1/2,1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396813, the canonical program `A396813.P17724190331950591389` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396813 has offset 0).

The definition of A396813 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396813.P17724190331950591389

`ogf((x+2x^3+2x^4+x^5)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396813

/-- `ogf((x+2x^3+2x^4+x^5)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P17724190331950591389.Spec : Prop :=
  ∀ n, P17724190331950591389.a n = A396813 n

theorem P17724190331950591389.correct : P17724190331950591389.Spec := by
  intro n
  simp only [A396813]

end A396813

/-! ## A396813.P14765633851398266786

`∑[a(xor(1, n-3))+2]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A396813.P14765633851398266786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (Int.xor 1 ((n : ℤ) - 3)).toNat + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P14765633851398266786

namespace A396813

/-- `∑[a(xor(1, n-3))+2]` -/
def P14765633851398266786.Spec : Prop :=
  ∀ n, (P14765633851398266786.a n : ℤ) = A396813 n

end A396813

/-! ## A396813.P11624771789705488242

`floor((ceil(3*n/2)²+2)/6)`
-/

namespace A396813.P11624771789705488242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌈3 * ((n : ℚ) / 2)⌉ ^ 2 + 2 : ℚ) / 6⌋

end

end A396813.P11624771789705488242

namespace A396813

/-- `floor((ceil(3*n/2)²+2)/6)` -/
def P11624771789705488242.Spec : Prop :=
  ∀ n, P11624771789705488242.a n = A396813 n

end A396813

/-! ## A396813.P17031582197009336318

`floor(∑[∑[n]/a(n-1)]-n)` with `a(0)=0, a(1)=2`
-/

namespace A396813.P17031582197009336318
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j - (n : ℚ)⌋

end

end A396813.P17031582197009336318

namespace A396813

/-- `floor(∑[∑[n]/a(n-1)]-n)` -/
def P17031582197009336318.Spec : Prop :=
  ∀ n, P17031582197009336318.a n = A396813 n

end A396813

/-! ## A396813.P2741449263696793804

`∑[∑[A186422(n)]-1]`
-/

namespace A396813.P2741449263696793804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186422 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P2741449263696793804

namespace A396813

/-- `∑[∑[A186422(n)]-1]` -/
def P2741449263696793804.Spec : Prop :=
  ∀ n, P2741449263696793804.a n = A396813 n

end A396813

/-! ## A396813.P15850035687248025165

`∑[A186421(1+n)-1]`
-/

namespace A396813.P15850035687248025165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186421 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P15850035687248025165

namespace A396813

/-- `∑[A186421(1+n)-1]` -/
def P15850035687248025165.Spec : Prop :=
  ∀ n, P15850035687248025165.a n = A396813 n

end A396813

/-! ## A396813.P3136405587890649360

`∑[A186813(n)%(n+1)]`
-/

namespace A396813.P3136405587890649360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A186813 n) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P3136405587890649360

namespace A396813

/-- `∑[A186813(n)%(n+1)]` -/
def P3136405587890649360.Spec : Prop :=
  ∀ n, P3136405587890649360.a n = A396813 n

end A396813

/-! ## A396813.P11790226577454912101

`A001318(n)-floor((n+2)/4)`
-/

namespace A396813.P11790226577454912101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n - ⌊(n + 2 : ℚ) / 4⌋

end

end A396813.P11790226577454912101

namespace A396813

/-- `A001318(n)-floor((n+2)/4)` -/
def P11790226577454912101.Spec : Prop :=
  ∀ n, P11790226577454912101.a n = A396813 n

end A396813

/-! ## A396813.P17135223248173812251

`A396814(n)-A021913(n)`
-/

namespace A396813.P17135223248173812251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396814 n - A021913 n

end

end A396813.P17135223248173812251

namespace A396813

/-- `A396814(n)-A021913(n)` -/
def P17135223248173812251.Spec : Prop :=
  ∀ n, P17135223248173812251.a n = A396813 n

end A396813

/-! ## A396813.P14775572292420901553

`A269403(n)-A166515(n)`
-/

namespace A396813.P14775572292420901553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269403 n - A166515 n

end

end A396813.P14775572292420901553

namespace A396813

/-- `A269403(n)-A166515(n)` -/
def P14775572292420901553.Spec : Prop :=
  ∀ n, P14775572292420901553.a n = A396813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14775572292420901553.correct : P14775572292420901553.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396813, Nat.add_sub_cancel, A396813.P14775572292420901553.a, A396813.P17724190331950591389.a, A166515, A166515.P15156603965491771159.a, A269403, A269403.P14476150001914930723.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 2, -1, 2, 1] [1, -2, 1, 0, -1, 2, -1] [1, 1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, -1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396813

/-! ## A396813.P2950577443659302405

`A330707(n)-A211539(n)`
-/

namespace A396813.P2950577443659302405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330707 n - A211539 n

end

end A396813.P2950577443659302405

namespace A396813

/-- `A330707(n)-A211539(n)` -/
def P2950577443659302405.Spec : Prop :=
  ∀ n, P2950577443659302405.a n = A396813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2950577443659302405.correct : P2950577443659302405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396813, Nat.add_sub_cancel, A396813.P2950577443659302405.a, A396813.P17724190331950591389.a, A211539, A211539.P10983255820154818639.a, A330707, A330707.P14518426581680011043.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396813

/-! ## A396813.P14502963240072141618

`A397107(n)-A396814(n)`
-/

namespace A396813.P14502963240072141618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397107 n - A396814 n

end

end A396813.P14502963240072141618

namespace A396813

/-- `A397107(n)-A396814(n)` -/
def P14502963240072141618.Spec : Prop :=
  ∀ n, P14502963240072141618.a n = A396813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14502963240072141618.correct : P14502963240072141618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396813, Nat.add_sub_cancel, A396813.P14502963240072141618.a, A396813.P17724190331950591389.a, A396814, A396814.P11618353801760511473.a, A397107, A397107.P4166444551194803605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396813

/-! ## A396813.P7542974485441903040

`A319390(n)-A128929(n+4)`
-/

namespace A396813.P7542974485441903040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319390 n - A128929 (n + 4)

end

end A396813.P7542974485441903040

namespace A396813

/-- `A319390(n)-A128929(n+4)` -/
def P7542974485441903040.Spec : Prop :=
  ∀ n, P7542974485441903040.a n = A396813 n

end A396813

/-! ## A396813.P9998808882728329363

`A111710(n+1)-A186353(n+1)`
-/

namespace A396813.P9998808882728329363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111710 (n + 1) - A186353 (n + 1)

end

end A396813.P9998808882728329363

namespace A396813

/-- `A111710(n+1)-A186353(n+1)` -/
def P9998808882728329363.Spec : Prop :=
  ∀ n, P9998808882728329363.a n = A396813 n

end A396813

/-! ## A396813.P11442843097029201220

`A000982(n)-A000982(A004526(n))`
-/

namespace A396813.P11442843097029201220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n - A000982 (A004526 n).toNat

end

end A396813.P11442843097029201220

namespace A396813

/-- `A000982(n)-A000982(A004526(n))` -/
def P11442843097029201220.Spec : Prop :=
  ∀ n, P11442843097029201220.a n = A396813 n

end A396813

/-! ## A396813.P713188308114914773

`A061925(n)-A061925(A004526(n))`
-/

namespace A396813.P713188308114914773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061925 n - A061925 (A004526 n).toNat

end

end A396813.P713188308114914773

namespace A396813

/-- `A061925(n)-A061925(A004526(n))` -/
def P713188308114914773.Spec : Prop :=
  ∀ n, P713188308114914773.a n = A396813 n

end A396813

/-! ## A396813.P13052939130499383047

`A008794(n+1)+A007590(A004526(n))`
-/

namespace A396813.P13052939130499383047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (n + 1) + A007590 (A004526 n).toNat

end

end A396813.P13052939130499383047

namespace A396813

/-- `A008794(n+1)+A007590(A004526(n))` -/
def P13052939130499383047.Spec : Prop :=
  ∀ n, P13052939130499383047.a n = A396813 n

end A396813

/-! ## A396813.P7595779180956732956

`A396814(n)+A397266(n)-A397267(n)`
-/

namespace A396813.P7595779180956732956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396814 n + (A397266 n - A397267 n)

end

end A396813.P7595779180956732956

namespace A396813

/-- `A396814(n)+A397266(n)-A397267(n)` -/
def P7595779180956732956.Spec : Prop :=
  ∀ n, P7595779180956732956.a n = A396813 n

end A396813

/-! ## A396813.P7331839212620671674

`∑[Δ[A186423(n)]-1]`
-/

namespace A396813.P7331839212620671674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186423 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P7331839212620671674

namespace A396813

/-- `∑[Δ[A186423(n)]-1]` -/
def P7331839212620671674.Spec : Prop :=
  ∀ n, P7331839212620671674.a n = A396813 n

end A396813

/-! ## A396813.P7716712407212896181

`∑[A212831(n+2)-2]`
-/

namespace A396813.P7716712407212896181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212831 (n + 2) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396813.P7716712407212896181

namespace A396813

/-- `∑[A212831(n+2)-2]` -/
def P7716712407212896181.Spec : Prop :=
  ∀ n, P7716712407212896181.a n = A396813 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7716712407212896181.correct : P7716712407212896181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396813, Nat.add_sub_cancel, A396813.P7716712407212896181.f1, A396813.P7716712407212896181.a, A396813.P17724190331950591389.a, A212831, A212831.P6323843744347401563.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396813

/-!
# A396814: Upper (1/2,1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396814, the canonical program `A396814.P11618353801760511473` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396814 has offset 0).

The definition of A396814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396814.P11618353801760511473

`ogf((x+x^2+2x^3+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396814

/-- `ogf((x+x^2+2x^3+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P11618353801760511473.Spec : Prop :=
  ∀ n, P11618353801760511473.a n = A396814 n

theorem P11618353801760511473.correct : P11618353801760511473.Spec := by
  intro n
  simp only [A396814]

end A396814

/-! ## A396814.P17752515256205160782

`ceil(ceil(9*n/6)²/6)`
-/

namespace A396814.P17752515256205160782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(9 * n : ℚ) / 6⌉ ^ 2 : ℚ) / 6⌉

end

end A396814.P17752515256205160782

namespace A396814

/-- `ceil(ceil(9*n/6)²/6)` -/
def P17752515256205160782.Spec : Prop :=
  ∀ n, P17752515256205160782.a n = A396814 n

end A396814

/-! ## A396814.P7686182655839159609

`∑[gcd(n, ∑[n])]-floor(n/4)`
-/

namespace A396814.P7686182655839159609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌊(n : ℚ) / 4⌋

end

end A396814.P7686182655839159609

namespace A396814

/-- `∑[gcd(n, ∑[n])]-floor(n/4)` -/
def P7686182655839159609.Spec : Prop :=
  ∀ n, P7686182655839159609.a n = A396814 n

end A396814

/-! ## A396814.P7797031209795195107

`∑[lcm(2, n)/2]-floor(n/4)`
-/

namespace A396814.P7797031209795195107
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (⌊(n : ℚ) / 4⌋ : ℚ)

end

end A396814.P7797031209795195107

namespace A396814

/-- `∑[lcm(2, n)/2]-floor(n/4)` -/
def P7797031209795195107.Spec : Prop :=
  ∀ n, P7797031209795195107.a n = (A396814 n : ℚ)

end A396814

/-! ## A396814.P12825879903100001041

`round(∑[∑[n]/a(n-1)]-n)` with `a(0)=0, a(1)=2`
-/

namespace A396814.P12825879903100001041
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℚ))

end

end A396814.P12825879903100001041

namespace A396814

/-- `round(∑[∑[n]/a(n-1)]-n)` -/
def P12825879903100001041.Spec : Prop :=
  ∀ n, P12825879903100001041.a n = A396814 n

end A396814

/-! ## A396814.P377153045458087552

`∑[n]-ceil(∑[or(1, -n)+n]²/2)+1`
-/

namespace A396814.P377153045458087552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ)) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌈(((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℤ) : ℚ) / 2⌉ + 1

end

end A396814.P377153045458087552

namespace A396814

/-- `∑[n]-ceil(∑[or(1, -n)+n]²/2)+1` -/
def P377153045458087552.Spec : Prop :=
  ∀ n, P377153045458087552.a n = A396814 n

end A396814

/-! ## A396814.P1190012677650883839

`round(A397107(n)/2)`
-/

namespace A396814.P1190012677650883839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A397107 n : ℚ) / 2)

end

end A396814.P1190012677650883839

namespace A396814

/-- `round(A397107(n)/2)` -/
def P1190012677650883839.Spec : Prop :=
  ∀ n, P1190012677650883839.a n = A396814 n

end A396814

/-! ## A396814.P4877187292884515329

`∑[A185048(n+2)-1]`
-/

namespace A396814.P4877187292884515329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396814.P4877187292884515329

namespace A396814

/-- `∑[A185048(n+2)-1]` -/
def P4877187292884515329.Spec : Prop :=
  ∀ n, P4877187292884515329.a n = A396814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4877187292884515329.correct : P4877187292884515329.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396814, Nat.add_sub_cancel, A396814.P4877187292884515329.f1, A396814.P4877187292884515329.a, A396814.P11618353801760511473.a, A185048, A185048.P12342454790647845616.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 1, 1, 1, -1, 1, 1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396814

/-! ## A396814.P16475038382671687961

`A001318(n)-floor(n/4)`
-/

namespace A396814.P16475038382671687961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n - ⌊(n : ℚ) / 4⌋

end

end A396814.P16475038382671687961

namespace A396814

/-- `A001318(n)-floor(n/4)` -/
def P16475038382671687961.Spec : Prop :=
  ∀ n, P16475038382671687961.a n = A396814 n

end A396814

/-! ## A396814.P1856998285328674041

`∑[A026741(n)]-floor(n/4)`
-/

namespace A396814.P1856998285328674041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊(n : ℚ) / 4⌋

end

end A396814.P1856998285328674041

namespace A396814

/-- `∑[A026741(n)]-floor(n/4)` -/
def P1856998285328674041.Spec : Prop :=
  ∀ n, P1856998285328674041.a n = A396814 n

end A396814

/-! ## A396814.P2644498046397632052

`A396813(n)+A021913(n)`
-/

namespace A396814.P2644498046397632052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396813 n + A021913 n

end

end A396814.P2644498046397632052

namespace A396814

/-- `A396813(n)+A021913(n)` -/
def P2644498046397632052.Spec : Prop :=
  ∀ n, P2644498046397632052.a n = A396814 n

end A396814

/-! ## A396814.P16308844337168864929

`A319390(n)-A008621(n)`
-/

namespace A396814.P16308844337168864929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319390 n - A008621 n

end

end A396814.P16308844337168864929

namespace A396814

/-- `A319390(n)-A008621(n)` -/
def P16308844337168864929.Spec : Prop :=
  ∀ n, P16308844337168864929.a n = A396814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16308844337168864929.correct : P16308844337168864929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396814, Nat.add_sub_cancel, A396814.P16308844337168864929.a, A396814.P11618353801760511473.a, A008621, A008621.P16254263843810723736.a, A319390, A319390.P15060225293002748640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -1, 0, 0, -1, 1] [1, 0, -1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396814

/-! ## A396814.P4463891337687976480

`A249852(n)-A210978(n)`
-/

namespace A396814.P4463891337687976480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249852 n - A210978 n

end

end A396814.P4463891337687976480

namespace A396814

/-- `A249852(n)-A210978(n)` -/
def P4463891337687976480.Spec : Prop :=
  ∀ n, P4463891337687976480.a n = A396814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4463891337687976480.correct : P4463891337687976480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396814, Nat.add_sub_cancel, A396814.P4463891337687976480.a, A396814.P11618353801760511473.a, A210978, A210978.P9647571706520754832.a, A249852, A249852.P1646210956448613039.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396814

/-! ## A396814.P3498640544309494078

`A387355(n)-A211539(n)`
-/

namespace A396814.P3498640544309494078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387355 n - A211539 n

end

end A396814.P3498640544309494078

namespace A396814

/-- `A387355(n)-A211539(n)` -/
def P3498640544309494078.Spec : Prop :=
  ∀ n, P3498640544309494078.a n = A396814 n

end A396814

/-! ## A396814.P2005655986351961052

`A397107(n)-A396813(n)`
-/

namespace A396814.P2005655986351961052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397107 n - A396813 n

end

end A396814.P2005655986351961052

namespace A396814

/-- `A397107(n)-A396813(n)` -/
def P2005655986351961052.Spec : Prop :=
  ∀ n, P2005655986351961052.a n = A396814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2005655986351961052.correct : P2005655986351961052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A396814, Nat.add_sub_cancel, A396814.P2005655986351961052.a, A396814.P11618353801760511473.a, A396813, A396813.P17724190331950591389.a, A397107, A397107.P4166444551194803605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A396814

/-! ## A396814.P7747928874751044938

`A378790(n+1)-A004525(n)`
-/

namespace A396814.P7747928874751044938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378790 (n + 1) - A004525 n

end

end A396814.P7747928874751044938

namespace A396814

/-- `A378790(n+1)-A004525(n)` -/
def P7747928874751044938.Spec : Prop :=
  ∀ n, P7747928874751044938.a n = A396814 n

end A396814

/-! ## A396814.P4812048375076192551

`A000982(n)-A007590(A004526(n))`
-/

namespace A396814.P4812048375076192551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n - A007590 (A004526 n).toNat

end

end A396814.P4812048375076192551

namespace A396814

/-- `A000982(n)-A007590(A004526(n))` -/
def P4812048375076192551.Spec : Prop :=
  ∀ n, P4812048375076192551.a n = A396814 n

end A396814

/-! ## A396814.P1803251178009627917

`∑[(A212831(n+2)*n)%(n+1)]`
-/

namespace A396814.P1803251178009627917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212831 (n + 2) * (n : ℤ)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396814.P1803251178009627917

namespace A396814

/-- `∑[(A212831(n+2)*n)%(n+1)]` -/
def P1803251178009627917.Spec : Prop :=
  ∀ n, P1803251178009627917.a n = A396814 n

end A396814

/-! ## A396814.P16127498228668117626

`∑{#}[floor((n+1)/2)-1, n-#]-floor(n/4)`
-/

namespace A396814.P16127498228668117626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ)) - ⌊(n : ℚ) / 4⌋

end

end A396814.P16127498228668117626

namespace A396814

/-- `∑{#}[floor((n+1)/2)-1, n-#]-floor(n/4)` -/
def P16127498228668117626.Spec : Prop :=
  ∀ n, P16127498228668117626.a n = A396814 n

end A396814

/-! ## A396814.P10455225044222157632

`A109613(A186423(n+1))-(n+1)`
-/

namespace A396814.P10455225044222157632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A186423 (n + 1)).toNat - (n + 1 : ℤ)

end

end A396814.P10455225044222157632

namespace A396814

/-- `A109613(A186423(n+1))-(n+1)` -/
def P10455225044222157632.Spec : Prop :=
  ∀ n, P10455225044222157632.a n = A396814 n

end A396814

/-!
# A396816: a(n) is the maximum size of a subset of the cyclic group Z/nZ that can be partitioned into three sum-free sets.

The programs for A396816, there is no canonical definition to state claims against.
-/

/-! ## A396816.P15631570581558138155

`∑[A092220(∑[A072545(3*n+1)+1])+1]`
-/

namespace A396816.P15631570581558138155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072545 (3 * n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (∑ j ∈ Finset.range (n + 1), f2 j).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396816.P15631570581558138155

/-!
# A396824: Numbers with no initial substring divisible by 3.

The programs for A396824, there is no canonical definition to state claims against.
-/

/-! ## A396824.P8331170849599182083

`record[A329424(1+n)]`
-/

namespace A396824.P8331170849599182083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329424 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A396824.P8331170849599182083

/-! ## A396824.P16817553786140591400

`lt[n, 2*A329424(n)]`
-/

namespace A396824.P16817553786140591400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A329424 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A396824.P16817553786140591400

/-! ## A396824.P12249205307089163944

`eq[n, A329424(round(sqrt(n²+1)))]`
-/

namespace A396824.P12249205307089163944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329424 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A396824.P12249205307089163944

/-! ## A396824.P13993940041155116083

`lt[A000009(n+1), A217302(A329424(n))]`
-/

namespace A396824.P13993940041155116083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217302 (A329424 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A396824.P13993940041155116083

/-! ## A396824.P10666399253882126830

`lt[A302494(n+1), A250120(A329424(n))]`
-/

namespace A396824.P10666399253882126830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (A329424 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A396824.P10666399253882126830

/-!
# A396825: Positive integers that don't occur in A397366.

The programs for A396825, there is no canonical definition to state claims against.
-/

/-! ## A396825.P9128870479971590723

`lt[A000089(A317186(2*n+1)), A000089(n+1)]`
-/

namespace A396825.P9128870479971590723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000089 (A317186 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000089 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A396825.P9128870479971590723

/-! ## A396825.P10319434784303627864

`lt[A001842(n+4)*A269841(n+1), A025426(n+1)]`
-/

namespace A396825.P10319434784303627864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (n + 4) * A269841 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A396825.P10319434784303627864

/-! ## A396825.P13198954985897042520

`lt[A001842(n+4)*A263015(n+3), A025426(n+1)]`
-/

namespace A396825.P13198954985897042520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (n + 4) * A263015 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A396825.P13198954985897042520

/-! ## A396825.P16552464141901939836

`eq[A087889(n+1), A151925(n+1)]`
-/

namespace A396825.P16552464141901939836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151925 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A396825.P16552464141901939836

/-! ## A396825.P17952162967231158715

`eq[A010156(∑[(n+1)²]), A316831(n)]`
-/

namespace A396825.P17952162967231158715
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010156 (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316831 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A396825.P17952162967231158715

/-!
# A396827: a(n) is the number of distinct primitive integer-sided triangles (x, y, z) with sopfr(x) = sopfr(y) = sopfr(z) = n, where sopfr is A001414.

The programs for A396827, there is no canonical definition to state claims against.
-/

/-! ## A396827.P1117592131260698448

`∑{#}[n, A046675(#)*A396826(n-#+1)]`
-/

namespace A396827.P1117592131260698448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046675 k * A396826 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A396827.P1117592131260698448

/-!
# A396829: a(n) is the least number of prime factors for any squarefree abundant number with prime(n) (the n-th prime) as its least prime factor.

The programs for A396829, there is no canonical definition to state claims against.
-/

/-! ## A396829.P5736575882013967725

`A007707(1+n)-n`
-/

namespace A396829.P5736575882013967725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007707 (1 + n) - (n : ℤ)

end

end A396829.P5736575882013967725

/-! ## A396829.P17489897171785320905

`A007684(1+n)+A000007(n)-n`
-/

namespace A396829.P17489897171785320905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007684 (1 + n) + A000007 n - (n : ℤ)

end

end A396829.P17489897171785320905

/-! ## A396829.P11793020103817481169

`or(A007684(1+n), A186685(n+2))-n`
-/

namespace A396829.P11793020103817481169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007684 (1 + n)) (A186685 (n + 2)) - (n : ℤ)

end

end A396829.P11793020103817481169

/-! ## A396829.P578900577425200067

`A010051(3*(n+1))+A007684(n+1)-n`
-/

namespace A396829.P578900577425200067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (3 * (n + 1)) + A007684 (n + 1) - (n : ℤ)

end

end A396829.P578900577425200067

/-! ## A396829.P12689521905940503343

`A007684(n+1)+A108227(n+1)-A107705(n+1)-n`
-/

namespace A396829.P12689521905940503343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007684 (n + 1) + (A108227 (n + 1) - A107705 (n + 1)) - (n : ℤ)

end

end A396829.P12689521905940503343

/-! ## A396829.P10670444649156065449

`A000720(A007708(n+1))-n`
-/

namespace A396829.P10670444649156065449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A007708 (n + 1)).toNat - (n : ℤ)

end

end A396829.P10670444649156065449

/-! ## A396829.P5841499579441963615

`A354871(A007708(1+n))-n`
-/

namespace A396829.P5841499579441963615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354871 (A007708 (1 + n)).toNat - (n : ℤ)

end

end A396829.P5841499579441963615

/-!
# A396830: a(n) = Sum_{1 <= x_1, x_2, x_3, x_4, x_5 <= n} gcd(x_1, x_2, x_3, x_4, n)/gcd(x_1, x_2, x_3, x_4, x_5, n).

The programs for A396830, the canonical program `A396830.P2907240804271392718` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396830 has offset 1).

The definition of A396830 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A396830.P2907240804271392718

`∑{d}[n+1, A002618(#)*A372961((n+1)/#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A396830

/-- `∑{d}[n+1, A002618(#)*A372961((n+1)/#)]` -/
def P2907240804271392718.Spec : Prop :=
  ∀ n, P2907240804271392718.a n = A396830 (n + 1)

theorem P2907240804271392718.correct : P2907240804271392718.Spec := by
  intro n
  simp only [A396830, Nat.add_sub_cancel]

end A396830

/-! ## A396830.P12884593798478594136

`∑{d}[n+1, A115224(#)*A373059((n+1)/#)]`
-/

namespace A396830.P12884593798478594136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A115224 d * A373059 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A396830.P12884593798478594136

namespace A396830

/-- `∑{d}[n+1, A115224(#)*A373059((n+1)/#)]` -/
def P12884593798478594136.Spec : Prop :=
  ∀ n, P12884593798478594136.a n = A396830 (n + 1)

end A396830

/-! ## A396830.P4754321605450871801

`∑{d}[n+1, A238533(#)*A396757((n+1)/#)]`
-/

namespace A396830.P4754321605450871801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A238533 d * A396757 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A396830.P4754321605450871801

namespace A396830

/-- `∑{d}[n+1, A238533(#)*A396757((n+1)/#)]` -/
def P4754321605450871801.Spec : Prop :=
  ∀ n, P4754321605450871801.a n = A396830 (n + 1)

end A396830

/-! ## A396830.P9557666501578842314

`∑{d}[n+1, A328641(#)*A372927((n+1)/#)]`
-/

namespace A396830.P9557666501578842314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328641 d * A372927 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A396830.P9557666501578842314

namespace A396830

/-- `∑{d}[n+1, A328641(#)*A372927((n+1)/#)]` -/
def P9557666501578842314.Spec : Prop :=
  ∀ n, P9557666501578842314.a n = A396830 (n + 1)

end A396830

/-!
# A396831: a(n) is the n-th digit after the decimal point in the decimal expansion of the natural logarithm of n.

The programs for A396831, the canonical program `A396831.P9098142302927561969` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396831 has offset 1).

The definition of A396831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396831.P9098142302927561969

`floor(10^(n+1)*(log(n+1)-floor(log(n+1))))%10`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396831

/-- `floor(10^(n+1)*(log(n+1)-floor(log(n+1))))%10` -/
def P9098142302927561969.Spec : Prop :=
  ∀ n, P9098142302927561969.a n = A396831 (n + 1)

theorem P9098142302927561969.correct : P9098142302927561969.Spec := by
  intro n
  simp only [A396831, Nat.add_sub_cancel]

end A396831

/-!
# A396832: Number of permutations p of [n] such that k * p(k) >= n-1 for 1 <= k <= n.

The programs for A396832, there is no canonical definition to state claims against.
-/

/-! ## A396832.P15397485972500908801

`A102443(A205544(n))`
-/

namespace A396832.P15397485972500908801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102443 (A205544 n).toNat

end

end A396832.P15397485972500908801

/-! ## A396832.P17560827658108394128

`A376065(A355191(n))`
-/

namespace A396832.P17560827658108394128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376065 (A355191 n).toNat

end

end A396832.P17560827658108394128

/-! ## A396832.P1759529910992716794

`A258596(A122446(n+1))`
-/

namespace A396832.P1759529910992716794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258596 (A122446 (n + 1)).toNat

end

end A396832.P1759529910992716794

/-! ## A396832.P18054706001449534537

`A000010(n+1)*A351524(A365976(n))`
-/

namespace A396832.P18054706001449534537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * A351524 (A365976 n).toNat

end

end A396832.P18054706001449534537

/-!
# A396833: The constant coefficient of (x + y + y^-1 + x^-1 + x^-1*y^-1)^n.

The programs for A396833, the canonical program `A396833.P2013370594333434394` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396833 has offset 0).

The definition of A396833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396833.P2013370594333434394

`∑{#}[floor(n/2), C(n, #)*C(2*#, #)*C(#, n-2*#)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396833

/-- `∑{#}[floor(n/2), C(n, #)*C(2*#, #)*C(#, n-2*#)]` -/
def P2013370594333434394.Spec : Prop :=
  ∀ n, (P2013370594333434394.a n : ℤ) = A396833 n

theorem P2013370594333434394.correct : P2013370594333434394.Spec := by
  intro n
  simp only [A396833]

end A396833

/-! ## A396833.P4987784780762841051

`∑{#}[n, (-1)^(n-#)*C(n, #)*A275027(#)]`
-/

namespace A396833.P4987784780762841051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A275027 k : ℚ)

end

end A396833.P4987784780762841051

namespace A396833

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A275027(#)]` -/
def P4987784780762841051.Spec : Prop :=
  ∀ n, P4987784780762841051.a n = (A396833 n : ℚ)

end A396833

/-!
# A396834: Lower (2/3,1/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396834, the canonical program `A396834.P5378204169958425296` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396834 has offset 0).

The definition of A396834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396834.P5378204169958425296

`ogf((x^2+x^3+x^4+2x^6+x^7)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396834

/-- `ogf((x^2+x^3+x^4+2x^6+x^7)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))` -/
def P5378204169958425296.Spec : Prop :=
  ∀ n, P5378204169958425296.a n = A396834 n

theorem P5378204169958425296.correct : P5378204169958425296.Spec := by
  intro n
  simp only [A396834]

end A396834

/-! ## A396834.P8805017301532957461

`∑[floor(gcd(2, n)*n/3)]`
-/

namespace A396834.P8805017301532957461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.gcd 2 n * n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P8805017301532957461

namespace A396834

/-- `∑[floor(gcd(2, n)*n/3)]` -/
def P8805017301532957461.Spec : Prop :=
  ∀ n, P8805017301532957461.a n = A396834 n

end A396834

/-! ## A396834.P9918395426462754263

`round(((floor(n/2)+n)/3)²)`
-/

namespace A396834.P9918395426462754263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((⌊(n : ℚ) / 2⌋ + (n : ℤ) : ℚ) / 3) ^ 2)

end

end A396834.P9918395426462754263

namespace A396834

/-- `round(((floor(n/2)+n)/3)²)` -/
def P9918395426462754263.Spec : Prop :=
  ∀ n, P9918395426462754263.a n = A396834 n

end A396834

/-! ## A396834.P13394102649345363289

`∑[floor(n*(2-and(1, n))/3)]`
-/

namespace A396834.P13394102649345363289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) * ((2 - (Nat.land 1 n : ℤ) : ℚ) / 3)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P13394102649345363289

namespace A396834

/-- `∑[floor(n*(2-and(1, n))/3)]` -/
def P13394102649345363289.Spec : Prop :=
  ∀ n, P13394102649345363289.a n = A396834 n

end A396834

/-! ## A396834.P3058368099754653528

`∑[floor(2^and(1, n+1)*n/3)]`
-/

namespace A396834.P3058368099754653528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ Nat.land 1 (n + 1) * n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P3058368099754653528

namespace A396834

/-- `∑[floor(2^and(1, n+1)*n/3)]` -/
def P3058368099754653528.Spec : Prop :=
  ∀ n, P3058368099754653528.a n = A396834 n

end A396834

/-! ## A396834.P15203685624333246091

`∑[floor((2-(n%2)^n)*n/3)]`
-/

namespace A396834.P15203685624333246091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 - (((n % 2) ^ n : ℕ) : ℤ)) * (n : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P15203685624333246091

namespace A396834

/-- `∑[floor((2-(n%2)^n)*n/3)]` -/
def P15203685624333246091.Spec : Prop :=
  ∀ n, P15203685624333246091.a n = A396834 n

end A396834

/-! ## A396834.P5758716485390161088

`∑[floor(lcm(n+1, 2*n)/(2*n+n+2))]`
-/

namespace A396834.P5758716485390161088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm (n + 1) (2 * n) : ℚ) / (2 * n + (n + 2) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P5758716485390161088

namespace A396834

/-- `∑[floor(lcm(n+1, 2*n)/(2*n+n+2))]` -/
def P5758716485390161088.Spec : Prop :=
  ∀ n, P5758716485390161088.a n = A396834 n

end A396834

/-! ## A396834.P14878384155426441764

`floor(A397108(n)/3)`
-/

namespace A396834.P14878384155426441764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A397108 n : ℚ) / 3⌋

end

end A396834.P14878384155426441764

namespace A396834

/-- `floor(A397108(n)/3)` -/
def P14878384155426441764.Spec : Prop :=
  ∀ n, P14878384155426441764.a n = A396834 n

end A396834

/-! ## A396834.P8721015111315332631

`∑[floor(A022998(n)/3)]`
-/

namespace A396834.P8721015111315332631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A022998 n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396834.P8721015111315332631

namespace A396834

/-- `∑[floor(A022998(n)/3)]` -/
def P8721015111315332631.Spec : Prop :=
  ∀ n, P8721015111315332631.a n = A396834 n

end A396834

/-! ## A396834.P12413791602853130717

`A006578(n)-A260708(n)`
-/

namespace A396834.P12413791602853130717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006578 n - A260708 n

end

end A396834.P12413791602853130717

namespace A396834

/-- `A006578(n)-A260708(n)` -/
def P12413791602853130717.Spec : Prop :=
  ∀ n, P12413791602853130717.a n = A396834 n

end A396834

/-! ## A396834.P2690968578021503755

`A000982(n)-A394246(n)`
-/

namespace A396834.P2690968578021503755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n - A394246 n

end

end A396834.P2690968578021503755

namespace A396834

/-- `A000982(n)-A394246(n)` -/
def P2690968578021503755.Spec : Prop :=
  ∀ n, P2690968578021503755.a n = A396834 n

end A396834

/-! ## A396834.P11743085924561306936

`A396835(n)-A354354(n)`
-/

namespace A396834.P11743085924561306936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396835 n - A354354 n

end

end A396834.P11743085924561306936

namespace A396834

/-- `A396835(n)-A354354(n)` -/
def P11743085924561306936.Spec : Prop :=
  ∀ n, P11743085924561306936.a n = A396834 n

end A396834

/-! ## A396834.P13897041219165571376

`A008794(n+1)+A008794(n)-A394246(n)`
-/

namespace A396834.P13897041219165571376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (n + 1) + (A008794 n - A394246 n)

end

end A396834.P13897041219165571376

namespace A396834

/-- `A008794(n+1)+A008794(n)-A394246(n)` -/
def P13897041219165571376.Spec : Prop :=
  ∀ n, P13897041219165571376.a n = A396834 n

end A396834

/-! ## A396834.P11303705506439972904

`A008802(A047270(n+1))`
-/

namespace A396834.P11303705506439972904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008802 (A047270 (n + 1)).toNat

end

end A396834.P11303705506439972904

namespace A396834

/-- `A008802(A047270(n+1))` -/
def P11303705506439972904.Spec : Prop :=
  ∀ n, P11303705506439972904.a n = A396834 n

end A396834

/-! ## A396834.P3719208495283394313

`A002264(A397108(n))`
-/

namespace A396834.P3719208495283394313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A397108 n).toNat

end

end A396834.P3719208495283394313

namespace A396834

/-- `A002264(A397108(n))` -/
def P3719208495283394313.Spec : Prop :=
  ∀ n, P3719208495283394313.a n = A396834 n

end A396834

/-!
# A396835: Upper (2/3,1/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A396835, the canonical program `A396835.P7164218109678521147` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396835 has offset 0).

The definition of A396835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396835.P4815901063942077404

`ogf((x+2x^4+x^5+x^6+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`
-/

namespace A396835.P4815901063942077404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, 2, 1, 1, 0, 1] [1, -1, -1, 1, 0, 0, -1, 1, 1, -1] n

end

end A396835.P4815901063942077404

namespace A396835

/-- `ogf((x+2x^4+x^5+x^6+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))` -/
def P4815901063942077404.Spec : Prop :=
  ∀ n, P4815901063942077404.a n = A396835 n

end A396835

/-! ## A396835.P7164218109678521147

`floor((6*n²-2*n+15+(-1)^n*(2*n-7))/24)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396835

/-- `floor((6*n²-2*n+15+(-1)^n*(2*n-7))/24)` -/
def P7164218109678521147.Spec : Prop :=
  ∀ n, P7164218109678521147.a n = A396835 n

theorem P7164218109678521147.correct : P7164218109678521147.Spec := by
  intro n
  simp only [A396835]

end A396835

/-! ## A396835.P14449569556838358782

`ceil(((n+floor(n/2))%Δ[n²]²)²/9)`
-/

namespace A396835.P14449569556838358782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.tmod ((n : ℤ) + ⌊(n : ℚ) / 2⌋) (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2) ^ 2 : ℚ) / 9⌉

end

end A396835.P14449569556838358782

namespace A396835

/-- `ceil(((n+floor(n/2))%Δ[n²]²)²/9)` -/
def P14449569556838358782.Spec : Prop :=
  ∀ n, P14449569556838358782.a n = A396835 n

end A396835

/-! ## A396835.P10708141566362124218

`ceil(A397108(n)/3)`
-/

namespace A396835.P10708141566362124218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A397108 n : ℚ) / 3⌉

end

end A396835.P10708141566362124218

namespace A396835

/-- `ceil(A397108(n)/3)` -/
def P10708141566362124218.Spec : Prop :=
  ∀ n, P10708141566362124218.a n = A396835 n

end A396835

/-! ## A396835.P6712501854339195583

`ceil((A032766(n)/3)²)`
-/

namespace A396835.P6712501854339195583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A032766 n : ℚ) / 3) ^ 2⌉

end

end A396835.P6712501854339195583

namespace A396835

/-- `ceil((A032766(n)/3)²)` -/
def P6712501854339195583.Spec : Prop :=
  ∀ n, P6712501854339195583.a n = A396835 n

end A396835

/-! ## A396835.P10734052984013240152

`ceil((n+A004526(n))²/9)`
-/

namespace A396835.P10734052984013240152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n : ℤ) + A004526 n) ^ 2 : ℚ) / 9⌉

end

end A396835.P10734052984013240152

namespace A396835

/-- `ceil((n+A004526(n))²/9)` -/
def P10734052984013240152.Spec : Prop :=
  ∀ n, P10734052984013240152.a n = A396835 n

end A396835

/-! ## A396835.P11901697676813687081

`ceil(A047225(n+1)*n/12)`
-/

namespace A396835.P11901697676813687081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A047225 (n + 1) * (n : ℤ) : ℚ) / 12⌉

end

end A396835.P11901697676813687081

namespace A396835

/-- `ceil(A047225(n+1)*n/12)` -/
def P11901697676813687081.Spec : Prop :=
  ∀ n, P11901697676813687081.a n = A396835 n

end A396835

/-! ## A396835.P11960459306252062865

`ceil((2*A008794(n)+n²)/6)`
-/

namespace A396835.P11960459306252062865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * A008794 n + (n ^ 2 : ℤ) : ℚ) / 6⌉

end

end A396835.P11960459306252062865

namespace A396835

/-- `ceil((2*A008794(n)+n²)/6)` -/
def P11960459306252062865.Spec : Prop :=
  ∀ n, P11960459306252062865.a n = A396835 n

end A396835

/-! ## A396835.P16758653668970471058

`A396834(n)+A354354(n)`
-/

namespace A396835.P16758653668970471058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396834 n + A354354 n

end

end A396835.P16758653668970471058

namespace A396835

/-- `A396834(n)+A354354(n)` -/
def P16758653668970471058.Spec : Prop :=
  ∀ n, P16758653668970471058.a n = A396835 n

end A396835

/-! ## A396835.P10104901635484034046

`A396834(n)+abs(A322796(n))`
-/

namespace A396835.P10104901635484034046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396834 n + |A322796 n|

end

end A396835.P10104901635484034046

namespace A396835

/-- `A396834(n)+abs(A322796(n))` -/
def P10104901635484034046.Spec : Prop :=
  ∀ n, P10104901635484034046.a n = A396835 n

end A396835

/-! ## A396835.P262963763489113340

`A036407(A032766(n))`
-/

namespace A396835.P262963763489113340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036407 (A032766 n).toNat

end

end A396835.P262963763489113340

namespace A396835

/-- `A036407(A032766(n))` -/
def P262963763489113340.Spec : Prop :=
  ∀ n, P262963763489113340.a n = A396835 n

end A396835

/-! ## A396835.P13967111398834060132

`A396834(n+2)-A215495(2*n)`
-/

namespace A396835.P13967111398834060132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396834 (n + 2) - A215495 (2 * n)

end

end A396835.P13967111398834060132

namespace A396835

/-- `A396834(n+2)-A215495(2*n)` -/
def P13967111398834060132.Spec : Prop :=
  ∀ n, P13967111398834060132.a n = A396835 n

end A396835

/-! ## A396835.P17168147163527916971

`ceil((A004526(3*n)/3)²)`
-/

namespace A396835.P17168147163527916971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A004526 (3 * n) : ℚ) / 3) ^ 2⌉

end

end A396835.P17168147163527916971

namespace A396835

/-- `ceil((A004526(3*n)/3)²)` -/
def P17168147163527916971.Spec : Prop :=
  ∀ n, P17168147163527916971.a n = A396835 n

end A396835

/-! ## A396835.P15830662900226169351

`A396834(n)+A322796(n²)`
-/

namespace A396835.P15830662900226169351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396834 n + A322796 (n ^ 2)

end

end A396835.P15830662900226169351

namespace A396835

/-- `A396834(n)+A322796(n²)` -/
def P15830662900226169351.Spec : Prop :=
  ∀ n, P15830662900226169351.a n = A396835 n

end A396835

/-!
# A396838: G.f. A(x) satisfies (n+1)^2 * a(n) = n*(n+2)/2 * [x^n] A(x)^2 for n > 1.

The programs for A396838, there is no canonical definition to state claims against.
-/

/-! ## A396838.P14122628933796577268

`A326848(A389894(n))*A389869(n)`
-/

namespace A396838.P14122628933796577268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326848 (A389894 n).toNat * A389869 n

end

end A396838.P14122628933796577268

/-!
# A396839: G.f. A(x) satisfies n*(n+2)/2 * a(n) = (n+1)^2 * [x^n] A(x)^(1/2) for n > 1.

The programs for A396839, there is no canonical definition to state claims against.
-/

/-! ## A396839.P5543621468461226753

`A139708(A078160(n+1)*A332024(n))`
-/

namespace A396839.P5543621468461226753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139708 (A078160 (n + 1) * A332024 n).toNat

end

end A396839.P5543621468461226753

/-!
# A396840: Triangle of numbers T(n,k) = H(n)/(H(k)*H(n-k)) read by rows as k = 0..n for row n >= 0, where H(n) = Product_{k=0..n} k^k is the hyperfactorial of n (A002109).

The programs for A396840, there is no canonical definition to state claims against.
-/

/-! ## A396840.P7087639660042255689

`A229213(A114176(n))`
-/

namespace A396840.P7087639660042255689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229213 (A114176 n).toNat

end

end A396840.P7087639660042255689

/-! ## A396840.P1666873453921204403

`A196064(A401871(n))`
-/

namespace A396840.P1666873453921204403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196064 (A401871 n).toNat

end

end A396840.P1666873453921204403

/-!
# A396841: a(n) = Sum_{k=0..n} H(n)/(H(k)*H(n-k)) for n >= 0, where H(n) = Product_{k=0..n} k^k is the hyperfactorial of n (A002109).

The programs for A396841, there is no canonical definition to state claims against.
-/

/-! ## A396841.P8343354204908306490

`A185036(Δ[A105476(n)])+A167010(n)`
-/

namespace A396841.P8343354204908306490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105476 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185036 (f1 (n + 1) - f1 n).toNat + A167010 n

end

end A396841.P8343354204908306490

/-!
# A396843: G.f. A(x) satisfies A( x*A(x) - 3*x*A(x)^2 ) = x^2.

The programs for A396843, there is no canonical definition to state claims against.
-/

/-! ## A396843.P3378924490573612380

`or(1, A002264(A390413(n)))`
-/

namespace A396843.P3378924490573612380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002264 (A390413 n).toNat)

end

end A396843.P3378924490573612380

/-!
# A396844: G.f. A(x) satisfies A( x*A(x) - 4*x*A(x)^2 ) = x^2.

The programs for A396844, there is no canonical definition to state claims against.
-/

/-! ## A396844.P7875820874189583454

`A390677(A233833(n))-A000217(n)`
-/

namespace A396844.P7875820874189583454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390677 (A233833 n).toNat - A000217 n

end

end A396844.P7875820874189583454

/-!
# A396852: Numbers k such that bigomega(k) > omega(k)^2.

The programs for A396852, there is no canonical definition to state claims against.
-/

/-! ## A396852.P12898364916261837897

`∩[A212164(n+1), A340656(n+1)]`
-/

namespace A396852.P12898364916261837897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340656 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396852.P12898364916261837897

/-! ## A396852.P11568401048238803832

`∩[A212165(n+1), A340656(n+1)]`
-/

namespace A396852.P11568401048238803832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340656 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396852.P11568401048238803832

/-! ## A396852.P6433047151071107366

`∩[A293243(n+1), A340656(n+1)]`
-/

namespace A396852.P6433047151071107366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340656 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396852.P6433047151071107366

/-! ## A396852.P4120952933423803195

`∩[A340656(n+1), A361204(n+1)]`
-/

namespace A396852.P4120952933423803195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340656 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396852.P4120952933423803195

/-! ## A396852.P15514939014448247766

`filter[A366160(n+2), A380440(#)]`
-/

namespace A396852.P15514939014448247766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366160 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380440 (f1 j).toNat = 1) n)

end

end A396852.P15514939014448247766

/-!
# A396853: Primes p such that both Mordell equations y^2 = x^3 + p and y^2 = x^3 - p have integer solutions.

The programs for A396853, there is no canonical definition to state claims against.
-/

/-! ## A396853.P5055285831096020519

`∩[A161681(n+1), A318932(n+1)]`
-/

namespace A396853.P5055285831096020519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318932 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396853.P5055285831096020519

/-! ## A396853.P15527971710471516117

`∩[A179164(n+1), A386341(n+1)]`
-/

namespace A396853.P15527971710471516117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386341 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396853.P15527971710471516117

/-!
# A396856: Union of primes and perfect powers.

The programs for A396856, there is no canonical definition to state claims against.
-/

/-! ## A396856.P8891420244455090768

`∪[A000040(n+1), ∑[A076412(n)]]`
-/

namespace A396856.P8891420244455090768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P8891420244455090768

/-! ## A396856.P9578295916301910614

`∪[∑[A076412(n)], A000961(n+1)]`
-/

namespace A396856.P9578295916301910614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A396856.P9578295916301910614

/-! ## A396856.P11244191795442768396

`∪[∑[A076412(n)], A246655(n+1)]`
-/

namespace A396856.P11244191795442768396
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A396856.P11244191795442768396

/-! ## A396856.P5777000247689576924

`∪[A001597(n+1), Δ[A007504(n)]]`
-/

namespace A396856.P5777000247689576924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P5777000247689576924

/-! ## A396856.P1519790126265988308

`∪[A000040(n+1), A001597(n+1)]`
-/

namespace A396856.P1519790126265988308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P1519790126265988308

/-! ## A396856.P15552186184075706580

`∪[A000961(n+1), A001597(n+1)]`
-/

namespace A396856.P15552186184075706580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P15552186184075706580

/-! ## A396856.P232149308313684893

`∪[A001597(n+1), A008578(n+1)]`
-/

namespace A396856.P232149308313684893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P232149308313684893

/-! ## A396856.P16127905371952624525

`∪[A001597(n+1), A050376(n+1)]`
-/

namespace A396856.P16127905371952624525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P16127905371952624525

/-! ## A396856.P1969086233272678582

`∪[A001597(n+1), A096165(n+1)]`
-/

namespace A396856.P1969086233272678582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096165 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P1969086233272678582

/-! ## A396856.P9926815493836872491

`∪[abs(A157985(n+1)), A000040(n+1)]`
-/

namespace A396856.P9926815493836872491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (n + 1)|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P9926815493836872491

/-! ## A396856.P8462205307240292154

`∪[abs(A157985(n+1)), A246655(n+1)]`
-/

namespace A396856.P8462205307240292154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (n + 1)|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396856.P8462205307240292154

/-! ## A396856.P18185949586600112654

`∪[∪[(n+1)², A076467(n+1)], A000040(n+1)]`
-/

namespace A396856.P18185949586600112654
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

end

end A396856.P18185949586600112654

/-! ## A396856.P11350533554344922023

`∪[∪[(n+1)², A076467(n+1)], A246655(n+1)]`
-/

namespace A396856.P11350533554344922023
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

end

end A396856.P11350533554344922023

/-! ## A396856.P15613993151498640752

`filter[A304449(n+1), A401791(#)]`
-/

namespace A396856.P15613993151498640752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401791 (f1 j).toNat = 1) n)

end

end A396856.P15613993151498640752

/-! ## A396856.P15242034374178527833

`comp[A106543(n+1)-1]+1`
-/

namespace A396856.P15242034374178527833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106543 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A396856.P15242034374178527833

/-!
# A396858: The number of n-colorings of the faces of the pyritohedron up to rotation and reflection.

The programs for A396858, the canonical program `A396858.P7139502328343253310` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396858 has offset 0).

The definition of A396858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A396858.P7139502328343253310

`(n^12+3*n^8+8*n²+8*n^4+4*n^6)/24`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396858

/-- `(n^12+3*n^8+8*n²+8*n^4+4*n^6)/24` -/
def P7139502328343253310.Spec : Prop :=
  ∀ n, P7139502328343253310.a n = (A396858 n : ℚ)

end A396858

/-!
# A396860: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where column k is the expansion of e.g.f. B(x)^k, where B(x) is the e.g.f. of A087961.

The programs for A396860, there is no canonical definition to state claims against.
-/

/-! ## A396860.P219260163496145817

`A045847(n)-val(A147258(n+1), 7)`
-/

namespace A396860.P219260163496145817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045847 n - (SequenceMachineLib.valuation (A147258 (n + 1)).toNat 7 : ℤ)

end

end A396860.P219260163496145817

/-! ## A396860.P16344236688229971893

`A220062(n)-A037910(A235606(n+1))`
-/

namespace A396860.P16344236688229971893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220062 n - A037910 (A235606 (n + 1)).toNat

end

end A396860.P16344236688229971893

/-! ## A396860.P437503694645794827

`A296067(n)*A205295(A205295(n+3))`
-/

namespace A396860.P437503694645794827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296067 n * A205295 (A205295 (n + 3)).toNat

end

end A396860.P437503694645794827

/-! ## A396860.P8079689781950753201

`ceil(A379168(n)/A103718(A384813(2*n)))`
-/

namespace A396860.P8079689781950753201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A379168 n : ℚ) / (A103718 (A384813 (2 * n)).toNat : ℚ)⌉

end

end A396860.P8079689781950753201

/-! ## A396860.P3060451837462183459

`ceil(A384690(n)/A103718(A384813(2*n)))`
-/

namespace A396860.P3060451837462183459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A384690 n : ℚ) / (A103718 (A384813 (2 * n)).toNat : ℚ)⌉

end

end A396860.P3060451837462183459

/-!
# A396863: Discriminants of real quadratic fields with nontrivial Pólya group.

The programs for A396863, there is no canonical definition to state claims against.
-/

/-! ## A396863.P14238611667834759479

`A035120(record[A001222((n+2)*(n+1))])`
-/

namespace A396863.P14238611667834759479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((n + 2) * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035120 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A396863.P14238611667834759479

/-! ## A396863.P11769708828187136219

`∩[A035120(n+1), A354235(n+1)]`
-/

namespace A396863.P11769708828187136219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396863.P11769708828187136219

/-! ## A396863.P4815118411815514152

`∩[A094619(n+1), A354235(n+1)]`
-/

namespace A396863.P4815118411815514152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396863.P4815118411815514152

/-! ## A396863.P1862501526089369595

`∩[A344408(n+1), A354235(n+1)]`
-/

namespace A396863.P1862501526089369595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344408 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396863.P1862501526089369595

/-!
# A396865: 2-rank of the Pólya group of real quadratic field with discriminant A003658(n), n >= 2.

The programs for A396865, there is no canonical definition to state claims against.
-/

/-! ## A396865.P17460065187411478964

`log2(A396866(2+n))`
-/

namespace A396865.P17460065187411478964
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A396866 (2 + n) : ℝ)

end

end A396865.P17460065187411478964

/-! ## A396865.P461267620681323339

`val(A396866(n+2), 2)`
-/

namespace A396865.P461267620681323339
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A396866 (n + 2)).toNat 2

end

end A396865.P461267620681323339

/-! ## A396865.P1814060982768230551

`A007814(A000265(n+1)*A396866(n+2))`
-/

namespace A396865.P1814060982768230551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000265 (n + 1) * A396866 (n + 2)).toNat

end

end A396865.P1814060982768230551

/-! ## A396865.P16864725739200938256

`A355523(A106856(n+1)*A396866(n+2))`
-/

namespace A396865.P16864725739200938256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355523 (A106856 (n + 1) * A396866 (n + 2)).toNat

end

end A396865.P16864725739200938256

/-! ## A396865.P4540764230516714033

`A355523(A106349(n+1)*A396866(n+2))`
-/

namespace A396865.P4540764230516714033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355523 (A106349 (n + 1) * A396866 (n + 2)).toNat

end

end A396865.P4540764230516714033

/-! ## A396865.P1321593256240235571

`A007814(A016945(n)*A396866(n+2))`
-/

namespace A396865.P1321593256240235571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A016945 n * A396866 (n + 2)).toNat

end

end A396865.P1321593256240235571

/-! ## A396865.P14365843843382038041

`A002262(A396866(n+2)+n*(n+3)/2)`
-/

namespace A396865.P14365843843382038041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.roundAway ((A396866 (n + 2) : ℚ) + (n * (n + 3) : ℚ) / 2)).toNat

end

end A396865.P14365843843382038041

/-! ## A396865.P6612850286223225734

`A297357(A093645(n+4))%A396866(n+2)`
-/

namespace A396865.P6612850286223225734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A297357 (A093645 (n + 4)).toNat) (A396866 (n + 2))

end

end A396865.P6612850286223225734

/-! ## A396865.P638514538420919450

`A000040(A124434(n+1))%A396866(n+2)`
-/

namespace A396865.P638514538420919450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A124434 (n + 1)).toNat) (A396866 (n + 2))

end

end A396865.P638514538420919450

/-! ## A396865.P10014748129645474943

`col(gcd(A235943(n), A396866(n+2)))`
-/

namespace A396865.P10014748129645474943
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.gcd (A235943 n) (A396866 (n + 2)))

end

end A396865.P10014748129645474943

/-! ## A396865.P16630651627727619015

`A242387(A050990(n+1))%A396866(n+2)`
-/

namespace A396865.P16630651627727619015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A242387 (A050990 (n + 1)).toNat) (A396866 (n + 2))

end

end A396865.P16630651627727619015

/-! ## A396865.P2305560686496245588

`A088357(n)%A396866(n+2)`
-/

namespace A396865.P2305560686496245588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088357 n) (A396866 (n + 2))

end

end A396865.P2305560686496245588

/-! ## A396865.P3364448900039186003

`A382226(2*(n+1))%A396866(n+2)`
-/

namespace A396865.P3364448900039186003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A382226 (2 * (n + 1))) (A396866 (n + 2))

end

end A396865.P3364448900039186003

/-!
# A396866: Order of the Pólya group of real quadratic field with discriminant A003658(n), n >= 2.

The programs for A396866, there is no canonical definition to state claims against.
-/

/-! ## A396866.P12140883251487989192

`2^A396865(n+2)`
-/

namespace A396866.P12140883251487989192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A396865 (n + 2) : ℤ)

end

end A396866.P12140883251487989192

/-! ## A396866.P6779100385174980078

`A000079(abs(abs(A396865(n+2)-2*n)-2*n))`
-/

namespace A396866.P6779100385174980078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 |(|A396865 (n + 2) - (2 * n : ℤ)| - (2 * n : ℤ))|.toNat

end

end A396866.P6779100385174980078

/-! ## A396866.P1088634183462355878

`A000689(abs(abs(A396865(n+2)-2*n)-2*n))`
-/

namespace A396866.P1088634183462355878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000689 |(|A396865 (n + 2) - (2 * n : ℤ)| - (2 * n : ℤ))|.toNat

end

end A396866.P1088634183462355878

/-! ## A396866.P14673288802261619421

`A008952(abs(abs(A396865(n+2)-2*n)-2*n))`
-/

namespace A396866.P14673288802261619421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 |(|A396865 (n + 2) - (2 * n : ℤ)| - (2 * n : ℤ))|.toNat

end

end A396866.P14673288802261619421

/-! ## A396866.P5151136483806546889

`A046523(C(A000040(n+1), A396865(n+2)))`
-/

namespace A396866.P5151136483806546889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (Nat.choose (A000040 (n + 1)).toNat (A396865 (n + 2)).toNat)

end

end A396866.P5151136483806546889

/-! ## A396866.P4136536731873260027

`A060778(C(A001359(n+1), A396865(n+2)))`
-/

namespace A396866.P4136536731873260027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060778 (Nat.choose (A001359 (n + 1)).toNat (A396865 (n + 2)).toNat)

end

end A396866.P4136536731873260027

/-! ## A396866.P16914605317422587816

`A001285(A161448(3*n+5)*A396865(n+2))`
-/

namespace A396866.P16914605317422587816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A161448 (3 * n + 5) * A396865 (n + 2)).toNat

end

end A396866.P16914605317422587816

/-!
# A396867: Least negated fundamental discriminant -D of imaginary quadratic fields such that omega(-D) = n, where omega = A001221.

The programs for A396867, there is no canonical definition to state claims against.
-/

/-! ## A396867.P1489926652472865235

`A000793(A352038(n+1)+A335865(n+1))`
-/

namespace A396867.P1489926652472865235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000793 (A352038 (n + 1) + A335865 (n + 1)).toNat

end

end A396867.P1489926652472865235

/-!
# A396868: Least fundamental discriminant D of real quadratic fields such that omega(D) = n, where omega = A001221.

The programs for A396868, there is no canonical definition to state claims against.
-/

/-! ## A396868.P5369907410132674699

`A145398(A098026(n+1))+A098026(n+1)`
-/

namespace A396868.P5369907410132674699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145398 (A098026 (n + 1)).toNat + A098026 (n + 1)

end

end A396868.P5369907410132674699

/-!
# A396869: a(n) = 4*q - floor(2*sqrt(q))^2, where q = A246655(n).

The programs for A396869, the canonical program `A396869.P953621750941673344` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396869 has offset 1).

The definition of A396869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 402 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A396869.P953621750941673344

`A053186(4*lt[∏{p}[n, n-#], n])`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A396869

/-- `A053186(4*lt[∏{p}[n, n-#], n])` -/
def P953621750941673344.Spec : Prop :=
  ∀ n, P953621750941673344.a n = A396869 (n + 1)

theorem P953621750941673344.correct : P953621750941673344.Spec := by
  intro n
  simp only [A396869, Nat.add_sub_cancel]

end A396869

/-!
# A396870: a(n) = 4*3^(2*n+1) - floor(2*3^(n+1/2))^2.

The programs for A396870, the canonical program `A396870.P11015378271159518528` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396870 has offset 0).

The definition of A396870 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*3^(2*n+1)-floor(2*3^(n+1/2))²` (program `A396870.P11015378271159518528`, by `A396870.P11015378271159518528.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A396870.P11015378271159518528

`4*3^(2*n+1)-floor(2*3^(n+1/2))²`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396870

/-- `4*3^(2*n+1)-floor(2*3^(n+1/2))²` -/
def P11015378271159518528.Spec : Prop :=
  ∀ n, P11015378271159518528.a n = A396870 n

theorem P11015378271159518528.correct : P11015378271159518528.Spec := by
  intro n
  simp only [A396870]

end A396870

/-! ## A396870.P3174884774211147205

`A120864(Δ[3^n])`
-/

namespace A396870.P3174884774211147205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120864 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A396870.P3174884774211147205

namespace A396870

/-- `A120864(Δ[3^n])` -/
def P3174884774211147205.Spec : Prop :=
  ∀ n, P3174884774211147205.a n = A396870 n

end A396870

/-!
# A396871: a(n) = 4*5^(2*n+1) - floor(2*5^(n+1/2))^2.

The programs for A396871, the canonical program `A396871.P10312368681915669094` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396871 has offset 0).

The definition of A396871 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*5^(2*n+1)-floor(2*5^(n+1/2))²` (program `A396871.P10312368681915669094`, by `A396871.P10312368681915669094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A396871.P10312368681915669094

`4*5^(2*n+1)-floor(2*5^(n+1/2))²`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396871

/-- `4*5^(2*n+1)-floor(2*5^(n+1/2))²` -/
def P10312368681915669094.Spec : Prop :=
  ∀ n, P10312368681915669094.a n = A396871 n

theorem P10312368681915669094.correct : P10312368681915669094.Spec := by
  intro n
  simp only [A396871]

end A396871

/-!
# A396872: a(n) = 4*7^(2*n+1) - floor(2*7^(n+1/2))^2.

The programs for A396872, the canonical program `A396872.P17686248699572515404` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396872 has offset 0).

The definition of A396872 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*7^(2*n+1)-floor(2*7^(n+1/2))²` (program `A396872.P17686248699572515404`, by `A396872.P17686248699572515404.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A396872.P17686248699572515404

`4*7^(2*n+1)-floor(2*7^(n+1/2))²`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396872

/-- `4*7^(2*n+1)-floor(2*7^(n+1/2))²` -/
def P17686248699572515404.Spec : Prop :=
  ∀ n, P17686248699572515404.a n = A396872 n

theorem P17686248699572515404.correct : P17686248699572515404.Spec := by
  intro n
  simp only [A396872]

end A396872

/-!
# A396873: Number of relations on an n-set whose minimum-deletion-to-transitivity equals three.

The programs for A396873, there is no canonical definition to state claims against.
-/

/-! ## A396873.P11658496699803611958

`A263764(A099752(n))`
-/

namespace A396873.P11658496699803611958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263764 (A099752 n).toNat

end

end A396873.P11658496699803611958

/-!
# A396876: Numbers m whose squarefree core equals the number of duplicated prime factors.

The programs for A396876, there is no canonical definition to state claims against.
-/

/-! ## A396876.P14520313021103310751

`eq[A007913(n+1), A046660(n+1)]+1`
-/

namespace A396876.P14520313021103310751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A396876.P14520313021103310751

/-! ## A396876.P9054579390802315286

`∪[A001248(n+1), A286586(A001850(n+4))]`
-/

namespace A396876.P9054579390802315286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286586 (A001850 (n + 4)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A396876.P9054579390802315286

/-!
# A396878: Primes p such that the concatenation of p-1 and p is prime.

The programs for A396878, there is no canonical definition to state claims against.
-/

/-! ## A396878.P3254123512664307066

`∩[A030457(n+1)+1, A000040(n+1)]`
-/

namespace A396878.P3254123512664307066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030457 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396878.P3254123512664307066

/-! ## A396878.P4279245756450879600

`record[A001414(A030457(n+1)+1)]`
-/

namespace A396878.P4279245756450879600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A030457 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A396878.P4279245756450879600

/-! ## A396878.P13895223710178684260

`record[A110560(A030457(n+1))]`
-/

namespace A396878.P13895223710178684260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 (A030457 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A396878.P13895223710178684260

/-! ## A396878.P3252851507831728598

`∩[A006093(n+1)+1, A004442(A030457(n+1))]`
-/

namespace A396878.P3252851507831728598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A030457 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396878.P3252851507831728598

/-! ## A396878.P4241865052684105568

`∩[A014692(n+1)+n, A004442(A030457(n+1))]`
-/

namespace A396878.P4241865052684105568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014692 (n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A030457 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396878.P4241865052684105568

/-! ## A396878.P9665621290984320662

`∩[n+1+A014689(n+1), A004442(A030457(n+1))]`
-/

namespace A396878.P9665621290984320662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A014689 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A030457 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396878.P9665621290984320662

/-! ## A396878.P14724399211127335040

`∩[A014688(n+1)-(n+1), A004442(A030457(n+1))]`
-/

namespace A396878.P14724399211127335040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) - (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A030457 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A396878.P14724399211127335040

/-!
# A396882: a(n) is the number of distinct triples of triangles chosen from n^2 unit triangles of a triangular grid up to rotation and reflection such that all three triangles lie in the same row parallel to a side of the grid.

The programs for A396882, the canonical program `A396882.P7799089476905894832` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396882 has offset 1).

The definition of A396882 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A396882.P12036401513087199255

`A396762(n+1)-A071239(n)`
-/

namespace A396882.P12036401513087199255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396762 (n + 1) - A071239 n

end

end A396882.P12036401513087199255

namespace A396882

/-- `A396762(n+1)-A071239(n)` -/
def P12036401513087199255.Spec : Prop :=
  ∀ n, P12036401513087199255.a n = A396882 (n + 1)

end A396882

/-! ## A396882.P7799089476905894832

`(A396285(n+1)-A112742(n))/2`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A396882

/-- `(A396285(n+1)-A112742(n))/2` -/
def P7799089476905894832.Spec : Prop :=
  ∀ n, P7799089476905894832.a n = (A396882 (n + 1) : ℚ)

end A396882

/-!
# A396885: Number of unlabeled minimally 6-rigid graphs on n vertices.

The programs for A396885, there is no canonical definition to state claims against.
-/

/-! ## A396885.P12627811069053582128

`A049988(A000108(n)*A184953(n))`
-/

namespace A396885.P12627811069053582128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049988 (A000108 n * A184953 n).toNat

end

end A396885.P12627811069053582128

/-!
# A396886: Number of unlabeled minimally 7-rigid graphs on n vertices.

The programs for A396886, there is no canonical definition to state claims against.
-/

/-! ## A396886.P9306318860584412908

`A005185(xor(3, A048143(n)))`
-/

namespace A396886.P9306318860584412908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (Int.xor 3 (A048143 n)).toNat

end

end A396886.P9306318860584412908

/-!
# A396887: a(n) = (n-3)*a(n-1) + (n-1)*a(n-3); a(0) = 0, a(1) = 0, a(2) = 1.

The programs for A396887, the canonical program `A396887.P14464114701607586535` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396887 has offset 0).

The definition of A396887 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-3)*a(n-1)+(n-1)*a(n-3)` (program `A396887.P14464114701607586535`, by `A396887.P14464114701607586535.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A396887.P14464114701607586535

`(n-3)*a(n-1)+(n-1)*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A396887

/-- `(n-3)*a(n-1)+(n-1)*a(n-3)` -/
def P14464114701607586535.Spec : Prop :=
  ∀ n, P14464114701607586535.a n = A396887 n

theorem P14464114701607586535.correct : P14464114701607586535.Spec := by
  intro n
  simp only [A396887]

end A396887

/-!
# A396889: Number of polynomials f(x) of degree <= n with f(0) = 1 and coefficients in {0, 1, ..., n} such that f(k) is prime for all k = 1, 2, ..., n.

The programs for A396889, there is no canonical definition to state claims against.
-/

/-! ## A396889.P2608599742897847681

`A206772(A002360(n))`
-/

namespace A396889.P2608599742897847681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206772 (A002360 n).toNat

end

end A396889.P2608599742897847681

/-! ## A396889.P8012093952604047418

`∑[A354933(∏[A092261(n+1)+1]/2)]`
-/

namespace A396889.P8012093952604047418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092261 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354933 (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396889.P8012093952604047418

/-!
# A396890: Convolution of A000290 and A000219.

The programs for A396890, there is no canonical definition to state claims against.
-/

/-! ## A396890.P15379139317781663228

`∑[A005843(A360489(n))]-A360489(n)`
-/

namespace A396890.P15379139317781663228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A360489 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A360489 n

end

end A396890.P15379139317781663228

/-! ## A396890.P2440080702351876733

`A005843(∑[A360489(n)])-A360489(n)`
-/

namespace A396890.P2440080702351876733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A360489 n

end

end A396890.P2440080702351876733

/-! ## A396890.P5861483611458002840

`A129132(A045623(n)^A072170(n))`
-/

namespace A396890.P5861483611458002840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129132 (SequenceMachineLib.roundAway ((A045623 n : ℚ) ^ (A072170 n : ℤ))).toNat

end

end A396890.P5861483611458002840

/-!
# A396891: Convolution of A001157 and A000219.

The programs for A396891, there is no canonical definition to state claims against.
-/

/-! ## A396891.P14799663740629020724

`n*A000219(n)`
-/

namespace A396891.P14799663740629020724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000219 n

end

end A396891.P14799663740629020724

/-! ## A396891.P13395126946658118375

`n*(∑[A191659(n)]+1-A191659(n))`
-/

namespace A396891.P13395126946658118375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191659 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j + (1 - A191659 n))

end

end A396891.P13395126946658118375

/-! ## A396891.P8199414754450969944

`n*(A091360(n+1)-(A191659(n)+A091360(n)))`
-/

namespace A396891.P8199414754450969944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A091360 (n + 1) - (A191659 n + A091360 n))

end

end A396891.P8199414754450969944

/-! ## A396891.P15844720497150066281

`n*(A277963(n+1)+A277963(n)-A191659(n))`
-/

namespace A396891.P15844720497150066281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A277963 (n + 1) + (A277963 n - A191659 n))

end

end A396891.P15844720497150066281

/-! ## A396891.P18296420116452268636

`n*(A309267(n+1)+A091360(n)-A091360(n+1))`
-/

namespace A396891.P18296420116452268636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A309267 (n + 1) + (A091360 n - A091360 (n + 1)))

end

end A396891.P18296420116452268636

/-! ## A396891.P17127628429710263877

`n*sqrt(A383354(n))`
-/

namespace A396891.P17127628429710263877
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) * Real.sqrt (A383354 n : ℝ)

end

end A396891.P17127628429710263877

/-! ## A396891.P9179135100828933375

`n*(A000712(n)+A116600(n)-A011782(n))`
-/

namespace A396891.P9179135100828933375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000712 n + (A116600 n - A011782 n))

end

end A396891.P9179135100828933375

/-! ## A396891.P16239838298848244448

`A242642(A179865(1+n))*n`
-/

namespace A396891.P16239838298848244448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242642 (A179865 (1 + n)).toNat * (n : ℤ)

end

end A396891.P16239838298848244448

/-! ## A396891.P12982400593344744776

`n*A242642(A000007(n)+∑[n])`
-/

namespace A396891.P12982400593344744776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A242642 (A000007 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A396891.P12982400593344744776

/-! ## A396891.P16274678781261547583

`n*A242642(or(∑[n], A000007(n)))`
-/

namespace A396891.P16274678781261547583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A242642 (Int.lor ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A000007 n)).toNat

end

end A396891.P16274678781261547583

/-! ## A396891.P9133322360895334598

`n*A242642(A028310(∑[n]))`
-/

namespace A396891.P9133322360895334598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A242642 (A028310 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A396891.P9133322360895334598

/-! ## A396891.P17068498442631880022

`n*A257673(A238531(n+1)-1)`
-/

namespace A396891.P17068498442631880022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A257673 (A238531 (n + 1) - 1).toNat

end

end A396891.P17068498442631880022

/-! ## A396891.P13358585481441506693

`n*A255961(A165157(2*n+1))`
-/

namespace A396891.P13358585481441506693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A255961 (A165157 (2 * n + 1)).toNat

end

end A396891.P13358585481441506693

/-!
# A396892: Number of unlabeled maximal 5-degenerate graphs on n vertices.

The programs for A396892, there is no canonical definition to state claims against.
-/

/-! ## A396892.P5707593310771154040

`A392919(A026938(n))`
-/

namespace A396892.P5707593310771154040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392919 (A026938 n).toNat

end

end A396892.P5707593310771154040

/-! ## A396892.P6581712288778432264

`A268289(A385763(n))`
-/

namespace A396892.P6581712288778432264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268289 (A385763 n).toNat

end

end A396892.P6581712288778432264

/-!
# A396893: Number of unlabeled maximal 6-degenerate graphs on n vertices.

The programs for A396893, there is no canonical definition to state claims against.
-/

/-! ## A396893.P6989469834477554351

`A364062(A092203(n))`
-/

namespace A396893.P6989469834477554351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364062 (A092203 n).toNat

end

end A396893.P6989469834477554351

/-!
# A396894: Number of unlabeled maximal 7-degenerate graphs on n vertices.

The programs for A396894, there is no canonical definition to state claims against.
-/

/-! ## A396894.P17336547833108450782

`A277911(∑[A234309(n+4)]!)`
-/

namespace A396894.P17336547833108450782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234309 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277911 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A396894.P17336547833108450782

/-! ## A396894.P15748193581550712647

`A364929(A010554((n-1)^n+1))`
-/

namespace A396894.P15748193581550712647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364929 (A010554 (((n : ℤ) - 1) ^ n + 1).toNat).toNat

end

end A396894.P15748193581550712647

/-!
# A396895: a(n) = 4*p - floor(2*sqrt(p))^2, where p = prime(n).

The programs for A396895, the canonical program `A396895.P7912046450592316273` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A396895 has offset 1).

The definition of A396895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9891 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A396895.P7912046450592316273

`A396869(A027883(1+n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A396895

/-- `A396869(A027883(1+n))` -/
def P7912046450592316273.Spec : Prop :=
  ∀ n, P7912046450592316273.a n = A396895 (n + 1)

theorem P7912046450592316273.correct : P7912046450592316273.Spec := by
  intro n
  simp only [A396895, Nat.add_sub_cancel]

end A396895

/-! ## A396895.P7976408995323679587

`A053186(A001749(1+n))`
-/

namespace A396895.P7976408995323679587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A001749 (1 + n)).toNat

end

end A396895.P7976408995323679587

namespace A396895

/-- `A053186(A001749(1+n))` -/
def P7976408995323679587.Spec : Prop :=
  ∀ n, P7976408995323679587.a n = A396895 (n + 1)

end A396895

/-! ## A396895.P10144164477056838794

`A071797(A001749(n+1))`
-/

namespace A396895.P10144164477056838794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071797 (A001749 (n + 1)).toNat

end

end A396895.P10144164477056838794

namespace A396895

/-- `A071797(A001749(n+1))` -/
def P10144164477056838794.Spec : Prop :=
  ∀ n, P10144164477056838794.a n = A396895 (n + 1)

end A396895

/-!
# A396897: a(n) = n divided by the largest ratio of consecutive divisors of n.

The programs for A396897, there is no canonical definition to state claims against.
-/

/-! ## A396897.P5588149701536219710

`A332294(A262524(n+1))`
-/

namespace A396897.P5588149701536219710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332294 (A262524 (n + 1)).toNat

end

end A396897.P5588149701536219710

/-! ## A396897.P12393600732807611097

`A151702(A034729(n+2))`
-/

namespace A396897.P12393600732807611097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151702 (A034729 (n + 2)).toNat

end

end A396897.P12393600732807611097

/-! ## A396897.P8110350147311361183

`A101296(n+2)-A011655(A282106(n))`
-/

namespace A396897.P8110350147311361183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101296 (n + 2) - A011655 (A282106 n).toNat

end

end A396897.P8110350147311361183

/-! ## A396897.P14022988223068181018

`A002024(A001065(n+2)%A235818(3*n+2))`
-/

namespace A396897.P14022988223068181018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (Int.tmod (A001065 (n + 2)) (A235818 (3 * n + 2))).toNat

end

end A396897.P14022988223068181018

/-! ## A396897.P7459284945036138568

`A091220(A115123(n+2))`
-/

namespace A396897.P7459284945036138568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091220 (A115123 (n + 2)).toNat

end

end A396897.P7459284945036138568

/-!
# A396898: Indices k such that prime(k) + 2*prime(k+1) is prime.

The programs for A396898, there is no canonical definition to state claims against.
-/

/-! ## A396898.P6798206685216364285

`eq[1, A114236(n+3)]+2`
-/

namespace A396898.P6798206685216364285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114236 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A396898.P6798206685216364285

/-! ## A396898.P12460666308893498736

`A000720(A175914(1+n))`
-/

namespace A396898.P12460666308893498736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A175914 (1 + n)).toNat

end

end A396898.P12460666308893498736

/-! ## A396898.P11694159093837468712

`A061395(2*A175914(n+1))`
-/

namespace A396898.P11694159093837468712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A175914 (n + 1)).toNat

end

end A396898.P11694159093837468712

/-! ## A396898.P985978460094410437

`A344616(A175914(n+1))`
-/

namespace A396898.P985978460094410437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A175914 (n + 1)).toNat

end

end A396898.P985978460094410437

/-! ## A396898.P16715371088422176873

`A316524(A175914(n+1))`
-/

namespace A396898.P16715371088422176873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (A175914 (n + 1)).toNat

end

end A396898.P16715371088422176873

/-! ## A396898.P11037041701857942429

`A056239(A175914(n+1))`
-/

namespace A396898.P11037041701857942429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A175914 (n + 1)).toNat

end

end A396898.P11037041701857942429

/-! ## A396898.P12831533679900114172

`A204892(A175914(n+1)-2)`
-/

namespace A396898.P12831533679900114172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A175914 (n + 1) - 2).toNat

end

end A396898.P12831533679900114172

/-! ## A396898.P17646319410888245367

`A156061(2*A175914(n+1))`
-/

namespace A396898.P17646319410888245367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156061 (2 * A175914 (n + 1)).toNat

end

end A396898.P17646319410888245367

