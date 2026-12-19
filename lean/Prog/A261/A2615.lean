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
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A261500: Number of necklaces with n white beads and 6*n black beads.

The programs for A261500, there is no canonical definition to state claims against.
-/

/-! ## A261500.P2003131010626181515

`∑{d}[round(sqrt(n²+1)), A346581(#)]`
-/

namespace A261500.P2003131010626181515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A346581 d

end

end A261500.P2003131010626181515

/-! ## A261500.P3291508093133034943

`A261494(eq[6, A025581(n)])`
-/

namespace A261500.P3291508093133034943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261500.P3291508093133034943

/-!
# A261501: Number of necklaces with n white beads and 7*n black beads.

The programs for A261501, there is no canonical definition to state claims against.
-/

/-! ## A261501.P13043365970996577620

`∑{d}[round(sqrt(n²+1)), A346582(#)]`
-/

namespace A261501.P13043365970996577620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A346582 d

end

end A261501.P13043365970996577620

/-! ## A261501.P16634800985671498672

`A261494(eq[5, row(n)-2-col(n)])`
-/

namespace A261501.P16634800985671498672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - 2 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261501.P16634800985671498672

/-!
# A261502: Number of necklaces with n white beads and 8*n black beads.

The programs for A261502, there is no canonical definition to state claims against.
-/

/-! ## A261502.P10378439141083458553

`A261494(eq[6, A264391(n)])`
-/

namespace A261502.P10378439141083458553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261502.P10378439141083458553

/-!
# A261503: Number of necklaces with n white beads and 9*n black beads.

The programs for A261503, there is no canonical definition to state claims against.
-/

/-! ## A261503.P15821952017483241471

`A261494(eq[9, A025581(n)])`
-/

namespace A261503.P15821952017483241471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261503.P15821952017483241471

/-!
# A261504: Number of necklaces with n white beads and 10*n black beads.

The programs for A261504, there is no canonical definition to state claims against.
-/

/-! ## A261504.P14725785807097339821

`A261494(eq[10, A025581(n)])`
-/

namespace A261504.P14725785807097339821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261494 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261504.P14725785807097339821

/-!
# A261505: Numerator of Product_{k=1..n} (2k/(2k+1))^((-1)^A000120(k)).

The programs for A261505, there is no canonical definition to state claims against.
-/

/-! ## A261505.P5490544370468551450

`∏[gcd(A237417(n+1), A338611(n+4))]`
-/

namespace A261505.P5490544370468551450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A237417 (n + 1)) (A338611 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A261505.P5490544370468551450

/-! ## A261505.P5824123646611560393

`∏[A001227(A055482(n+1)²)]`
-/

namespace A261505.P5824123646611560393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A055482 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A261505.P5824123646611560393

/-!
# A261512: Largest n-digit lucky number.

The programs for A261512, there is no canonical definition to state claims against.
-/

/-! ## A261512.P15665972619570543363

`A000959(A055723(n+1))`
-/

namespace A261512.P15665972619570543363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (A055723 (n + 1)).toNat

end

end A261512.P15665972619570543363

/-! ## A261512.P15258834823244989532

`A138825(n+2)-A348242(A181814(n+1))`
-/

namespace A261512.P15258834823244989532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138825 (n + 2) - A348242 (A181814 (n + 1)).toNat

end

end A261512.P15258834823244989532

/-!
# A261514: Indices of Mersenne numbers (A000225) of the form x^2 + xy + y^2.

The programs for A261514, there is no canonical definition to state claims against.
-/

/-! ## A261514.P4759854613279825938

`∪[n^17, A215798(n+1)]`
-/

namespace A261514.P4759854613279825938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A261514.P4759854613279825938

/-! ## A261514.P6029203932948535153

`record[A175676(A215798(1+n))]`
-/

namespace A261514.P6029203932948535153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175676 (A215798 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261514.P6029203932948535153

/-!
# A261515: Primes of the form p(q) + p(r) with q and r both prime, where p(.) is the partition function given by A000041.

The programs for A261515, there is no canonical definition to state claims against.
-/

/-! ## A261515.P3007404156198336649

`p?[A141459(n)*A314193(n)]`
-/

namespace A261515.P3007404156198336649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141459 n * A314193 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261515.P3007404156198336649

/-! ## A261515.P6779215622797264961

`p?[A176289(n)*A314193(n)]`
-/

namespace A261515.P6779215622797264961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176289 n * A314193 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261515.P6779215622797264961

/-!
# A261516: Number of perfect rhythmic tilings of [0,3n-1] with triples.

The programs for A261516, there is no canonical definition to state claims against.
-/

/-! ## A261516.P9573381167924293797

`and(A005321(n), A200370(2^n))`
-/

namespace A261516.P9573381167924293797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005321 n) (A200370 (2 ^ n))

end

end A261516.P9573381167924293797

/-! ## A261516.P13428923629790673166

`and(A200370(2^n), A332748(n))`
-/

namespace A261516.P13428923629790673166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A200370 (2 ^ n)) (A332748 n)

end

end A261516.P13428923629790673166

/-! ## A261516.P1534696585508916627

`and(A261994(n), A332762(∑[n+2]-1))`
-/

namespace A261516.P1534696585508916627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A261994 n) (A332762 (∑ j ∈ Finset.range (n + 1), f1 j - 1))

end

end A261516.P1534696585508916627

/-! ## A261516.P15017195332169199420

`A029851(n)%A020986(A279560(n))`
-/

namespace A261516.P15017195332169199420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029851 n) (A020986 (A279560 n).toNat)

end

end A261516.P15017195332169199420

/-! ## A261516.P16165448386394641041

`and(A001867(n), A200370(A000079(n)))`
-/

namespace A261516.P16165448386394641041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001867 n) (A200370 (A000079 n).toNat)

end

end A261516.P16165448386394641041

/-!
# A261518: a(n+1) = prime(n + a(n)) - prime(n), a(1) = 1.

The programs for A261518, the canonical program `A261518.P12902224163147285735` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261518 has offset 1).

The definition of A261518 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A261518.P12902224163147285735

`A000040(n+a(n-1))-A000040(n)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A261518

/-- `A000040(n+a(n-1))-A000040(n)` -/
def P12902224163147285735.Spec : Prop :=
  ∀ n, P12902224163147285735.a n = A261518 (n + 1)

theorem P12902224163147285735.correct : P12902224163147285735.Spec := by
  intro n
  simp only [A261518, Nat.add_sub_cancel]

end A261518

/-! ## A261518.P15161846847800939000

`A006093(a(n-1)+n)-A006093(n)` with `a(0)=1`
-/

namespace A261518.P15161846847800939000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006093 (a (n - 1) + (n : ℤ)).toNat - A006093 n

end

end A261518.P15161846847800939000

namespace A261518

/-- `A006093(a(n-1)+n)-A006093(n)` -/
def P15161846847800939000.Spec : Prop :=
  ∀ n, P15161846847800939000.a n = A261518 (n + 1)

end A261518

/-! ## A261518.P12631794643983156922

`A008864(a(n-1)+n)-A028815(n)` with `a(0)=1`
-/

namespace A261518.P12631794643983156922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008864 (a (n - 1) + (n : ℤ)).toNat - A028815 n

end

end A261518.P12631794643983156922

namespace A261518

/-- `A008864(a(n-1)+n)-A028815(n)` -/
def P12631794643983156922.Spec : Prop :=
  ∀ n, P12631794643983156922.a n = A261518 (n + 1)

end A261518

/-! ## A261518.P16316987514893864905

`A028815(a(n-1)+n)-A028815(n)` with `a(0)=1`
-/

namespace A261518.P16316987514893864905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028815 (a (n - 1) + (n : ℤ)).toNat - A028815 n

end

end A261518.P16316987514893864905

namespace A261518

/-- `A028815(a(n-1)+n)-A028815(n)` -/
def P16316987514893864905.Spec : Prop :=
  ∀ n, P16316987514893864905.a n = A261518 (n + 1)

end A261518

/-!
# A261519: Expansion of Product_{k>=1} ((1+x^k)/(1-x^k))^(2^k).

The programs for A261519, there is no canonical definition to state claims against.
-/

/-! ## A261519.P10161758108956643630

`∑{#}[n, A304962(#)*A304962(n-#)]`
-/

namespace A261519.P10161758108956643630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A304962 k * A304962 (n - k)

end

end A261519.P10161758108956643630

/-! ## A261519.P10490172282002558390

`A328709(2^n)`
-/

namespace A261519.P10490172282002558390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328709 (2 ^ n)

end

end A261519.P10490172282002558390

/-! ## A261519.P10117895219457507964

`record[A328709(A122111(n+1))]`
-/

namespace A261519.P10117895219457507964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328709 (A122111 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261519.P10117895219457507964

/-!
# A261520: Expansion of Product_{k>=1} ((1+x^k)/(1-x^k))^(3^k).

The programs for A261520, there is no canonical definition to state claims against.
-/

/-! ## A261520.P2413930911893619053

`A328709(3^n)`
-/

namespace A261520.P2413930911893619053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328709 (3 ^ n)

end

end A261520.P2413930911893619053

/-!
# A261521: a(n) = n^2 + 2*n + 29.

The programs for A261521, the canonical program `A261521.P3567981329095668901` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261521 has offset 0).

The definition of A261521 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+2*n+29` (program `A261521.P3567981329095668901`, by `A261521.P3567981329095668901.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A261521.P3567981329095668901

`n²+2*n+29`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261521

/-- `n²+2*n+29` -/
def P3567981329095668901.Spec : Prop :=
  ∀ n, (P3567981329095668901.a n : ℤ) = A261521 n

theorem P3567981329095668901.correct : P3567981329095668901.Spec := by
  intro n
  simp only [A261521]

end A261521

/-! ## A261521.P4256401065726698637

`ogf((29-55x+28x^2)/(1-3x+3x^2-x^3))`
-/

namespace A261521.P4256401065726698637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [29, -55, 28] [1, -3, 3, -1] n

end

end A261521.P4256401065726698637

namespace A261521

/-- `ogf((29-55x+28x^2)/(1-3x+3x^2-x^3))` -/
def P4256401065726698637.Spec : Prop :=
  ∀ n, P4256401065726698637.a n = A261521 n

/-- Found by the tactic `generating_function`. -/
theorem P4256401065726698637.correct : P4256401065726698637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A261521, Nat.add_sub_cancel, A261521.P4256401065726698637.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A261521

/-! ## A261521.P17002063788311587972

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=29, a(1)=32, a(2)=37`
-/

namespace A261521.P17002063788311587972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [29, 32, 37] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A261521.P17002063788311587972

namespace A261521

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P17002063788311587972.Spec : Prop :=
  ∀ n, P17002063788311587972.a n = A261521 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17002063788311587972.correct : P17002063788311587972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A261521, Nat.add_sub_cancel, A261521.P17002063788311587972.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A261521, Nat.add_sub_cancel, A261521.P17002063788311587972.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A261521

/-! ## A261521.P8293985911194915320

`a(n-1)+A005408(n)` with `a(0)=29`
-/

namespace A261521.P8293985911194915320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [29] fun n a =>
  a (n - 1) + A005408 n

end

end A261521.P8293985911194915320

namespace A261521

/-- `a(n-1)+A005408(n)` -/
def P8293985911194915320.Spec : Prop :=
  ∀ n, P8293985911194915320.a n = A261521 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8293985911194915320.correct : P8293985911194915320.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A261521, Nat.add_sub_cancel, A261521.P8293985911194915320.a, A261521.P3567981329095668901.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A261521, Nat.add_sub_cancel, A261521.P8293985911194915320.a, A261521.P3567981329095668901.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A261521

/-! ## A261521.P10832749587445104901

`record[(1-n)²+28]`
-/

namespace A261521.P10832749587445104901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + 28

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261521.P10832749587445104901

namespace A261521

/-- `record[(1-n)²+28]` -/
def P10832749587445104901.Spec : Prop :=
  ∀ n, P10832749587445104901.a n = A261521 n

end A261521

/-! ## A261521.P2666160537589803326

`xor(2, (n+1)²+30)`
-/

namespace A261521.P2666160537589803326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 ((n + 1) ^ 2 + 30)

end

end A261521.P2666160537589803326

namespace A261521

/-- `xor(2, (n+1)²+30)` -/
def P2666160537589803326.Spec : Prop :=
  ∀ n, (P2666160537589803326.a n : ℤ) = A261521 n

end A261521

/-! ## A261521.P9944124053444237058

`∑[a(n-1)+2]` with `a(0)=29, a(1)=3`
-/

namespace A261521.P9944124053444237058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [29, 3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261521.P9944124053444237058

namespace A261521

/-- `∑[a(n-1)+2]` -/
def P9944124053444237058.Spec : Prop :=
  ∀ n, (P9944124053444237058.a n : ℤ) = A261521 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9944124053444237058.correct : P9944124053444237058.Spec := by
  sequence_tactic Tactics.keepers_merged [A261521] [A261521.P9944124053444237058.f1, A261521.P9944124053444237058.a, A261521.P3567981329095668901.a] []

end A261521

/-! ## A261521.P10382268138147761486

`a(n-1)+2*n+1` with `a(0)=29`
-/

namespace A261521.P10382268138147761486
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [29] fun n a =>
  a (n - 1) + (2 * n + 1)

end

end A261521.P10382268138147761486

namespace A261521

/-- `a(n-1)+2*n+1` -/
def P10382268138147761486.Spec : Prop :=
  ∀ n, (P10382268138147761486.a n : ℤ) = A261521 n

/-- Found by the tactic `induction_first_order`. -/
theorem P10382268138147761486.correct : P10382268138147761486.Spec := by
  intro n
  induction n with
  | zero => simp [A261521, A261521.P10382268138147761486.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A261521, Nat.add_sub_cancel, A261521.P10382268138147761486.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A261521

/-! ## A261521.P13433568874156544741

`a(n-1)+n+1+n` with `a(0)=29`
-/

namespace A261521.P13433568874156544741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [29] fun n a =>
  a (n - 1) + (n + 1) + n

end

end A261521.P13433568874156544741

namespace A261521

/-- `a(n-1)+n+1+n` -/
def P13433568874156544741.Spec : Prop :=
  ∀ n, (P13433568874156544741.a n : ℤ) = A261521 n

/-- Found by the tactic `induction_first_order`. -/
theorem P13433568874156544741.correct : P13433568874156544741.Spec := by
  intro n
  induction n with
  | zero => simp [A261521, A261521.P13433568874156544741.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A261521, Nat.add_sub_cancel, A261521.P13433568874156544741.a, A261521.P3567981329095668901.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A261521

/-! ## A261521.P6378062274284461586

`Δ[A000330(n)+28*n]`
-/

namespace A261521.P6378062274284461586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n + (28 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A261521.P6378062274284461586

namespace A261521

/-- `Δ[A000330(n)+28*n]` -/
def P6378062274284461586.Spec : Prop :=
  ∀ n, P6378062274284461586.a n = A261521 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6378062274284461586.correct : P6378062274284461586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261521] [A261521.P6378062274284461586.f1, A261521.P6378062274284461586.a, A261521.P3567981329095668901.a] [A000330, A000330.P6574240937923917945.a]

end A261521

/-! ## A261521.P13576758777090663838

`Δ[A139608(n)+A056520(n)]`
-/

namespace A261521.P13576758777090663838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139608 n + A056520 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A261521.P13576758777090663838

namespace A261521

/-- `Δ[A139608(n)+A056520(n)]` -/
def P13576758777090663838.Spec : Prop :=
  ∀ n, P13576758777090663838.a n = A261521 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13576758777090663838.correct : P13576758777090663838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261521] [A261521.P13576758777090663838.f1, A261521.P13576758777090663838.a, A261521.P3567981329095668901.a] [A056520, A056520.P3004024428345388052.a, A139608, A139608.P8254575958050881308.a]

end A261521

/-! ## A261521.P12229300130169527334

`∑[A061008(A000040(a(n-1)))]` with `a(0)=29, a(1)=3`
-/

namespace A261521.P12229300130169527334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [29, 3] fun n f1 =>
  A061008 (A000040 (f1 (n - 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261521.P12229300130169527334

namespace A261521

/-- `∑[A061008(A000040(a(n-1)))]` -/
def P12229300130169527334.Spec : Prop :=
  ∀ n, P12229300130169527334.a n = A261521 n

end A261521

/-! ## A261521.P14964593233380358736

`A004443(A114964(n+1))`
-/

namespace A261521.P14964593233380358736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004443 (A114964 (n + 1)).toNat

end

end A261521.P14964593233380358736

namespace A261521

/-- `A004443(A114964(n+1))` -/
def P14964593233380358736.Spec : Prop :=
  ∀ n, P14964593233380358736.a n = A261521 n

end A261521

/-!
# A261522: Positive integers k such that x^2 - 23xy + y^2 + k = 0 has integer solutions.

The programs for A261522, there is no canonical definition to state claims against.
-/

/-! ## A261522.P7269630282943249502

`A238245(n+1)+A084558(A092184(n)+1)`
-/

namespace A261522.P7269630282943249502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238245 (n + 1) + A084558 (A092184 n + 1).toNat

end

end A261522.P7269630282943249502

/-! ## A261522.P2254590036561228230

`A238245(n+1)+A084558(A197550(n+1))`
-/

namespace A261522.P2254590036561228230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238245 (n + 1) + A084558 (A197550 (n + 1)).toNat

end

end A261522.P2254590036561228230

/-!
# A261523: a(n) = prime(n+1)! / (prime(n+1) - prime(n))!.

The programs for A261523, the canonical program `A261523.P4523387212413988190` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261523 has offset 1).

The definition of A261523 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A261523.P4523387212413988190

`A058077(n+1)*A039716(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A261523

/-- `A058077(n+1)*A039716(n+1)` -/
def P4523387212413988190.Spec : Prop :=
  ∀ n, P4523387212413988190.a n = A261523 (n + 1)

theorem P4523387212413988190.correct : P4523387212413988190.Spec := by
  intro n
  simp only [A261523, Nat.add_sub_cancel]

end A261523

/-! ## A261523.P12713041352607206386

`A000040(n+2)!/(A000040(n+2)-A000040(n+1))!`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A261523.P12713041352607206386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A000040 (n + 2)).toNat : ℚ) / (Nat.factorial (A000040 (n + 2) - A000040 (n + 1)).toNat : ℚ)

end

end A261523.P12713041352607206386

namespace A261523

/-- `A000040(n+2)!/(A000040(n+2)-A000040(n+1))!` -/
def P12713041352607206386.Spec : Prop :=
  ∀ n, P12713041352607206386.a n = (A261523 (n + 1) : ℚ)

end A261523

/-!
# A261524: Odd numbers n such that degree(gcd( 1 + x^n, 1 + (1+x)^n )) > 1, where the polynomials are over GF(2).

The programs for A261524, there is no canonical definition to state claims against.
-/

/-! ## A261524.P2879120873604440824

`A261871(n+1)-A261488(A038234(n))`
-/

namespace A261524.P2879120873604440824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261871 (n + 1) - A261488 (A038234 n).toNat

end

end A261524.P2879120873604440824

/-! ## A261524.P6343974320626148056

`A261871(n+1)+A002448(A161409(2*(n+2)))`
-/

namespace A261524.P6343974320626148056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261871 (n + 1) + A002448 (A161409 (2 * (n + 2))).toNat

end

end A261524.P6343974320626148056

/-!
# A261525: a(n) = smallest m such that A031131(m) = 2*n.

The programs for A261525, there is no canonical definition to state claims against.
-/

/-! ## A261525.P11963646257785417637

`fo[A052288(n+1)-2]+2`
-/

namespace A261525.P11963646257785417637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052288 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A261525.P11963646257785417637

/-! ## A261525.P13006413643235366219

`A000720(A144103(2+n))`
-/

namespace A261525.P13006413643235366219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A144103 (2 + n)).toNat

end

end A261525.P13006413643235366219

/-! ## A261525.P13857571066352237146

`A329622(A046931(n+2))`
-/

namespace A261525.P13857571066352237146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329622 (A046931 (n + 2)).toNat

end

end A261525.P13857571066352237146

/-! ## A261525.P5949868903828480073

`A061395(abs(A144103(n+2)))`
-/

namespace A261525.P5949868903828480073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 |A144103 (n + 2)|.toNat

end

end A261525.P5949868903828480073

/-! ## A261525.P15458244678242584848

`A079067(A046931(n+2))`
-/

namespace A261525.P15458244678242584848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A046931 (n + 2)).toNat

end

end A261525.P15458244678242584848

/-!
# A261526: Expansion of (H(-x) / chi(-x))^2 in powers of x where chi() is a Ramanujan theta function and G() is a Rogers-Ramanujan function.

The programs for A261526, there is no canonical definition to state claims against.
-/

/-! ## A261526.P4109988608898945252

`-A147699(5*n+2)`
-/

namespace A261526.P4109988608898945252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A147699 (5 * n + 2)

end

end A261526.P4109988608898945252

/-! ## A261526.P6780664438887358347

`record[-A147699(n+2)]`
-/

namespace A261526.P6780664438887358347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A147699 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P6780664438887358347

/-! ## A261526.P16772323910594385891

`record[abs(A147699(A014681(n)))]`
-/

namespace A261526.P16772323910594385891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A147699 (A014681 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P16772323910594385891

/-! ## A261526.P14163826825055399963

`record[abs(A147699(A263449(n)))]`
-/

namespace A261526.P14163826825055399963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A147699 (A263449 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P14163826825055399963

/-! ## A261526.P11497860967677984654

`record[A000038(n)-A147699(n)]`
-/

namespace A261526.P11497860967677984654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A147699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P11497860967677984654

/-! ## A261526.P11568314055895580051

`record[gcd(A138527(n), A147699(n))]`
-/

namespace A261526.P11568314055895580051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A138527 n) (A147699 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P11568314055895580051

/-! ## A261526.P10817196782787080323

`record[A000122(n+1)-A147699(n)]`
-/

namespace A261526.P10817196782787080323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n + 1) - A147699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P10817196782787080323

/-! ## A261526.P2171382232200535562

`record[A000007(n)-A147699(n+3)]`
-/

namespace A261526.P2171382232200535562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A147699 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P2171382232200535562

/-! ## A261526.P1861361353038968606

`record[A147699(n)-A147699(n+3)]`
-/

namespace A261526.P1861361353038968606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147699 n - A147699 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P1861361353038968606

/-! ## A261526.P7144784981812998024

`record[2*A000007(n)-A147699(n)]`
-/

namespace A261526.P7144784981812998024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000007 n - A147699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261526.P7144784981812998024

/-! ## A261526.P17402884679977437913

`∑{#}[n, A122135(#)*A122135(n-#)]`
-/

namespace A261526.P17402884679977437913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A122135 k * A122135 (n - k)

end

end A261526.P17402884679977437913

/-! ## A261526.P3110367901075364762

`A145708(5+10*n)`
-/

namespace A261526.P3110367901075364762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145708 (5 + 10 * n)

end

end A261526.P3110367901075364762

/-! ## A261526.P4101855719798404270

`abs(A138532(10*n+5))`
-/

namespace A261526.P4101855719798404270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A138532 (10 * n + 5)|

end

end A261526.P4101855719798404270

/-!
# A261531: Number of necklaces with n beads of unlabeled colors such that the numbers of beads per color are distinct.

The programs for A261531, there is no canonical definition to state claims against.
-/

/-! ## A261531.P10576002667408670032

`A073311(A345370(n+1)+A112179(n))`
-/

namespace A261531.P10576002667408670032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073311 (A345370 (n + 1) + A112179 n).toNat

end

end A261531.P10576002667408670032

/-!
# A261533: Primes p such that p+2 is prime with prime(p+2)-prime(p)=6.

The programs for A261533, the canonical program `A261533.P11461223256659698925` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261533 has offset 1).

The definition of A261533 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 227 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A261533.P11461223256659698925

`A001359(lt[A096474(n+1), 7]+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A261533

/-- `A001359(lt[A096474(n+1), 7]+1)` -/
def P11461223256659698925.Spec : Prop :=
  ∀ n, P11461223256659698925.a n = A261533 (n + 1)

theorem P11461223256659698925.correct : P11461223256659698925.Spec := by
  intro n
  simp only [A261533, Nat.add_sub_cancel]

end A261533

/-! ## A261533.P17838651094350461881

`A006512(lt[A096474(n+1), 7]+1)-2`
-/

namespace A261533.P17838651094350461881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096474 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) - 2

end

end A261533.P17838651094350461881

namespace A261533

/-- `A006512(lt[A096474(n+1), 7]+1)-2` -/
def P17838651094350461881.Spec : Prop :=
  ∀ n, P17838651094350461881.a n = A261533 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17838651094350461881.correct : P17838651094350461881.Spec := by
  intro n
  simp only [A261533, Nat.add_sub_cancel, A261533.P17838651094350461881.f1, A261533.P17838651094350461881.f2, A261533.P17838651094350461881.a, A261533.P11461223256659698925.f1, A261533.P11461223256659698925.f2, A261533.P11461223256659698925.a, A001359, A001359.P8865495035699438537.a, A006512, A006512.P8157243218962949380.a, A096474, A096474.P15193505077618010963.a, A057470, A057470.P5128375788185333581.a, A057473, A057473.P10214485168046116986.a, A077800, A077800.P16009445446139691322.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A096281, A096281.P9870488552655544131.a, A151800, A151800.P4570031678714564115.a, A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A261533

/-! ## A261533.P11808388925073641036

`record[root(A001359(n+1), A096474(n+1)-5)]`
-/

namespace A261533.P11808388925073641036
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) : ℝ) ^ (1 / (A096474 (n + 1) - 5 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261533.P11808388925073641036

namespace A261533

/-- `record[root(A001359(n+1), A096474(n+1)-5)]` -/
def P11808388925073641036.Spec : Prop :=
  ∀ n, P11808388925073641036.a n = (A261533 (n + 1) : ℝ)

end A261533

/-! ## A261533.P9502763368582297584

`A065091(eq[6, A073131(n+1)])`
-/

namespace A261533.P9502763368582297584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261533.P9502763368582297584

namespace A261533

/-- `A065091(eq[6, A073131(n+1)])` -/
def P9502763368582297584.Spec : Prop :=
  ∀ n, P9502763368582297584.a n = A261533 (n + 1)

end A261533

/-! ## A261533.P12626285641639894654

`filter[A361267(n+1), A353463(#)]`
-/

namespace A261533.P12626285641639894654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353463 (f1 j).toNat = 1) n)

end

end A261533.P12626285641639894654

namespace A261533

/-- `filter[A361267(n+1), A353463(#)]` -/
def P12626285641639894654.Spec : Prop :=
  ∀ n, P12626285641639894654.a n = A261533 (n + 1)

end A261533

/-!
# A261534: Nonprime palindromes n with only the digits 0, 1, 2 such that the product of divisors of n is also a palindrome.

The programs for A261534, there is no canonical definition to state claims against.
-/

/-! ## A261534.P17591798817602010142

`A244423(n+3-ceil(acot(n)))`
-/

namespace A261534.P17591798817602010142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244423 ((n + 3 : ℤ) - ⌈SequenceMachineLib.acot (n : ℝ)⌉).toNat

end

end A261534.P17591798817602010142

/-! ## A261534.P12297926296958133755

`record[(1-char[1])*A244423(n+1)]`
-/

namespace A261534.P12297926296958133755
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)) * A244423 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261534.P12297926296958133755

/-! ## A261534.P16311151002194508365

`∩[A002778(n+1), A244423(n+1)]`
-/

namespace A261534.P16311151002194508365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261534.P16311151002194508365

/-! ## A261534.P4884845901869197412

`∩[A057135(n+1), A244423(n+1)]`
-/

namespace A261534.P4884845901869197412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261534.P4884845901869197412

/-! ## A261534.P13465368154037727809

`∩[A118594(n+1), A244423(n+1)]`
-/

namespace A261534.P13465368154037727809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244423 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261534.P13465368154037727809

/-!
# A261536: Primes p such that p^5 + 2 is also prime.

The programs for A261536, there is no canonical definition to state claims against.
-/

/-! ## A261536.P15895734186870948860

`p?[A216976(n+1)]`
-/

namespace A261536.P15895734186870948860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261536.P15895734186870948860

/-! ## A261536.P976976636338177359

`p?[record[A216976(A291769(n))]]`
-/

namespace A261536.P976976636338177359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261536.P976976636338177359

/-! ## A261536.P96414177131257670

`p?[record[A216976(A052938(n))]]`
-/

namespace A261536.P96414177131257670
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (A052938 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261536.P96414177131257670

/-! ## A261536.P8074662725513199011

`p?[A000034(n)*A216976(A052938(n))]`
-/

namespace A261536.P8074662725513199011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A216976 (A052938 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261536.P8074662725513199011

/-! ## A261536.P10266559500209470529

`∩[A003627(n+1), A216976(n+1)]`
-/

namespace A261536.P10266559500209470529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P10266559500209470529

/-! ## A261536.P11333976794659726151

`∩[A007528(n+1), A216976(n+1)]`
-/

namespace A261536.P11333976794659726151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P11333976794659726151

/-! ## A261536.P4797625386099845252

`∩[A045309(n+1), A216976(n+1)]`
-/

namespace A261536.P4797625386099845252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P4797625386099845252

/-! ## A261536.P18378776652301083094

`∩[A045410(n+1), A216976(n+1)]`
-/

namespace A261536.P18378776652301083094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P18378776652301083094

/-! ## A261536.P2914533078631854021

`∩[A056955(n+1), A216976(n+1)]`
-/

namespace A261536.P2914533078631854021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P2914533078631854021

/-! ## A261536.P17324063526772720463

`∩[A049596(n+1), A216976(n+1)]`
-/

namespace A261536.P17324063526772720463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P17324063526772720463

/-! ## A261536.P70775926261378791

`∩[A164319(n+1), A216976(n+1)]`
-/

namespace A261536.P70775926261378791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P70775926261378791

/-! ## A261536.P11214430405463608932

`∩[A040087(n+1), A216976(n+1)]`
-/

namespace A261536.P11214430405463608932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P11214430405463608932

/-! ## A261536.P12385171217033390400

`∩[A040028(n+1), A216976(n+1)]`
-/

namespace A261536.P12385171217033390400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P12385171217033390400

/-! ## A261536.P2868429974491391035

`∩[A040036(n+1), A216976(n+1)]`
-/

namespace A261536.P2868429974491391035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040036 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P2868429974491391035

/-! ## A261536.P9403032684335034788

`∩[A040044(n+1), A216976(n+1)]`
-/

namespace A261536.P9403032684335034788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P9403032684335034788

/-! ## A261536.P18201633874016115862

`∩[A040046(n+1), A216976(n+1)]`
-/

namespace A261536.P18201633874016115862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P18201633874016115862

/-! ## A261536.P18117260718240929490

`∩[A040049(n+1), A216976(n+1)]`
-/

namespace A261536.P18117260718240929490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P18117260718240929490

/-! ## A261536.P13442569090235712268

`∩[A040054(n+1), A216976(n+1)]`
-/

namespace A261536.P13442569090235712268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P13442569090235712268

/-! ## A261536.P4695710954748733266

`∩[A040060(n+1), A216976(n+1)]`
-/

namespace A261536.P4695710954748733266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040060 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P4695710954748733266

/-! ## A261536.P15721101169599570268

`∩[A040062(n+1), A216976(n+1)]`
-/

namespace A261536.P15721101169599570268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261536.P15721101169599570268

/-!
# A261537: Primes p such that p^7 + 2 is also prime.

The programs for A261537, there is no canonical definition to state claims against.
-/

/-! ## A261537.P7635961618061865841

`p?[A216980(n+1)]`
-/

namespace A261537.P7635961618061865841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261537.P7635961618061865841

/-! ## A261537.P3313716186427902392

`∩[A003627(n+1), A216980(n+1)]`
-/

namespace A261537.P3313716186427902392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P3313716186427902392

/-! ## A261537.P1484719720837602301

`∩[A007528(n+1), A216980(n+1)]`
-/

namespace A261537.P1484719720837602301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P1484719720837602301

/-! ## A261537.P14250924726448340417

`∩[A045309(n+1), A216980(n+1)]`
-/

namespace A261537.P14250924726448340417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P14250924726448340417

/-! ## A261537.P7403246576329111750

`∩[A045410(n+1), A216980(n+1)]`
-/

namespace A261537.P7403246576329111750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P7403246576329111750

/-! ## A261537.P13554066534021853877

`∩[A056955(n+1), A216980(n+1)]`
-/

namespace A261537.P13554066534021853877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P13554066534021853877

/-! ## A261537.P12726782967868985642

`∩[A049596(n+1), A216980(n+1)]`
-/

namespace A261537.P12726782967868985642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P12726782967868985642

/-! ## A261537.P1814170775644241424

`∩[A040028(n+1), A216980(n+1)]`
-/

namespace A261537.P1814170775644241424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P1814170775644241424

/-! ## A261537.P9011246576792544873

`∩[A040036(n+1), A216980(n+1)]`
-/

namespace A261537.P9011246576792544873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040036 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P9011246576792544873

/-! ## A261537.P12469890345559274740

`∩[A040044(n+1), A216980(n+1)]`
-/

namespace A261537.P12469890345559274740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P12469890345559274740

/-! ## A261537.P13082567823327830545

`∩[A040046(n+1), A216980(n+1)]`
-/

namespace A261537.P13082567823327830545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P13082567823327830545

/-! ## A261537.P3160618378651409660

`∩[A040049(n+1), A216980(n+1)]`
-/

namespace A261537.P3160618378651409660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P3160618378651409660

/-! ## A261537.P342666525457345763

`∩[A040054(n+1), A216980(n+1)]`
-/

namespace A261537.P342666525457345763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P342666525457345763

/-! ## A261537.P3287493345425863024

`∩[A040060(n+1), A216980(n+1)]`
-/

namespace A261537.P3287493345425863024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040060 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P3287493345425863024

/-! ## A261537.P7605505701362854717

`∩[A040062(n+1), A216980(n+1)]`
-/

namespace A261537.P7605505701362854717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P7605505701362854717

/-! ## A261537.P16614335909189513680

`∩[A040065(n+1), A216980(n+1)]`
-/

namespace A261537.P16614335909189513680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P16614335909189513680

/-! ## A261537.P7740144503081586201

`∩[A040078(n+1), A216980(n+1)]`
-/

namespace A261537.P7740144503081586201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P7740144503081586201

/-! ## A261537.P18441671954051742498

`∩[A040083(n+1), A216980(n+1)]`
-/

namespace A261537.P18441671954051742498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040083 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P18441671954051742498

/-! ## A261537.P13231348164156863845

`∩[A040085(n+1), A216980(n+1)]`
-/

namespace A261537.P13231348164156863845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P13231348164156863845

/-! ## A261537.P3612885843959005562

`∩[A040087(n+1), A216980(n+1)]`
-/

namespace A261537.P3612885843959005562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261537.P3612885843959005562

/-!
# A261538: Primes p such that p^9 + 2 is also prime.

The programs for A261538, there is no canonical definition to state claims against.
-/

/-! ## A261538.P5142307426848201806

`A164333(A048574(n+2))-2`
-/

namespace A261538.P5142307426848201806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164333 (A048574 (n + 2)).toNat - 2

end

end A261538.P5142307426848201806

/-!
# A261539: Numbers m such that (4^m + 5) / 3 is prime.

The programs for A261539, there is no canonical definition to state claims against.
-/

/-! ## A261539.P8383905031170649139

`A273009(n+1)/2`
-/

namespace A261539.P8383905031170649139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273009 (n + 1) : ℚ) / 2

end

end A261539.P8383905031170649139

/-! ## A261539.P6942986401435869825

`(A023105(n)*A273009(n+1))%A153643(n)`
-/

namespace A261539.P6942986401435869825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023105 n * A273009 (n + 1)) (A153643 n)

end

end A261539.P6942986401435869825

/-! ## A261539.P18188313881397707261

`A014682(A273009(n+1))`
-/

namespace A261539.P18188313881397707261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A273009 (n + 1)).toNat

end

end A261539.P18188313881397707261

/-! ## A261539.P16782283615077729523

`A001281(A273009(n+1))`
-/

namespace A261539.P16782283615077729523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A273009 (n + 1)).toNat

end

end A261539.P16782283615077729523

/-!
# A261540: a(n) = n^7 + 7*n^5 + 14*n^3 + 7*n.

The programs for A261540, the canonical program `A261540.P18299143614068835142` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261540 has offset 0).

The definition of A261540 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^7+7*n^5+14*n^3+7*n` (program `A261540.P18299143614068835142`, by `A261540.P18299143614068835142.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A261540.P18299143614068835142

`n^7+7*n^5+14*n^3+7*n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261540

/-- `n^7+7*n^5+14*n^3+7*n` -/
def P18299143614068835142.Spec : Prop :=
  ∀ n, (P18299143614068835142.a n : ℤ) = A261540 n

theorem P18299143614068835142.correct : P18299143614068835142.Spec := by
  intro n
  simp only [A261540]

end A261540

/-! ## A261540.P3943175236050199487

`Δ[A244730(A152947(n+1))-C(n, 2)]`
-/

namespace A261540.P3943175236050199487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244730 (A152947 (n + 1)).toNat - (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A261540.P3943175236050199487

namespace A261540

/-- `Δ[A244730(A152947(n+1))-C(n, 2)]` -/
def P3943175236050199487.Spec : Prop :=
  ∀ n, P3943175236050199487.a n = A261540 n

end A261540

/-! ## A261540.P4609969564691606220

`Δ[A140153((1-n)²+n)]`
-/

namespace A261540.P4609969564691606220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140153 ((1 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A261540.P4609969564691606220

namespace A261540

/-- `Δ[A140153((1-n)²+n)]` -/
def P4609969564691606220.Spec : Prop :=
  ∀ n, P4609969564691606220.a n = A261540 n

end A261540

/-! ## A261540.P18411714049706347254

`lcm(n, A117938(A000124(n+6)+7))`
-/

namespace A261540.P18411714049706347254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A117938 (A000124 (n + 6) + 7).toNat)

end

end A261540.P18411714049706347254

namespace A261540

/-- `lcm(n, A117938(A000124(n+6)+7))` -/
def P18411714049706347254.Spec : Prop :=
  ∀ n, (P18411714049706347254.a n : ℤ) = A261540 n

end A261540

/-!
# A261542: Integers k such that k^2 + 1 = 2*p where p and p+2 are twin primes.

The programs for A261542, there is no canonical definition to state claims against.
-/

/-! ## A261542.P10358044855921793826

`∩[A002731(n+1), A242333(n+1)]`
-/

namespace A261542.P10358044855921793826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261542.P10358044855921793826

/-! ## A261542.P5827474180939921740

`eq[1, A353464(A105343(n))]`
-/

namespace A261542.P5827474180939921740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353464 (A105343 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A261542.P5827474180939921740

/-! ## A261542.P1856633301556035164

`eq[1, A353463(A080476(n+1)-n)]`
-/

namespace A261542.P1856633301556035164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353463 (A080476 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A261542.P1856633301556035164

/-!
# A261543: Numbers of the form (prime(k) + Fibonacci(k))/2.

The programs for A261543, the canonical program `A261543.P5396845939734437462` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261543 has offset 1).

The definition of A261543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A261543.P5396845939734437462

`(A000040(A001651(n+2))+A000045(A001651(n+2)))/2`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A261543

/-- `(A000040(A001651(n+2))+A000045(A001651(n+2)))/2` -/
def P5396845939734437462.Spec : Prop :=
  ∀ n, P5396845939734437462.a n = (A261543 (n + 1) : ℚ)

end A261543

/-! ## A261543.P6709379832939760856

`A004397(A001651(n+2))/2`
-/

namespace A261543.P6709379832939760856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004397 (A001651 (n + 2)).toNat : ℚ) / 2

end

end A261543.P6709379832939760856

namespace A261543

/-- `A004397(A001651(n+2))/2` -/
def P6709379832939760856.Spec : Prop :=
  ∀ n, P6709379832939760856.a n = (A261543 (n + 1) : ℚ)

end A261543

/-! ## A261543.P7911647986027121703

`A004397(A110654(3*n)+2)/2`
-/

namespace A261543.P7911647986027121703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004397 (A110654 (3 * n) + 2).toNat : ℚ) / 2

end

end A261543.P7911647986027121703

namespace A261543

/-- `A004397(A110654(3*n)+2)/2` -/
def P7911647986027121703.Spec : Prop :=
  ∀ n, P7911647986027121703.a n = (A261543 (n + 1) : ℚ)

end A261543

/-! ## A261543.P3412112755018720161

`record[A273943(A004397(n+1))]`
-/

namespace A261543.P3412112755018720161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A004397 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261543.P3412112755018720161

namespace A261543

/-- `record[A273943(A004397(n+1))]` -/
def P3412112755018720161.Spec : Prop :=
  ∀ n, P3412112755018720161.a n = A261543 (n + 1)

end A261543

/-! ## A261543.P15865532017420851963

`record[A273943(A000040(n+1)+A000045(n+1))]`
-/

namespace A261543.P15865532017420851963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A000040 (n + 1) + A000045 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261543.P15865532017420851963

namespace A261543

/-- `record[A273943(A000040(n+1)+A000045(n+1))]` -/
def P15865532017420851963.Spec : Prop :=
  ∀ n, P15865532017420851963.a n = A261543 (n + 1)

end A261543

/-!
# A261544: a(n) = Sum_{k=0..n} 1000^k.

The programs for A261544, there is no canonical definition to state claims against.
-/

/-! ## A261544.P16722504732492234447

`∑[1000^n]`
-/

namespace A261544.P16722504732492234447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1000 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261544.P16722504732492234447

/-! ## A261544.P12797055559417805807

`1+a(n-1)*1000` with `a(0)=1`
-/

namespace A261544.P12797055559417805807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (n - 1) * 1000

end

end A261544.P12797055559417805807

/-! ## A261544.P11297331585870913486

`A033146(3*n)`
-/

namespace A261544.P11297331585870913486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033146 (3 * n + 1)

end

end A261544.P11297331585870913486

/-! ## A261544.P5994663019528450857

`∑[A000533(3*n)]-n`
-/

namespace A261544.P5994663019528450857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000533 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A261544.P5994663019528450857

/-!
# A261547: The 3 X 3 X ... X 3 dots problem (3, n times): minimal number of straight lines (connected at their endpoints) required to pass through 3^n dots arranged in a 3 X 3 X ... X 3 grid.

The programs for A261547, the canonical program `A261547.P10609432847933636692` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261547 has offset 0).

The definition of A261547 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A261547.P14187061795265207192

`ogf((1-3x+3x^2)/(1-4x+3x^2))`
-/

namespace A261547.P14187061795265207192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3] [1, -4, 3] n

end

end A261547.P14187061795265207192

namespace A261547

/-- `ogf((1-3x+3x^2)/(1-4x+3x^2))` -/
def P14187061795265207192.Spec : Prop :=
  ∀ n, P14187061795265207192.a n = A261547 n

/-- Found by the tactic `generating_function`. -/
theorem P14187061795265207192.correct : P14187061795265207192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A261547, Nat.add_sub_cancel, A261547.P14187061795265207192.a, A261547.P10609432847933636692.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A261547

/-! ## A261547.P10609432847933636692

`1+3*a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261547

/-- `1+3*a(n-1)` -/
def P10609432847933636692.Spec : Prop :=
  ∀ n, (P10609432847933636692.a n : ℤ) = A261547 n

theorem P10609432847933636692.correct : P10609432847933636692.Spec := by
  intro n
  simp only [A261547]

end A261547

/-! ## A261547.P3252013559242909918

`1+lcm(3, a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A261547.P3252013559242909918
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + Nat.lcm 3 (a (n - 1))

end

end A261547.P3252013559242909918

namespace A261547

/-- `1+lcm(3, a(n-1))` -/
def P3252013559242909918.Spec : Prop :=
  ∀ n, (P3252013559242909918.a n : ℤ) = A261547 n

end A261547

/-! ## A261547.P11179271749421406293

`∑[3*a(n-1)]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A261547.P11179271749421406293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261547.P11179271749421406293

namespace A261547

/-- `∑[3*a(n-1)]` -/
def P11179271749421406293.Spec : Prop :=
  ∀ n, (P11179271749421406293.a n : ℤ) = A261547 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11179271749421406293.correct : P11179271749421406293.Spec := by
  sequence_tactic Tactics.keepers_merged [A261547] [A261547.P11179271749421406293.f1, A261547.P11179271749421406293.a, A261547.P10609432847933636692.a] []

end A261547

/-! ## A261547.P4396569401344242432

`∑[ceil(3^(n-1)-char[1])]`
-/

namespace A261547.P4396569401344242432
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261547.P4396569401344242432

namespace A261547

/-- `∑[ceil(3^(n-1)-char[1])]` -/
def P4396569401344242432.Spec : Prop :=
  ∀ n, P4396569401344242432.a n = A261547 n

end A261547

/-! ## A261547.P15622309471462398492

`∑[floor(3^(n-1))]+floor(acot(n))`
-/

namespace A261547.P15622309471462398492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A261547.P15622309471462398492

namespace A261547

/-- `∑[floor(3^(n-1))]+floor(acot(n))` -/
def P15622309471462398492.Spec : Prop :=
  ∀ n, P15622309471462398492.a n = A261547 n

end A261547

/-! ## A261547.P11498982489220669644

`∑[floor(3^(n-1))]^floor(atan(n))`
-/

namespace A261547.P11498982489220669644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A261547.P11498982489220669644

namespace A261547

/-- `∑[floor(3^(n-1))]^floor(atan(n))` -/
def P11498982489220669644.Spec : Prop :=
  ∀ n, P11498982489220669644.a n = (A261547 n : ℚ)

end A261547

/-! ## A261547.P7301140441190217358

`4-3*(1-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A261547.P7301140441190217358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 - 3 * (1 - a (n - 1))

end

end A261547.P7301140441190217358

namespace A261547

/-- `4-3*(1-a(n-1))` -/
def P7301140441190217358.Spec : Prop :=
  ∀ n, P7301140441190217358.a n = A261547 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7301140441190217358.correct : P7301140441190217358.Spec := by
  sequence_tactic Tactics.keepers_merged [A261547] [A261547.P7301140441190217358.a, A261547.P10609432847933636692.a] []

end A261547

/-! ## A261547.P16030987808395933528

`a(n-1)+3^(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P16030987808395933528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A261547.P16030987808395933528

namespace A261547

/-- `a(n-1)+3^(n-1)` -/
def P16030987808395933528.Spec : Prop :=
  ∀ n, P16030987808395933528.a n = (A261547 n : ℚ)

end A261547

/-! ## A261547.P17358505448401589468

`a(n-1)+1+a(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P17358505448401589468
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + a (n - 1))

end

end A261547.P17358505448401589468

namespace A261547

/-- `a(n-1)+1+a(n-1)+a(n-1)` -/
def P17358505448401589468.Spec : Prop :=
  ∀ n, (P17358505448401589468.a n : ℤ) = A261547 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17358505448401589468.correct : P17358505448401589468.Spec := by
  intro n
  simp only [A261547, Nat.add_sub_cancel, A261547.P17358505448401589468.a, A261547.P10609432847933636692.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A261547

/-! ## A261547.P4034137884459148757

`1-(a(n-1)/(1/2-1)-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A261547.P4034137884459148757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - (a (n - 1) / ((1 : ℚ) / 2 - 1) - a (n - 1))

end

end A261547.P4034137884459148757

namespace A261547

/-- `1-(a(n-1)/(1/2-1)-a(n-1))` -/
def P4034137884459148757.Spec : Prop :=
  ∀ n, P4034137884459148757.a n = (A261547 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4034137884459148757.correct : P4034137884459148757.Spec := by
  sequence_tactic Tactics.offset_window_closers [A261547] [A261547.P4034137884459148757.a, A261547.P10609432847933636692.a] []

end A261547

/-! ## A261547.P6475585310313423875

`2-floor(1-a(n-1)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A261547.P6475585310313423875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - (1 - a (n - 1) - a (n - 1) - a (n - 1))

end

end A261547.P6475585310313423875

namespace A261547

/-- `2-floor(1-a(n-1)-a(n-1)-a(n-1))` -/
def P6475585310313423875.Spec : Prop :=
  ∀ n, P6475585310313423875.a n = A261547 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6475585310313423875.correct : P6475585310313423875.Spec := by
  sequence_tactic Tactics.keepers_merged [A261547] [A261547.P6475585310313423875.a, A261547.P10609432847933636692.a] []

end A261547

/-! ## A261547.P4151065993425247204

`3*A124302(n)-2`
-/

namespace A261547.P4151065993425247204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A124302 n - 2

end

end A261547.P4151065993425247204

namespace A261547

/-- `3*A124302(n)-2` -/
def P4151065993425247204.Spec : Prop :=
  ∀ n, P4151065993425247204.a n = A261547 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4151065993425247204.correct : P4151065993425247204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261547] [A261547.P4151065993425247204.a, A261547.P10609432847933636692.a] [A124302, A124302.P7197067930557024172.a]

end A261547

/-! ## A261547.P528263012504008836

`A003462(floor(acot(n)+n))`
-/

namespace A261547.P528263012504008836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

end

end A261547.P528263012504008836

namespace A261547

/-- `A003462(floor(acot(n)+n))` -/
def P528263012504008836.Spec : Prop :=
  ∀ n, P528263012504008836.a n = A261547 n

end A261547

/-! ## A261547.P11827599335461641488

`A007051(n)-ceil(sin(n)²)`
-/

namespace A261547.P11827599335461641488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A261547.P11827599335461641488

namespace A261547

/-- `A007051(n)-ceil(sin(n)²)` -/
def P11827599335461641488.Spec : Prop :=
  ∀ n, P11827599335461641488.a n = A261547 n

end A261547

/-! ## A261547.P3821466093942367244

`A133494(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P3821466093942367244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A133494 n + a (n - 1)

end

end A261547.P3821466093942367244

namespace A261547

/-- `A133494(n)+a(n-1)` -/
def P3821466093942367244.Spec : Prop :=
  ∀ n, P3821466093942367244.a n = A261547 n

end A261547

/-! ## A261547.P11109746806127717845

`A140429(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P11109746806127717845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A140429 n + a (n - 1)

end

end A261547.P11109746806127717845

namespace A261547

/-- `A140429(n)+a(n-1)` -/
def P11109746806127717845.Spec : Prop :=
  ∀ n, P11109746806127717845.a n = A261547 n

end A261547

/-! ## A261547.P13972696267337269197

`A155734(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P13972696267337269197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A155734 n + a (n - 1)

end

end A261547.P13972696267337269197

namespace A261547

/-- `A155734(n)+a(n-1)` -/
def P13972696267337269197.Spec : Prop :=
  ∀ n, P13972696267337269197.a n = A261547 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13972696267337269197.correct : P13972696267337269197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261547] [A261547.P13972696267337269197.a, A261547.P10609432847933636692.a] [A155734, A155734.P8046281951794478413.a]

end A261547

/-! ## A261547.P3058722256634298631

`A052156(n)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A261547.P3058722256634298631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A052156 n + a (n - 2)

end

end A261547.P3058722256634298631

namespace A261547

/-- `A052156(n)+a(n-2)` -/
def P3058722256634298631.Spec : Prop :=
  ∀ n, P3058722256634298631.a n = A261547 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3058722256634298631.correct : P3058722256634298631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261547] [A261547.P3058722256634298631.a, A261547.P10609432847933636692.a] [A052156, A052156.P6548149786995819042.a]

end A261547

/-! ## A261547.P13373408079534373079

`A376478(n+1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A261547.P13373408079534373079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A376478 (n + 1) + a (n - 1)

end

end A261547.P13373408079534373079

namespace A261547

/-- `A376478(n+1)+a(n-1)` -/
def P13373408079534373079.Spec : Prop :=
  ∀ n, P13373408079534373079.a n = A261547 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13373408079534373079.correct : P13373408079534373079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261547] [A261547.P13373408079534373079.a, A261547.P10609432847933636692.a] [A376478, A376478.P15291021963690367141.a]

end A261547

/-!
# A261548: Number of (n+2) X (1+2) 0..1 arrays with each 3 X 3 subblock having clockwise perimeter pattern 00000001 00000101 or 00001011.

The programs for A261548, the canonical program `A261548.P17984652838345619836` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261548 has offset 1).

The definition of A261548 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A261548.P17984652838345619836

`ogf((48+80x+74x^2+80x^3-136x^4-199x^5-24x^6-70x^7+82x^8+178x^9+40x^10+77x^11+12x^12+7x^13)/(1-2x^2-2x^3-6x^4+8x^6+2x^7+5x^8+2x^9-5x^10-2x^12))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261548

/-- `ogf((48+80x+74x^2+80x^3-136x^4-199x^5-24x^6-70x^7+82x^8+178x^9+40x^10+77x^11+12x^12+7x^13)/(1-2x^2-2x^3-6x^4+8x^6+2x^7+5x^8+2x^9-5x^10-2x^12))` -/
def P17984652838345619836.Spec : Prop :=
  ∀ n, P17984652838345619836.a n = A261548 (n + 1)

theorem P17984652838345619836.correct : P17984652838345619836.Spec := by
  intro n
  simp only [A261548, Nat.add_sub_cancel]

end A261548

/-! ## A261548.P14646990874632308705

`A261553(1+∑[n])`
-/

namespace A261548.P14646990874632308705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A261548.P14646990874632308705

namespace A261548

/-- `A261553(1+∑[n])` -/
def P14646990874632308705.Spec : Prop :=
  ∀ n, P14646990874632308705.a n = A261548 (n + 1)

end A261548

/-! ## A261548.P16924182449248913587

`record[A261553(n+1)]`
-/

namespace A261548.P16924182449248913587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261548.P16924182449248913587

namespace A261548

/-- `record[A261553(n+1)]` -/
def P16924182449248913587.Spec : Prop :=
  ∀ n, P16924182449248913587.a n = A261548 (n + 1)

end A261548

/-!
# A261549: Number of (n+2)X(2+2) 0..1 arrays with each 3X3 subblock having clockwise perimeter pattern 00000001 00000101 or 00001011.

The programs for A261549, there is no canonical definition to state claims against.
-/

/-! ## A261549.P7670817749677142312

`A261553(∑[n+1]+2)`
-/

namespace A261549.P7670817749677142312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A261549.P7670817749677142312

/-!
# A261550: Number of (n+2)X(3+2) 0..1 arrays with each 3X3 subblock having clockwise perimeter pattern 00000001 00000101 or 00001011.

The programs for A261550, there is no canonical definition to state claims against.
-/

/-! ## A261550.P11233064854267629019

`A261553(A167614(n+1))`
-/

namespace A261550.P11233064854267629019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (A167614 (n + 1)).toNat

end

end A261550.P11233064854267629019

/-! ## A261550.P1641793094255902115

`A261553(∑[n+3]+1)`
-/

namespace A261550.P1641793094255902115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A261550.P1641793094255902115

/-!
# A261551: Number of (n+2)X(4+2) 0..1 arrays with each 3X3 subblock having clockwise perimeter pattern 00000001 00000101 or 00001011.

The programs for A261551, there is no canonical definition to state claims against.
-/

/-! ## A261551.P60312638877021815

`A261553(∑[n+3]+7)`
-/

namespace A261551.P60312638877021815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A261551.P60312638877021815

/-!
# A261552: Number of (n+2)X(5+2) 0..1 arrays with each 3X3 subblock having clockwise perimeter pattern 00000001 00000101 or 00001011.

The programs for A261552, there is no canonical definition to state claims against.
-/

/-! ## A261552.P11631724798511318658

`A261553(A374005(n+1))`
-/

namespace A261552.P11631724798511318658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261553 (A374005 (n + 1)).toNat

end

end A261552.P11631724798511318658

/-!
# A261554: Triangle read by rows: T(n,m) = number of partitions of n into at least m distinct parts, n>=1, m>=1.

The programs for A261554, there is no canonical definition to state claims against.
-/

/-! ## A261554.P3655232764563685892

`floor(root(A348451(3*n+5), 5))`
-/

namespace A261554.P3655232764563685892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A348451 (3 * n + 5) : ℝ) ^ (1 / (5 : ℝ))⌋

end

end A261554.P3655232764563685892

/-! ## A261554.P8805286958816695951

`A110591(A184176(n+1))`
-/

namespace A261554.P8805286958816695951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A184176 (n + 1)).toNat

end

end A261554.P8805286958816695951

/-! ## A261554.P4840923228718571299

`A003056(A261555(n+1)%A337737(n+3))`
-/

namespace A261554.P4840923228718571299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.tmod (A261555 (n + 1)) (A337737 (n + 3))).toNat

end

end A261554.P4840923228718571299

/-! ## A261554.P16929894997801551344

`A363808(A039598(3*n+4))+A340102(2*(n+2))`
-/

namespace A261554.P16929894997801551344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363808 (A039598 (3 * n + 4)).toNat + A340102 (2 * (n + 2))

end

end A261554.P16929894997801551344

/-! ## A261554.P7295087650600552998

`A064547(ceil(abs((A026914(n)-9)/2)))`
-/

namespace A261554.P7295087650600552998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 ⌈|(A026914 n - 9 : ℚ) / 2|⌉.toNat

end

end A261554.P7295087650600552998

/-!
# A261555: Triangle read by rows: T(n,k) is number of partitions of n having at least k distinct parts (n >= 1, k >= 1).

The programs for A261555, there is no canonical definition to state claims against.
-/

/-! ## A261555.P9947102099143364483

`A299201(A317495(n+1))`
-/

namespace A261555.P9947102099143364483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299201 (A317495 (n + 1)).toNat

end

end A261555.P9947102099143364483

/-!
# A261556: Numbers that divide the sum of the product of the factorials of their digits and the sum of the factorials of their digits.

The programs for A261556, there is no canonical definition to state claims against.
-/

/-! ## A261556.P13838176251605405030

`∑[A032564(∏[A008350(n)])]`
-/

namespace A261556.P13838176251605405030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008350 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032564 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261556.P13838176251605405030

/-! ## A261556.P4753871137893225885

`∑[A032564(∏[A019556(n)])]`
-/

namespace A261556.P4753871137893225885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019556 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032564 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261556.P4753871137893225885

/-! ## A261556.P12541576452060134596

`∑[A032564(∏[A046799(n)])]`
-/

namespace A261556.P12541576452060134596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046799 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032564 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261556.P12541576452060134596

/-! ## A261556.P6897322940700386202

`∑[A246147(A184983(n))+1]`
-/

namespace A261556.P6897322940700386202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246147 (A184983 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261556.P6897322940700386202

/-! ## A261556.P4712876180079899132

`∑[A023118(A026929(n+1)!)]`
-/

namespace A261556.P4712876180079899132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023118 (Nat.factorial (A026929 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261556.P4712876180079899132

/-!
# A261557: a(0) = a(1) = 0; for n>1, a(n) = 2*n - a(n-1) - a(n-2).

The programs for A261557, the canonical program `A261557.P6247230000579339855` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261557 has offset 0).

The definition of A261557 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n-a(n-1)-a(n-2)` (program `A261557.P6247230000579339855`, by `A261557.P6247230000579339855.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A261557.P12091245778205519578

`a(n-3)+2` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A261557.P12091245778205519578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  a (n - 3) + 2

end

end A261557.P12091245778205519578

namespace A261557

/-- `a(n-3)+2` -/
def P12091245778205519578.Spec : Prop :=
  ∀ n, (P12091245778205519578.a n : ℤ) = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12091245778205519578.correct : P12091245778205519578.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P12091245778205519578.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P911704731538134766

`ogf((4x^2-2x^3)/(1-x-x^3+x^4))`
-/

namespace A261557.P911704731538134766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, -2] [1, -1, 0, -1, 1] n

end

end A261557.P911704731538134766

namespace A261557

/-- `ogf((4x^2-2x^3)/(1-x-x^3+x^4))` -/
def P911704731538134766.Spec : Prop :=
  ∀ n, P911704731538134766.a n = A261557 n

/-- Found by the tactic `generating_function`. -/
theorem P911704731538134766.correct : P911704731538134766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A261557, Nat.add_sub_cancel, A261557.P911704731538134766.a, A261557.P6247230000579339855.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A261557

/-! ## A261557.P6247230000579339855

`2*n-a(n-1)-a(n-2)` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261557

/-- `2*n-a(n-1)-a(n-2)` -/
def P6247230000579339855.Spec : Prop :=
  ∀ n, P6247230000579339855.a n = A261557 n

theorem P6247230000579339855.correct : P6247230000579339855.Spec := by
  intro n
  simp only [A261557]

end A261557

/-! ## A261557.P2793127974792024463

`∑[floor(a(n-3))]` with `a(0)=0, a(1)=0, a(2)=4, a(3)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A261557.P2793127974792024463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4, -2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261557.P2793127974792024463

namespace A261557

/-- `∑[floor(a(n-3))]` -/
def P2793127974792024463.Spec : Prop :=
  ∀ n, P2793127974792024463.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2793127974792024463.correct : P2793127974792024463.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P2793127974792024463.f1, A261557.P2793127974792024463.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P11992525663610484766

`2-floor(-a(n-3))` with `a(0)=0, a(1)=0, a(2)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A261557.P11992525663610484766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  2 - (-a (n - 3))

end

end A261557.P11992525663610484766

namespace A261557

/-- `2-floor(-a(n-3))` -/
def P11992525663610484766.Spec : Prop :=
  ∀ n, P11992525663610484766.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11992525663610484766.correct : P11992525663610484766.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P11992525663610484766.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P1603327827494161439

`2-ceil(-a(n-3))` with `a(0)=0, a(1)=0, a(2)=4`

`ceil` is left out, it is the identity on integers.
-/

namespace A261557.P1603327827494161439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  2 - (-a (n - 3))

end

end A261557.P1603327827494161439

namespace A261557

/-- `2-ceil(-a(n-3))` -/
def P1603327827494161439.Spec : Prop :=
  ∀ n, P1603327827494161439.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1603327827494161439.correct : P1603327827494161439.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P1603327827494161439.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P1217714349794848613

`2-round(-a(n-3))` with `a(0)=0, a(1)=0, a(2)=4`

`round` is left out, it is the identity on integers.
-/

namespace A261557.P1217714349794848613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  2 - (-a (n - 3))

end

end A261557.P1217714349794848613

namespace A261557

/-- `2-round(-a(n-3))` -/
def P1217714349794848613.Spec : Prop :=
  ∀ n, P1217714349794848613.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1217714349794848613.correct : P1217714349794848613.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P1217714349794848613.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P16450601886810297925

`-xor(-2, a(n-3))` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A261557.P16450601886810297925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  -Int.xor (-2) (a (n - 3))

end

end A261557.P16450601886810297925

namespace A261557

/-- `-xor(-2, a(n-3))` -/
def P16450601886810297925.Spec : Prop :=
  ∀ n, P16450601886810297925.a n = A261557 n

end A261557

/-! ## A261557.P7148691352451965016

`∑[(4-a(n-1)²)%5]` with `a(0)=0, a(1)=0`
-/

namespace A261557.P7148691352451965016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Int.tmod (4 - f1 (n - 1) ^ 2) 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261557.P7148691352451965016

namespace A261557

/-- `∑[(4-a(n-1)²)%5]` -/
def P7148691352451965016.Spec : Prop :=
  ∀ n, P7148691352451965016.a n = A261557 n

end A261557

/-! ## A261557.P12366404978140165417

`4-(4/2-a(n-3))` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A261557.P12366404978140165417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  4 - ((4 : ℚ) / 2 - a (n - 3))

end

end A261557.P12366404978140165417

namespace A261557

/-- `4-(4/2-a(n-3))` -/
def P12366404978140165417.Spec : Prop :=
  ∀ n, P12366404978140165417.a n = (A261557 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12366404978140165417.correct : P12366404978140165417.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P12366404978140165417.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P17576687067337326617

`3-(1-a(n-3))%n` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A261557.P17576687067337326617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  3 - Int.tmod (1 - a (n - 3)) (n : ℤ)

end

end A261557.P17576687067337326617

namespace A261557

/-- `3-(1-a(n-3))%n` -/
def P17576687067337326617.Spec : Prop :=
  ∀ n, P17576687067337326617.a n = A261557 n

end A261557

/-! ## A261557.P9417166117486141350

`∑[gcd(5, a(n-1))-gcd(3, n)]` with `a(0)=0, a(1)=0`
-/

namespace A261557.P9417166117486141350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  (Int.gcd 5 (f1 (n - 1)) : ℤ) - (Nat.gcd 3 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261557.P9417166117486141350

namespace A261557

/-- `∑[gcd(5, a(n-1))-gcd(3, n)]` -/
def P9417166117486141350.Spec : Prop :=
  ∀ n, P9417166117486141350.a n = A261557 n

end A261557

/-! ## A261557.P17501516019836761996

`Δ[2*n-(2-a(n-3))]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A261557.P17501516019836761996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  (2 * n : ℤ) - (2 - f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A261557.P17501516019836761996

namespace A261557

/-- `Δ[2*n-(2-a(n-3))]` -/
def P17501516019836761996.Spec : Prop :=
  ∀ n, P17501516019836761996.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17501516019836761996.correct : P17501516019836761996.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P17501516019836761996.f1, A261557.P17501516019836761996.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P3384864969790105561

`∑[2-a(n-1)-a(n-2)]` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A261557.P3384864969790105561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n f1 =>
  2 - f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261557.P3384864969790105561

namespace A261557

/-- `∑[2-a(n-1)-a(n-2)]` -/
def P3384864969790105561.Spec : Prop :=
  ∀ n, P3384864969790105561.a n = A261557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3384864969790105561.correct : P3384864969790105561.Spec := by
  sequence_tactic Tactics.keepers_merged [A261557] [A261557.P3384864969790105561.f1, A261557.P3384864969790105561.a, A261557.P6247230000579339855.a] []

end A261557

/-! ## A261557.P2728604792914628249

`n-(a(n-1)-(n-a(n-2)))` with `a(0)=0, a(1)=0`
-/

namespace A261557.P2728604792914628249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  (n : ℤ) - (a (n - 1) - ((n : ℤ) - a (n - 2)))

end

end A261557.P2728604792914628249

namespace A261557

/-- `n-(a(n-1)-(n-a(n-2)))` -/
def P2728604792914628249.Spec : Prop :=
  ∀ n, P2728604792914628249.a n = A261557 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2728604792914628249.correct : P2728604792914628249.Spec := by
  intro n
  simp only [A261557, Nat.add_sub_cancel, A261557.P2728604792914628249.a, A261557.P6247230000579339855.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A261557

/-! ## A261557.P17922518523199913779

`2*(∑[A101000(n)]-n)`
-/

namespace A261557.P17922518523199913779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A261557.P17922518523199913779

namespace A261557

/-- `2*(∑[A101000(n)]-n)` -/
def P17922518523199913779.Spec : Prop :=
  ∀ n, P17922518523199913779.a n = A261557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17922518523199913779.correct : P17922518523199913779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261557] [A261557.P17922518523199913779.f1, A261557.P17922518523199913779.a, A261557.P6247230000579339855.a] [A101000, A101000.P8769212031880855485.a]

end A261557

/-! ## A261557.P15296332165408718954

`2*(1-A133310(n)+n)`
-/

namespace A261557.P15296332165408718954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 - A133310 n + (n : ℤ))

end

end A261557.P15296332165408718954

namespace A261557

/-- `2*(1-A133310(n)+n)` -/
def P15296332165408718954.Spec : Prop :=
  ∀ n, P15296332165408718954.a n = A261557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15296332165408718954.correct : P15296332165408718954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261557] [A261557.P15296332165408718954.a, A261557.P6247230000579339855.a] [A133310, A133310.P8393006786652813398.a]

end A261557

/-! ## A261557.P6860815232606938801

`A267460(a(n-3))` with `a(0)=0, a(1)=0, a(2)=4, a(3)=2, a(4)=2`
-/

namespace A261557.P6860815232606938801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4, 2, 2] fun n a =>
  A267460 (a (n - 3)).toNat

end

end A261557.P6860815232606938801

namespace A261557

/-- `A267460(a(n-3))` -/
def P6860815232606938801.Spec : Prop :=
  ∀ n, P6860815232606938801.a n = A261557 n

end A261557

/-! ## A261557.P110326406688880639

`ceil((2*n+1)/3)-A061347(n+1)`
-/

namespace A261557.P110326406688880639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n + 1 : ℚ) / 3⌉ - A061347 (n + 1)

end

end A261557.P110326406688880639

namespace A261557

/-- `ceil((2*n+1)/3)-A061347(n+1)` -/
def P110326406688880639.Spec : Prop :=
  ∀ n, P110326406688880639.a n = A261557 n

end A261557

/-! ## A261557.P9264207411930862991

`A061800(n)-A063942(n)`
-/

namespace A261557.P9264207411930862991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061800 n - A063942 n

end

end A261557.P9264207411930862991

namespace A261557

/-- `A061800(n)-A063942(n)` -/
def P9264207411930862991.Spec : Prop :=
  ∀ n, P9264207411930862991.a n = A261557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9264207411930862991.correct : P9264207411930862991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A261557] [A261557.P9264207411930862991.a, A261557.P6247230000579339855.a] [A061800, A061800.P13743700244837910247.a, A063942, A063942.P240997756548471670.a]

end A261557

/-!
# A261558: Euclid numbers (A006862) of the form 3*(i*i + i*j + j*j + i + j) + 1 where i and j are integers.

The programs for A261558, there is no canonical definition to state claims against.
-/

/-! ## A261558.P8638810500691285959

`A375615(A167460(n+1))+1`
-/

namespace A261558.P8638810500691285959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375615 (A167460 (n + 1)).toNat + 1

end

end A261558.P8638810500691285959

/-! ## A261558.P9339900136708986656

`A006862(A065975(n)+1+n)`
-/

namespace A261558.P9339900136708986656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006862 (A065975 n + 1 + (n : ℤ)).toNat

end

end A261558.P9339900136708986656

/-!
# A261559: Denominator of Product_{k=1..n} (2k/(2k+1))^((-1)^A000120(k)).

The programs for A261559, there is no canonical definition to state claims against.
-/

/-! ## A261559.P14382123041422519887

`A320166(A377194(n)+A351957(3*(n+1)))`
-/

namespace A261559.P14382123041422519887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320166 (A377194 n + A351957 (3 * (n + 1))).toNat

end

end A261559.P14382123041422519887

/-!
# A261560: Semiprimes sp such that (sum of digits of (sp)) + (product of digits of (sp)) is also semiprime.

The programs for A261560, the canonical program `A261560.P15660056080494388851` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261560 has offset 1).

The definition of A261560 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2605 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A261560.P7520541680613894640

`filter[A260523(1+n), A064911(#)]`
-/

namespace A261560.P7520541680613894640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A261560.P7520541680613894640

namespace A261560

/-- `filter[A260523(1+n), A064911(#)]` -/
def P7520541680613894640.Spec : Prop :=
  ∀ n, P7520541680613894640.a n = A261560 (n + 1)

end A261560

/-! ## A261560.P15096590969600339945

`∩[A001358(1+n), A260523(n+1)]`
-/

namespace A261560.P15096590969600339945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P15096590969600339945

namespace A261560

/-- `∩[A001358(1+n), A260523(n+1)]` -/
def P15096590969600339945.Spec : Prop :=
  ∀ n, (P15096590969600339945.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P4015769083512333648

`∩[A176540(n+1), A260523(n+1)]`
-/

namespace A261560.P4015769083512333648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P4015769083512333648

namespace A261560

/-- `∩[A176540(n+1), A260523(n+1)]` -/
def P4015769083512333648.Spec : Prop :=
  ∀ n, (P4015769083512333648.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P1385905392893586012

`∩[A186621(n+1)+1, A260523(n+1)]`
-/

namespace A261560.P1385905392893586012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P1385905392893586012

namespace A261560

/-- `∩[A186621(n+1)+1, A260523(n+1)]` -/
def P1385905392893586012.Spec : Prop :=
  ∀ n, (P1385905392893586012.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P837175554275581674

`∩[A088707(n+1)-1, A260523(n+1)]`
-/

namespace A261560.P837175554275581674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088707 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P837175554275581674

namespace A261560

/-- `∩[A088707(n+1)-1, A260523(n+1)]` -/
def P837175554275581674.Spec : Prop :=
  ∀ n, (P837175554275581674.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P8264565913522891024

`∩[A175708(n+1)+1+n, A260523(n+1)]`
-/

namespace A261560.P8264565913522891024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175708 (n + 1) + 1 + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P8264565913522891024

namespace A261560

/-- `∩[A175708(n+1)+1+n, A260523(n+1)]` -/
def P8264565913522891024.Spec : Prop :=
  ∀ n, (P8264565913522891024.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P15660056080494388851

`∩[A260523(n+4), A100493(n+1)-(n+1)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A261560

/-- `∩[A260523(n+4), A100493(n+1)-(n+1)]` -/
def P15660056080494388851.Spec : Prop :=
  ∀ n, (P15660056080494388851.a n : ℤ) = A261560 (n + 1)

theorem P15660056080494388851.correct : P15660056080494388851.Spec := by
  intro n
  simp only [A261560, Nat.add_sub_cancel]

end A261560

/-! ## A261560.P6347443858416371684

`∩[A260523(n+1), A065516(n)+a(n-1)]` with `a(0)=4`
-/

namespace A261560.P6347443858416371684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A065516 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P6347443858416371684

namespace A261560

/-- `∩[A260523(n+1), A065516(n)+a(n-1)]` -/
def P6347443858416371684.Spec : Prop :=
  ∀ n, (P6347443858416371684.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P14671159058658595026

`∩[A260523(n+1), A118717(n)-a(n-1)]` with `a(0)=4`
-/

namespace A261560.P14671159058658595026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A118717 n - f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P14671159058658595026

namespace A261560

/-- `∩[A260523(n+1), A118717(n)-a(n-1)]` -/
def P14671159058658595026.Spec : Prop :=
  ∀ n, (P14671159058658595026.a n : ℤ) = A261560 (n + 1)

end A261560

/-! ## A261560.P17989102120538680426

`∩[A000040(n+1)-A065870(n+1), A260523(n+1)]`
-/

namespace A261560.P17989102120538680426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A065870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261560.P17989102120538680426

namespace A261560

/-- `∩[A000040(n+1)-A065870(n+1), A260523(n+1)]` -/
def P17989102120538680426.Spec : Prop :=
  ∀ n, (P17989102120538680426.a n : ℤ) = A261560 (n + 1)

end A261560

/-!
# A261561: Expansion of Product_{k>=1} (1/(1 - 2*x^k))^k.

The programs for A261561, there is no canonical definition to state claims against.
-/

/-! ## A261561.P7490114970445666825

`A002487(3^floor(5*n/3))`
-/

namespace A261561.P7490114970445666825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (⌊5 * ((n : ℚ) / 3)⌋ : ℤ))).toNat

end

end A261561.P7490114970445666825

/-! ## A261561.P10276409953571472954

`A242313(A008999(n))`
-/

namespace A261561.P10276409953571472954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242313 (A008999 n).toNat

end

end A261561.P10276409953571472954

/-!
# A261562: Expansion of Product_{k>=1} (1 + 2*x^k)^k.

The programs for A261562, there is no canonical definition to state claims against.
-/

/-! ## A261562.P4639686315971499958

`record[A316723(A002260(Δ[n²]²))]`
-/

namespace A261562.P4639686315971499958
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A002260 (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261562.P4639686315971499958

/-! ## A261562.P18177068999469469686

`or(2*n, A018469(A184155(n+1)))`
-/

namespace A261562.P18177068999469469686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n : ℤ) (A018469 (A184155 (n + 1)).toNat)

end

end A261562.P18177068999469469686

/-! ## A261562.P17654944553568360071

`or(record[A191411(n+1)], A208901(n+1))`
-/

namespace A261562.P17654944553568360071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191411 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A208901 (n + 1))

end

end A261562.P17654944553568360071

/-!
# A261563: Expansion of Product_{k>=1} ((1 + 2*x^k)/(1 - 2*x^k))^k.

The programs for A261563, there is no canonical definition to state claims against.
-/

/-! ## A261563.P5482071533388404819

`A265955(n)-A151851(A247743(n))`
-/

namespace A261563.P5482071533388404819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265955 n - A151851 (A247743 n).toNat

end

end A261563.P5482071533388404819

/-! ## A261563.P1601147507622760699

`A265955(n)-A213370(A265952(n))`
-/

namespace A261563.P1601147507622760699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265955 n - A213370 (A265952 n).toNat

end

end A261563.P1601147507622760699

/-!
# A261565: Expansion of Product_{k>=1} (1/(1 - 3*x^k))^k.

The programs for A261565, there is no canonical definition to state claims against.
-/

/-! ## A261565.P1473674618901018689

`A329697(A000364(n))+A322199(n)`
-/

namespace A261565.P1473674618901018689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329697 (A000364 n).toNat + A322199 n

end

end A261565.P1473674618901018689

/-!
# A261568: Expansion of Product_{k>=1} (1 + 4*x^k).

The programs for A261568, there is no canonical definition to state claims against.
-/

/-! ## A261568.P5366396715070550258

`∑{#}[n, A303350(#)*A303350(n-#)]`
-/

namespace A261568.P5366396715070550258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A303350 k * A303350 (n - k)

end

end A261568.P5366396715070550258

/-! ## A261568.P15473901599448449379

`A286957(∑[n+5]+5)`
-/

namespace A261568.P15473901599448449379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286957 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A261568.P15473901599448449379

/-!
# A261569: Expansion of Product_{k>=1} (1 + 5*x^k).

The programs for A261569, there is no canonical definition to state claims against.
-/

/-! ## A261569.P6053863107657899155

`A286957(A055999(n+3))`
-/

namespace A261569.P6053863107657899155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286957 (A055999 (n + 3)).toNat

end

end A261569.P6053863107657899155

/-!
# A261573: A variation of Recamán's sequence A005132: Define a(0) = 0, and for n > 0, a(n) = a(n-1) - (n+2) if positive and not already in the sequence, otherwise a(n) = a(n-1) + (n+2).

The programs for A261573, there is no canonical definition to state claims against.
-/

/-! ## A261573.P7239601267894058795

`A066199(1+n)-1`
-/

namespace A261573.P7239601267894058795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066199 (1 + n) - 1

end

end A261573.P7239601267894058795

/-! ## A261573.P7024071698657094127

`A066203(n+3)-3`
-/

namespace A261573.P7024071698657094127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066203 (n + 3) - 3

end

end A261573.P7024071698657094127

/-! ## A261573.P16375403035853484386

`A023443(A066199(n+1))`
-/

namespace A261573.P16375403035853484386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A066199 (n + 1)).toNat

end

end A261573.P16375403035853484386

/-! ## A261573.P15133497833072378784

`A066201(A046691(n+2))-1`
-/

namespace A261573.P15133497833072378784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066201 (A046691 (n + 2)).toNat - 1

end

end A261573.P15133497833072378784

/-!
# A261574: a(n) = n*(n^2 + 3)*(n^6 + 6*n^4 + 9*n^2 + 3).

The programs for A261574, the canonical program `A261574.P10208725254950030269` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261574 has offset 0).

The definition of A261574 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n²+3)*(n^6+6*n^4+9*n²+3)` (program `A261574.P10208725254950030269`, by `A261574.P10208725254950030269.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A261574.P10208725254950030269

`n*(n²+3)*(n^6+6*n^4+9*n²+3)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A261574

/-- `n*(n²+3)*(n^6+6*n^4+9*n²+3)` -/
def P10208725254950030269.Spec : Prop :=
  ∀ n, (P10208725254950030269.a n : ℤ) = A261574 n

theorem P10208725254950030269.correct : P10208725254950030269.Spec := by
  intro n
  simp only [A261574]

end A261574

/-! ## A261574.P17657220583309110498

`A271636(A229183(n))/2`
-/

namespace A261574.P17657220583309110498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271636 (A229183 n).toNat : ℚ) / 2

end

end A261574.P17657220583309110498

namespace A261574

/-- `A271636(A229183(n))/2` -/
def P17657220583309110498.Spec : Prop :=
  ∀ n, P17657220583309110498.a n = (A261574 n : ℚ)

end A261574

/-! ## A261574.P9227965921252234357

`A079908(n*(n^gcd(2, a(n-1))+3))` with `a(0)=0`
-/

namespace A261574.P9227965921252234357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A079908 (n * (n ^ Int.gcd 2 (a (n - 1)) + 3))

end

end A261574.P9227965921252234357

namespace A261574

/-- `A079908(n*(n^gcd(2, a(n-1))+3))` -/
def P9227965921252234357.Spec : Prop :=
  ∀ n, P9227965921252234357.a n = A261574 n

end A261574

/-! ## A261574.P11009247706490277140

`A061989(xor(1, n*(∑[2*n]-(n-3)))+2)`
-/

namespace A261574.P11009247706490277140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061989 (Int.xor 1 ((n : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 3))) + 2).toNat

end

end A261574.P11009247706490277140

namespace A261574

/-- `A061989(xor(1, n*(∑[2*n]-(n-3)))+2)` -/
def P11009247706490277140.Spec : Prop :=
  ∀ n, P11009247706490277140.a n = A261574 n

end A261574

/-!
# A261575: Table of Fibonacci numbers in base-60 representation: row n contains the sexagesimal digits of A000045(n) in reversed order.

The programs for A261575, there is no canonical definition to state claims against.
-/

/-! ## A261575.P10016868769326458049

`A000045(n)%(A161409(3*n)+10)`
-/

namespace A261575.P10016868769326458049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 n) (A161409 (3 * n) + 10)

end

end A261575.P10016868769326458049

/-! ## A261575.P18190470480946669257

`A261606(n)^A014802(A014378(n))`
-/

namespace A261575.P18190470480946669257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261606 n : ℚ) ^ (A014802 (A014378 n).toNat : ℤ)

end

end A261575.P18190470480946669257

/-! ## A261575.P497876202271439786

`gcd(A058276(A071943(n)), A261598(n))`
-/

namespace A261575.P497876202271439786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A058276 (A071943 n).toNat) (A261598 n)

end

end A261575.P497876202271439786

/-! ## A261575.P4328688743858455577

`A261606(C(n, A014802(A288549(n))))`
-/

namespace A261575.P4328688743858455577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261606 (Nat.choose n (A014802 (A288549 (n + 10)).toNat).toNat)

end

end A261575.P4328688743858455577

/-! ## A261575.P2739454702624511255

`A261598(A056961(n)^A147128(n+1))`
-/

namespace A261575.P2739454702624511255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261598 (SequenceMachineLib.roundAway ((A056961 n : ℚ) ^ (A147128 (n + 1) : ℤ))).toNat

end

end A261575.P2739454702624511255

/-!
# A261576: Expansion of 3 * b(q^2) * c(q^2) / c(q)^2 in powers of q where b(), c() are cubic AGM theta functions.

The programs for A261576, there is no canonical definition to state claims against.
-/

/-! ## A261576.P1912775300762242123

`A261326(2*n)`
-/

namespace A261576.P1912775300762242123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261326 (2 * n)

end

end A261576.P1912775300762242123

/-! ## A261576.P16305403951526505040

`A128636(n)/A213265(n)*A262930(n)`
-/

namespace A261576.P16305403951526505040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128636 n : ℚ) / (A213265 n : ℚ) * (A262930 n : ℚ)

end

end A261576.P16305403951526505040

/-! ## A261576.P8282360516214988938

`A398619(2*n)`
-/

namespace A261576.P8282360516214988938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398619 (2 * n)

end

end A261576.P8282360516214988938

/-! ## A261576.P1800032595922107142

`A217771(2*n)/(2-A132954(2*n))`
-/

namespace A261576.P1800032595922107142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217771 (2 * n) : ℚ) / (2 - A132954 (2 * n) : ℚ)

end

end A261576.P1800032595922107142

/-! ## A261576.P17942233698496825120

`A261321(2*n)/(2-A132954(2*n))`
-/

namespace A261576.P17942233698496825120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261321 (2 * n) : ℚ) / (2 - A132954 (2 * n) : ℚ)

end

end A261576.P17942233698496825120

/-! ## A261576.P2820601332178226122

`2/A132954(2*n+1)*A262930(2*n)`
-/

namespace A261576.P2820601332178226122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A132954 (2 * n + 1) : ℚ) * (A262930 (2 * n) : ℚ)

end

end A261576.P2820601332178226122

/-! ## A261576.P7768108528114491795

`2/A132954(2*n+1)*A293387(2*n)`
-/

namespace A261576.P7768108528114491795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A132954 (2 * n + 1) : ℚ) * (A293387 (2 * n) : ℚ)

end

end A261576.P7768108528114491795

/-! ## A261576.P269868425216970679

`A217771(2*n)/A132954(4*n)`
-/

namespace A261576.P269868425216970679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217771 (2 * n) : ℚ) / (A132954 (4 * n) : ℚ)

end

end A261576.P269868425216970679

/-! ## A261576.P2779051353332812262

`A261321(2*n)/A132954(4*n)`
-/

namespace A261576.P2779051353332812262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261321 (2 * n) : ℚ) / (A132954 (4 * n) : ℚ)

end

end A261576.P2779051353332812262

/-!
# A261577: Numbers m such that (4^m + 11) / 3 is prime.

The programs for A261577, there is no canonical definition to state claims against.
-/

/-! ## A261577.P10310445521842147515

`∑[A175184(∑[A181541(n)])]`
-/

namespace A261577.P10310445521842147515
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181541 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175184 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261577.P10310445521842147515

/-! ## A261577.P14931199253009262257

`∑[A005885(Δ[A150350(n)])]`
-/

namespace A261577.P14931199253009262257
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150350 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005885 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A261577.P14931199253009262257

/-!
# A261580: Primes p such that A214028(p) is odd.

The programs for A261580, there is no canonical definition to state claims against.
-/

/-! ## A261580.P11873519300044494299

`p?[A309585(n+1)]`
-/

namespace A261580.P11873519300044494299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261580.P11873519300044494299

/-! ## A261580.P15718282201912183961

`filter[A309585(n+1), A010051(#)]`
-/

namespace A261580.P15718282201912183961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A261580.P15718282201912183961

/-! ## A261580.P13011456517272262764

`filter[A309585(n+1), A323152(#)]`
-/

namespace A261580.P13011456517272262764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A261580.P13011456517272262764

/-! ## A261580.P17980138011855688878

`filter[A309585(n+1), A323153(#)]`
-/

namespace A261580.P17980138011855688878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A261580.P17980138011855688878

/-! ## A261580.P16934178145806704111

`filter[A309585(n+1), A327861(#)]`
-/

namespace A261580.P16934178145806704111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A261580.P16934178145806704111

/-! ## A261580.P18117071313253748918

`filter[A309585(n+1), A327866(#)]`
-/

namespace A261580.P18117071313253748918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327866 (f1 j).toNat = 1) n)

end

end A261580.P18117071313253748918

/-! ## A261580.P3074196878862242837

`filter[A309585(n+1), A340371(#)]`
-/

namespace A261580.P3074196878862242837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A261580.P3074196878862242837

/-! ## A261580.P2863994010844064695

`filter[A309585(n+1), A340374(#)]`
-/

namespace A261580.P2863994010844064695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A261580.P2863994010844064695

/-! ## A261580.P15322999482606018926

`filter[A309585(n+1), A351957(#)]`
-/

namespace A261580.P15322999482606018926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A261580.P15322999482606018926

/-! ## A261580.P3967324907263700476

`filter[A309585(n+1), A353670(#)]`
-/

namespace A261580.P3967324907263700476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A261580.P3967324907263700476

/-! ## A261580.P15593882615292630665

`filter[A309585(n+1), A353813(#)]`
-/

namespace A261580.P15593882615292630665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353813 (f1 j).toNat = 1) n)

end

end A261580.P15593882615292630665

/-! ## A261580.P14414956802597492674

`∩[A260442(n), A309585(n+1)]`
-/

namespace A261580.P14414956802597492674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P14414956802597492674

/-! ## A261580.P6048914674694081857

`record[A006530(2*A309585(n+1))]`
-/

namespace A261580.P6048914674694081857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A309585 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261580.P6048914674694081857

/-! ## A261580.P16434253487331575111

`∩[A000040(n+1), A309585(n+1)]`
-/

namespace A261580.P16434253487331575111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P16434253487331575111

/-! ## A261580.P6346345233787855179

`∩[A001751(n+1), A309585(n+1)]`
-/

namespace A261580.P6346345233787855179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P6346345233787855179

/-! ## A261580.P12863980708920353508

`∩[A002144(n+1), A309585(n+1)]`
-/

namespace A261580.P12863980708920353508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P12863980708920353508

/-! ## A261580.P2907303669830180237

`∩[A002313(n+1), A309585(n+1)]`
-/

namespace A261580.P2907303669830180237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P2907303669830180237

/-! ## A261580.P13033931034441191674

`∩[A006005(n+1), A309585(n+1)]`
-/

namespace A261580.P13033931034441191674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P13033931034441191674

/-! ## A261580.P13209192534325689070

`∩[A008578(n+1), A309585(n+1)]`
-/

namespace A261580.P13209192534325689070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P13209192534325689070

/-! ## A261580.P6882761180992747942

`∩[A033946(n+1), A309585(n+1)]`
-/

namespace A261580.P6882761180992747942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261580.P6882761180992747942

/-!
# A261581: Primes such that z(p) is not divisible by 4 where z(n) is A214028(n), the smallest k such that n divides A000129(k), the k-th Pell number.

The programs for A261581, there is no canonical definition to state claims against.
-/

/-! ## A261581.P13254800737830756867

`p?[comp[A309581(n+1)]]`
-/

namespace A261581.P13254800737830756867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309581 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A261581.P13254800737830756867

/-! ## A261581.P18309018519174960561

`p?[comp[A309584(n+1)]]`
-/

namespace A261581.P18309018519174960561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309584 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A261581.P18309018519174960561

/-! ## A261581.P11173217849931020387

`p?[(n+1)*A214027(n+1)%3]`
-/

namespace A261581.P11173217849931020387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod (A214027 (n + 1)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P11173217849931020387

/-! ## A261581.P7962893827938873741

`p?[A174571(A309583(n+1))]`
-/

namespace A261581.P7962893827938873741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (A309583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P7962893827938873741

/-! ## A261581.P16150835667244722027

`p?[A188134(A309583(n+3))]`
-/

namespace A261581.P16150835667244722027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (A309583 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P16150835667244722027

/-! ## A261581.P2006964334672944311

`∪[A261580(n+1), A309580(n+1)]`
-/

namespace A261581.P2006964334672944311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A261581.P2006964334672944311

/-! ## A261581.P15993856674985026862

`p?[(n+1)*A000035(A298210(n+1))]`
-/

namespace A261581.P15993856674985026862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000035 (A298210 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P15993856674985026862

/-! ## A261581.P15641582188704540297

`p?[A214027(n+1)%3*A004442(n)]`
-/

namespace A261581.P15641582188704540297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A214027 (n + 1)) 3 * A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P15641582188704540297

/-! ## A261581.P1716807480968202418

`p?[A038608(n)+A000035(A298210(n+1))]`
-/

namespace A261581.P1716807480968202418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 n + A000035 (A298210 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A261581.P1716807480968202418

/-!
# A261582: Expansion of Product_{k>=1} 1/(1 + 3*x^k).

The programs for A261582, there is no canonical definition to state claims against.
-/

/-! ## A261582.P7902516474440867406

`A292133(∑[n+3]+n+3)`
-/

namespace A261582.P7902516474440867406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292133 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A261582.P7902516474440867406

/-! ## A261582.P8482991373985766363

`A351024(2^n)`
-/

namespace A261582.P8482991373985766363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351024 (2 ^ n)

end

end A261582.P8482991373985766363

/-!
# A261584: Expansion of Product_{k>=1} (1 + 2*x^k)/(1 - 2*x^k).

The programs for A261584, there is no canonical definition to state claims against.
-/

/-! ## A261584.P11122864420171001488

`∑{#}[n, A303346(#)*A303346(n-#)]`
-/

namespace A261584.P11122864420171001488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A303346 k * A303346 (n - k)

end

end A261584.P11122864420171001488

/-! ## A261584.P1951369317864957209

`A316964(Δ[A173380(n)])-3`
-/

namespace A261584.P1951369317864957209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173380 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316964 (f1 (n + 1) - f1 n).toNat - 3

end

end A261584.P1951369317864957209

/-! ## A261584.P6838531232073068953

`A008574(A348808(n)+A045883(n))`
-/

namespace A261584.P6838531232073068953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A348808 n + A045883 n).toNat

end

end A261584.P6838531232073068953

/-!
# A261585: Number of sexagesimal digits of Fibonacci numbers in base-60 representation.

The programs for A261585, the canonical program `A261585.P11836447509843759423` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A261585 has offset 0).

The definition of A261585 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 301 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A261585.P11836447509843759423

`A204551(A011862(4+n)-n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A261585

/-- `A204551(A011862(4+n)-n)` -/
def P11836447509843759423.Spec : Prop :=
  ∀ n, P11836447509843759423.a n = A261585 n

theorem P11836447509843759423.correct : P11836447509843759423.Spec := by
  intro n
  simp only [A261585]

end A261585

/-! ## A261585.P11202035561953339829

`A003056(∑[A047201(n+2)]+1)-(n+1)`
-/

namespace A261585.P11202035561953339829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - (n + 1 : ℤ)

end

end A261585.P11202035561953339829

namespace A261585

/-- `A003056(∑[A047201(n+2)]+1)-(n+1)` -/
def P11202035561953339829.Spec : Prop :=
  ∀ n, P11202035561953339829.a n = A261585 n

end A261585

/-! ## A261585.P1366921843191311429

`round(A172474(A194139(n))/A188375(3*n+1))`
-/

namespace A261585.P1366921843191311429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A172474 (A194139 n).toNat : ℚ) / (A188375 (3 * n + 1) : ℚ))

end

end A261585.P1366921843191311429

namespace A261585

/-- `round(A172474(A194139(n))/A188375(3*n+1))` -/
def P1366921843191311429.Spec : Prop :=
  ∀ n, P1366921843191311429.a n = A261585 n

end A261585

/-! ## A261585.P10178776213733934644

`ceil(A346693(n+1)/6)`
-/

namespace A261585.P10178776213733934644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A346693 (n + 1) : ℚ) / 6⌉

end

end A261585.P10178776213733934644

namespace A261585

/-- `ceil(A346693(n+1)/6)` -/
def P10178776213733934644.Spec : Prop :=
  ∀ n, P10178776213733934644.a n = A261585 n

end A261585

/-! ## A261585.P13373228716049464769

`round(A208971(3*n+4)/A250120(A000217(2*(n+1))))`
-/

namespace A261585.P13373228716049464769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A208971 (3 * n + 4) : ℚ) / (A250120 (A000217 (2 * (n + 1))).toNat : ℚ))

end

end A261585.P13373228716049464769

namespace A261585

/-- `round(A208971(3*n+4)/A250120(A000217(2*(n+1))))` -/
def P13373228716049464769.Spec : Prop :=
  ∀ n, P13373228716049464769.a n = A261585 n

end A261585

/-! ## A261585.P9782659468803643953

`round(∑[A246046(n+1)]/A246394(n))`
-/

namespace A261585.P9782659468803643953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246046 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A246394 n : ℚ))

end

end A261585.P9782659468803643953

namespace A261585

/-- `round(∑[A246046(n+1)]/A246394(n))` -/
def P9782659468803643953.Spec : Prop :=
  ∀ n, P9782659468803643953.a n = A261585 n

end A261585

/-! ## A261585.P9818993938011780412

`A034888(A004526(A034888(n)%A084593(n+1)))`
-/

namespace A261585.P9818993938011780412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (A004526 (Int.tmod (A034888 n) (A084593 (n + 1))).toNat).toNat

end

end A261585.P9818993938011780412

namespace A261585

/-- `A034888(A004526(A034888(n)%A084593(n+1)))` -/
def P9818993938011780412.Spec : Prop :=
  ∀ n, P9818993938011780412.a n = A261585 n

end A261585

/-!
# A261586: Odd numbers n such that the sum of the binary digits of n equals the sum of the binary digits of n^2.

The programs for A261586, there is no canonical definition to state claims against.
-/

/-! ## A261586.P6011002889807744416

`2*A212315(1+n)+1`
-/

namespace A261586.P6011002889807744416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A212315 (1 + n) + 1

end

end A261586.P6011002889807744416

/-! ## A261586.P10445844179138757256

`A077436(eq[1, gcd(2, A077436(n+1))]+1)`
-/

namespace A261586.P10445844179138757256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A077436 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A261586.P10445844179138757256

/-! ## A261586.P5917986316695511050

`∩[2*n+1, A077436(n+1)]`
-/

namespace A261586.P5917986316695511050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261586.P5917986316695511050

/-! ## A261586.P5071608572251545392

`record[A000265(A077436(n+2))]`
-/

namespace A261586.P5071608572251545392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A077436 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261586.P5071608572251545392

/-! ## A261586.P18043045906595386569

`∩[A077436(n+1), A305635(n+1)]`
-/

namespace A261586.P18043045906595386569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305635 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261586.P18043045906595386569

/-! ## A261586.P15133208034777146341

`record[A093178(A077436(n+1))]`
-/

namespace A261586.P15133208034777146341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A077436 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261586.P15133208034777146341

/-! ## A261586.P6186019598098543355

`A004273(A212315(n+1)+1)`
-/

namespace A261586.P6186019598098543355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A212315 (n + 1) + 1).toNat

end

end A261586.P6186019598098543355

/-! ## A261586.P13451360137630031141

`∩[A077436(n+1), A060747(n)]`
-/

namespace A261586.P13451360137630031141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261586.P13451360137630031141

/-! ## A261586.P14839780540958075888

`eq[A027656(n), A232243(n)]`
-/

namespace A261586.P14839780540958075888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P14839780540958075888

/-! ## A261586.P189070448385103667

`eq[A035363(n), A232243(n)]`
-/

namespace A261586.P189070448385103667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P189070448385103667

/-! ## A261586.P12338470249720665419

`eq[A035385(n), A232243(n)]`
-/

namespace A261586.P12338470249720665419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035385 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P12338470249720665419

/-! ## A261586.P12305936754361244889

`eq[A035457(n), A232243(n)]`
-/

namespace A261586.P12305936754361244889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P12305936754361244889

/-! ## A261586.P1990435040468068300

`record[A026741(A077436(n+3))]`
-/

namespace A261586.P1990435040468068300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A077436 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261586.P1990435040468068300

/-! ## A261586.P13292019380858727841

`record[A106609(A077436(n+5))]`
-/

namespace A261586.P13292019380858727841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (A077436 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A261586.P13292019380858727841

/-! ## A261586.P5024792587337584999

`filter[A077436(n+1), A000035(#)]`
-/

namespace A261586.P5024792587337584999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A261586.P5024792587337584999

/-! ## A261586.P13962443360131198475

`eq[A003966(n+1), A232243(n)]`
-/

namespace A261586.P13962443360131198475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P13962443360131198475

/-! ## A261586.P5555961964211897247

`eq[A058026(n+1), A232243(n)]`
-/

namespace A261586.P5555961964211897247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P5555961964211897247

/-! ## A261586.P4120410549312239921

`eq[A069828(n+1), A232243(n)]`
-/

namespace A261586.P4120410549312239921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P4120410549312239921

/-! ## A261586.P16173171582061977240

`eq[A104477(n+1), A232243(n)]`
-/

namespace A261586.P16173171582061977240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104477 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P16173171582061977240

/-! ## A261586.P14330767103020984288

`eq[A167294(n+1), A232243(n)]`
-/

namespace A261586.P14330767103020984288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A261586.P14330767103020984288

/-!
# A261587: Sum of sexagesimal digits of Fibonacci numbers in base-60 representation.

The programs for A261587, there is no canonical definition to state claims against.
-/

/-! ## A261587.P5644283160282513841

`A055643(A000045(n))%99`
-/

namespace A261587.P5644283160282513841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055643 (A000045 n).toNat) 99

end

end A261587.P5644283160282513841

/-! ## A261587.P16574585159540534146

`A008588(A022093(n))%59`
-/

namespace A261587.P16574585159540534146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008588 (A022093 n).toNat) 59

end

end A261587.P16574585159540534146

/-! ## A261587.P3544255202390408291

`A318471(A000079(n))%59`
-/

namespace A261587.P3544255202390408291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A318471 (A000079 n).toNat) 59

end

end A261587.P3544255202390408291

/-! ## A261587.P14702342764006443638

`A000045(A126013(A126011(n)))%59`
-/

namespace A261587.P14702342764006443638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (A126013 (A126011 n).toNat).toNat) 59

end

end A261587.P14702342764006443638

/-! ## A261587.P11605193051303428666

`A000045(A131364(A131367(n)))%59`
-/

namespace A261587.P11605193051303428666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (A131364 (A131367 n).toNat).toNat) 59

end

end A261587.P11605193051303428666

/-!
# A261588: 5-Modular Catalan Numbers C_{n,5}.

The programs for A261588, there is no canonical definition to state claims against.
-/

/-! ## A261588.P5421980610923588160

`A295679(∑[n+5]+5)`
-/

namespace A261588.P5421980610923588160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295679 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A261588.P5421980610923588160

/-! ## A261588.P14203624120672103858

`A110656(A029856(n+2))`
-/

namespace A261588.P14203624120672103858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A029856 (n + 2)).toNat

end

end A261588.P14203624120672103858

/-!
# A261589: 6-Modular Catalan Numbers C_{n,6}.

The programs for A261589, there is no canonical definition to state claims against.
-/

/-! ## A261589.P17348203081535397525

`A295679(Δ[A023551(n+1)])`
-/

namespace A261589.P17348203081535397525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295679 (f1 (n + 1) - f1 n).toNat

end

end A261589.P17348203081535397525

/-!
# A261590: 7-Modular Catalan Numbers C_{n,7}.

The programs for A261590, there is no canonical definition to state claims against.
-/

/-! ## A261590.P7962469088955347822

`A295679(A155212(n+3)+1)`
-/

namespace A261590.P7962469088955347822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295679 (A155212 (n + 3) + 1).toNat

end

end A261590.P7962469088955347822

/-! ## A261590.P6053804300638585289

`A335280(A036769(n))`
-/

namespace A261590.P6053804300638585289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335280 (A036769 n).toNat

end

end A261590.P6053804300638585289

/-!
# A261591: 8-Modular Catalan Numbers C_{n,8}.

The programs for A261591, there is no canonical definition to state claims against.
-/

/-! ## A261591.P13001568071544867747

`A295679(eq[7, A025581(n)])`
-/

namespace A261591.P13001568071544867747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295679 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A261591.P13001568071544867747

/-!
# A261592: 9-Modular Catalan Numbers C_{n,9}.

The programs for A261592, there is no canonical definition to state claims against.
-/

/-! ## A261592.P7038801450100905131

`A295679(A027379(n+7)-6)`
-/

namespace A261592.P7038801450100905131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295679 (A027379 (n + 7) - 6).toNat

end

end A261592.P7038801450100905131

/-!
# A261593: Odd numbers n such that the sum of the binary digits of n and n^2 both equal 12.

The programs for A261593, there is no canonical definition to state claims against.
-/

/-! ## A261593.P17037310770878589751

`∩[A038463(n+1), A261586(n+1)]`
-/

namespace A261593.P17037310770878589751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038463 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A261593.P17037310770878589751

/-!
# A261594: G.f.: sqrt( Sum_{n>=0} x^n * Sum_{k=0..n} C(n,k) * 2^(k*(k-1)) ).

The programs for A261594, there is no canonical definition to state claims against.
-/

/-! ## A261594.P2598955288153598807

`A061383(A333739(n))`
-/

namespace A261594.P2598955288153598807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061383 (A333739 n).toNat

end

end A261594.P2598955288153598807

/-!
# A261598: Product of sexagesimal digits of Fibonacci numbers in base-60 representation.

The programs for A261598, there is no canonical definition to state claims against.
-/

/-! ## A261598.P349793160587557617

`A261575(A130663(n)+A062279(n))`
-/

namespace A261598.P349793160587557617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261575 (A130663 n + A062279 n).toNat

end

end A261598.P349793160587557617

/-! ## A261598.P9466718208911954456

`A261606(n)+A210716(A294609(n))`
-/

namespace A261598.P9466718208911954456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261606 n + A210716 (A294609 n).toNat

end

end A261598.P9466718208911954456

/-! ## A261598.P3072410168915152764

`A067059(A004896(n+1))*A261606(n)`
-/

namespace A261598.P3072410168915152764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067059 (A004896 (n + 1)).toNat * A261606 n

end

end A261598.P3072410168915152764

/-! ## A261598.P12003221325805205421

`A067059(A004907(n+1))*A261606(n)`
-/

namespace A261598.P12003221325805205421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067059 (A004907 (n + 1)).toNat * A261606 n

end

end A261598.P12003221325805205421

/-! ## A261598.P10442650979851915587

`A003842(A293894(n+1))*A261606(n)`
-/

namespace A261598.P10442650979851915587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 (A293894 (n + 1)).toNat * A261606 n

end

end A261598.P10442650979851915587

/-!
# A261599: Number of primitive (aperiodic, or Lyndon) necklaces with n beads of unlabeled colors such that the numbers of beads per color are distinct.

The programs for A261599, there is no canonical definition to state claims against.
-/

/-! ## A261599.P12583053609777224685

`floor(A028310(A032219(n))/A028310(n))`
-/

namespace A261599.P12583053609777224685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028310 (A032219 n).toNat : ℚ) / (A028310 n : ℚ)⌋

end

end A261599.P12583053609777224685

/-! ## A261599.P12489918483063305542

`A273107(A339006(n)+A000110(n))`
-/

namespace A261599.P12489918483063305542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273107 (A339006 n + A000110 n).toNat

end

end A261599.P12489918483063305542

